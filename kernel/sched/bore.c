/*
 *  Burst-Oriented Response Enhancer (BORE) CPU Scheduler
 *  Copyright (C) 2021-2025 Masahito Suzuki <firelzrd@gmail.com>
 *
 *  EEVDF backport for the 4.19 vendor scheduler.
 */
#include <linux/capability.h>
#include <linux/cpuset.h>
#include <linux/init_task.h>
#include <linux/sched/task.h>
#include <linux/sched/signal.h>
#include <linux/sched/bore.h>
#include <linux/sysctl.h>
#include "sched.h"

#ifdef CONFIG_SCHED_BORE
DEFINE_STATIC_KEY_TRUE(sched_bore_key);
unsigned int __read_mostly sched_bore = 1;
unsigned int __read_mostly sched_burst_inherit_type = 2;
unsigned int __read_mostly sched_burst_protect_slice_lv = 1;
unsigned int __read_mostly sched_burst_smoothness = 1;
unsigned int __read_mostly sched_burst_penalty_offset = 24;
unsigned int __read_mostly sched_burst_penalty_scale = 1536;
unsigned int __read_mostly sched_burst_cache_lifetime = 75000000;
unsigned int __read_mostly sched_credit_cap_us = 16000;

static int __maybe_unused sixty_four = 63;
static int __maybe_unused maxval_12_bits = 4095;
static int __maybe_unused maxval_1_million = 1000000;

#define MAX_BURST_PENALTY ((40U << 8) - 1)
#define BURST_CACHE_SAMPLE_LIMIT 63
#define BURST_CACHE_SCAN_LIMIT (BURST_CACHE_SAMPLE_LIMIT * 2)

static u32 bore_reciprocal_lut[BURST_CACHE_SAMPLE_LIMIT + 1];

DEFINE_STATIC_KEY_TRUE(sched_burst_inherit_key);
DEFINE_STATIC_KEY_TRUE(sched_burst_ancestor_key);
DEFINE_STATIC_KEY_TRUE(sched_burst_protect_slice_cond_key);
DEFINE_STATIC_KEY_FALSE(sched_burst_protect_slice_prefer_key);
DEFINE_STATIC_KEY_FALSE(sched_credit_key);

static inline u32 log2p1_u64_u32fp(u64 v, u8 fp)
{
	int clz, exponent;
	u32 mantissa;

	if (unlikely(!v))
		return 0;
	clz = __builtin_clzll(v);
	exponent = 64 - clz;
	mantissa = (u32)((v << clz) << 1 >> (64 - fp));
	return exponent << fp | mantissa;
}

void bore_note_sleep(struct task_struct *p, u64 now)
{
	p->bore.credit_sleep = now;
}

u64 bore_credit_ns(struct task_struct *p)
{
	u64 cap = (u64)sched_credit_cap_us * 1000ULL;
	u64 slept;

	if (!p->bore.credit_sleep)
		return 0;
	slept = rq_clock(task_rq(p)) - p->bore.credit_sleep;
	if ((s64)slept <= 0)
		return 0;
	p->bore.credit_sleep = 0;
	return slept < cap ? slept : cap;
}

static inline u32 calc_burst_penalty(u64 burst_time)
{
	u32 greed = log2p1_u64_u32fp(burst_time, 8);
	u32 tolerance = sched_burst_penalty_offset << 8;
	s32 diff = (s32)(greed - tolerance);
	u32 penalty = diff & ~(diff >> 31);
	u32 scaled_penalty = penalty * sched_burst_penalty_scale >> 10;
	s32 overflow = scaled_penalty - MAX_BURST_PENALTY;

	return scaled_penalty - (overflow & ~(overflow >> 31));
}

static inline u64 rescale_slice(u64 delta, u8 old_prio, u8 new_prio)
{
	u64 unscaled = mul_u64_u32_shr(delta, sched_prio_to_weight[old_prio], 10);

	return mul_u64_u32_shr(unscaled, sched_prio_to_wmult[new_prio], 22);
}

static inline u32 binary_smooth(u32 new, u32 old)
{
	u32 growing = new > old;
	u32 increment = (new - old) * growing;
	u32 shift = sched_burst_smoothness;
	u32 smoothed = old + ((increment + (1U << shift) - 1) >> shift);

	return (new & ~(-growing)) | (smoothed & (-growing));
}

static void reweight_task_by_prio(struct task_struct *p, int prio)
{
	struct sched_entity *se = &p->se;
	struct load_weight lw;

	if (task_has_idle_policy(p))
		return;
	lw.weight = scale_load(sched_prio_to_weight[prio]);
	lw.inv_weight = sched_prio_to_wmult[prio];
	if (se->on_rq) {
		p->bore.stop_update = true;
		reweight_task(p, &lw);
		p->bore.stop_update = false;
	} else {
		se->load = lw;
	}
}

u8 effective_prio_bore(struct task_struct *p)
{
	int prio = p->static_prio - MAX_RT_PRIO;
	s32 diff;

	if (static_branch_likely(&sched_bore_key))
		prio += bore_score(p);
	prio &= ~(prio >> 31);
	diff = prio - 39;
	prio -= diff & ~(diff >> 31);
	return prio;
}

static void update_penalty(struct task_struct *p)
{
	struct bore_ctx *ctx = &p->bore;
	u8 old_prio = effective_prio_bore(p);
	s32 diff = (s32)ctx->curr_penalty - (s32)ctx->prev_penalty;
	u16 max_penalty = ctx->curr_penalty - (diff & (diff >> 31));
	u8 new_prio;

	ctx->penalty = max_penalty & -(s32)!(p->flags & PF_KTHREAD);
	new_prio = effective_prio_bore(p);
	if (new_prio != old_prio)
		reweight_task_by_prio(p, new_prio);
}

void update_curr_bore(struct task_struct *p, u64 delta_exec)
{
	struct bore_ctx *ctx = &p->bore;

	if (ctx->stop_update)
		return;
	ctx->burst_time += delta_exec;
	ctx->curr_penalty = calc_burst_penalty(ctx->burst_time);
	if (ctx->curr_penalty > ctx->prev_penalty)
		update_penalty(p);
}

void restart_burst_bore(struct task_struct *p)
{
	struct bore_ctx *ctx = &p->bore;

	ctx->prev_penalty = binary_smooth(ctx->curr_penalty, ctx->prev_penalty);
	ctx->curr_penalty = 0;
	ctx->burst_time = 0;
	update_penalty(p);
}

void restart_burst_rescale_deadline_bore(struct task_struct *p)
{
	struct sched_entity *se = &p->se;
	s64 remain = se->deadline - se->vruntime;
	u8 old_prio = effective_prio_bore(p);

	restart_burst_bore(p);
	if (old_prio > effective_prio_bore(p)) {
		u64 scaled = rescale_slice(abs(remain), old_prio,
					   effective_prio_bore(p));
		if (remain < 0)
			scaled = -scaled;
		se->deadline = se->vruntime + scaled;
	}
}

static inline bool task_is_bore_eligible(struct task_struct *p)
{
	return p && p->sched_class == &fair_sched_class && !p->exit_state;
}

static inline u32 count_children_upto2(struct task_struct *p)
{
	struct list_head *head = &p->children;
	struct list_head *first = READ_ONCE(head->next);
	struct list_head *second = READ_ONCE(first->next);

	return (first != head) + (second != head);
}

static inline u32 read_burst_cache_penalty(struct bore_bc *bc)
{
	return (u32)(READ_ONCE(bc->value) >> 48);
}

static inline bool burst_cache_expired(struct bore_bc *bc, u64 now)
{
	struct bore_bc value = { .value = READ_ONCE(bc->value) };
	u64 timestamp = (u64)value.timestamp << BORE_BC_TIMESTAMP_SHIFT;

	return now - timestamp > sched_burst_cache_lifetime;
}

static void update_burst_cache(struct bore_bc *bc, struct task_struct *p,
			       u32 count, u32 total, u64 now)
{
	u32 average = count == 1 ? total :
		(u32)(((u64)total * bore_reciprocal_lut[count]) >> 32);
	u16 penalty;
	struct bore_bc value;

	penalty = max_t(u32, average, (u32)p->bore.penalty);
	value.penalty = penalty;
	value.timestamp = now >> BORE_BC_TIMESTAMP_SHIFT;


	WRITE_ONCE(bc->value, value.value);
}

static u32 inherit_from_parent(struct task_struct *parent, u64 now)
{
	struct bore_bc *bc = &parent->bore.subtree;
	struct task_struct *child;
	u32 count = 0, total = 0, scanned = 0;

#define for_each_child_task(p, t) \
	list_for_each_entry(t, &(p)->children, sibling)
	if (burst_cache_expired(bc, now)) {
		for_each_child_task(parent, child) {
			if (count >= BURST_CACHE_SAMPLE_LIMIT ||
			    scanned++ >= BURST_CACHE_SCAN_LIMIT)
				break;
			if (!task_is_bore_eligible(child))
				continue;
			count++;
			total += child->bore.penalty;
		}
		update_burst_cache(bc, parent, count, total, now);
	}
#undef for_each_child_task
	return read_burst_cache_penalty(bc);
}

static u32 inherit_from_ancestor_hub(struct task_struct *parent, u64 now)
{
	struct task_struct *ancestor = parent;
	struct task_struct *next = ancestor->real_parent;
	struct bore_bc *bc;
	struct task_struct *child;
	u32 count = 0, total = 0, scanned = 0;

#define for_each_child_task(p, t) \
	list_for_each_entry(t, &(p)->children, sibling)
	while (next != ancestor && count_children_upto2(ancestor) <= 1) {
		ancestor = next;
		next = ancestor->real_parent;
	}
	bc = &ancestor->bore.subtree;
	if (burst_cache_expired(bc, now)) {
		for_each_child_task(ancestor, child) {
			struct task_struct *descendant = child;
			if (count >= BURST_CACHE_SAMPLE_LIMIT ||
			    scanned++ >= BURST_CACHE_SCAN_LIMIT)
				break;
			while (count_children_upto2(descendant) == 1) {
				struct task_struct *next_child = list_first_entry_or_null(
					&descendant->children, struct task_struct, sibling);
				if (!next_child)
					break;
				descendant = next_child;
			}
			if (!task_is_bore_eligible(descendant))
				continue;
			count++;
			total += descendant->bore.penalty;
		}
		update_burst_cache(bc, ancestor, count, total, now);
	}
#undef for_each_child_task
	return read_burst_cache_penalty(bc);
}

static u32 inherit_from_thread_group(struct task_struct *p, u64 now)
{
	struct task_struct *leader = p->group_leader;
	struct bore_bc *bc = &leader->bore.group;
	struct task_struct *sibling;
	u32 count = 0, total = 0, scanned = 0;

	if (burst_cache_expired(bc, now)) {
		for_each_thread(leader, sibling) {
			if (count >= BURST_CACHE_SAMPLE_LIMIT ||
			    scanned++ >= BURST_CACHE_SCAN_LIMIT)
				break;
			if (!task_is_bore_eligible(sibling))
				continue;
			count++;
			total += sibling->bore.penalty;
		}
		update_burst_cache(bc, leader, count, total, now);
	}
	return read_burst_cache_penalty(bc);
}

void task_fork_bore(struct task_struct *p, struct task_struct *parent, u64 now)
{
	u32 inherited;
	unsigned long flags;

	if (!static_branch_likely(&sched_bore_key) ||
	    !task_is_bore_eligible(p))
		return;

	read_lock_irqsave(&tasklist_lock, flags);
	rcu_read_lock();
	if (p->group_leader != p)
		inherited = inherit_from_thread_group(p, now);
	else if (static_branch_likely(&sched_burst_inherit_key))
		inherited = static_branch_likely(&sched_burst_ancestor_key) ?
			inherit_from_ancestor_hub(parent, now) :
			inherit_from_parent(parent, now);
	else
		inherited = 0;

	p->bore.prev_penalty = max_t(u16, p->bore.prev_penalty,
				     (u16)inherited);
	p->bore.curr_penalty = 0;
	p->bore.burst_time = 0;
	p->bore.stop_update = false;
	p->bore.futex_waiting = false;
	update_penalty(p);
	rcu_read_unlock();
	read_unlock_irqrestore(&tasklist_lock, flags);
}

void reset_task_bore(struct task_struct *p)
{
	memset(&p->bore, 0, sizeof(p->bore));
}

static void update_inherit_type(void)
{
	if (sched_burst_inherit_type == 1) {
		static_branch_enable(&sched_burst_inherit_key);
		static_branch_disable(&sched_burst_ancestor_key);
	} else if (sched_burst_inherit_type == 2) {
		static_branch_enable(&sched_burst_inherit_key);
		static_branch_enable(&sched_burst_ancestor_key);
	} else {
		static_branch_disable(&sched_burst_inherit_key);
	}
}

void __init sched_init_bore(void)
{
	int i;

	pr_info("%s %s by %s\n", SCHED_BORE_PROGNAME,
		SCHED_BORE_VERSION, SCHED_BORE_AUTHOR);
	for (i = 1; i <= BURST_CACHE_SAMPLE_LIMIT; i++)
		bore_reciprocal_lut[i] = (u32)div64_u64(0xffffffffULL + i, i);
	reset_task_bore(&init_task);
	update_inherit_type();
	if (sched_credit_cap_us)
		static_branch_enable(&sched_credit_key);
}

static void readjust_all_task_weights(void)
{
	struct task_struct *g, *p;
	struct rq *rq;
	struct rq_flags rf;
	unsigned long flags;

	write_lock_irqsave(&tasklist_lock, flags);
	for_each_process_thread(g, p) {
		if (!task_is_bore_eligible(p))
			continue;
		rq = task_rq_lock(p, &rf);
		update_rq_clock(rq);
		reweight_task_by_prio(p, effective_prio_bore(p));
		task_rq_unlock(rq, p, &rf);
	}
	write_unlock_irqrestore(&tasklist_lock, flags);
}

int sched_bore_sysctl_handler(struct ctl_table *table, int write,
			      void __user *buffer, size_t *lenp, loff_t *ppos)
{
	int ret = proc_douintvec_minmax(table, write, buffer, lenp, ppos);

	if (ret || !write)
		return ret;
	if (sched_bore)
		static_branch_enable(&sched_bore_key);
	else
		static_branch_disable(&sched_bore_key);
	readjust_all_task_weights();
	return 0;
}

int sched_burst_inherit_type_sysctl_handler(struct ctl_table *table, int write,
					    void __user *buffer, size_t *lenp,
					    loff_t *ppos)
{
	int ret = proc_douintvec_minmax(table, write, buffer, lenp, ppos);

	if (ret || !write)
		return ret;
	update_inherit_type();
	return 0;
}

int sched_burst_protect_slice_lv_sysctl_handler(struct ctl_table *table,
		int write, void __user *buffer, size_t *lenp, loff_t *ppos)
{
	int ret = proc_douintvec_minmax(table, write, buffer, lenp, ppos);

	if (ret || !write)
		return ret;
	if (sched_burst_protect_slice_lv == 1 ||
	    sched_burst_protect_slice_lv == 2)
		static_branch_enable(&sched_burst_protect_slice_cond_key);
	else
		static_branch_disable(&sched_burst_protect_slice_cond_key);
	if (sched_burst_protect_slice_lv >= 2)
		static_branch_enable(&sched_burst_protect_slice_prefer_key);
	else
		static_branch_disable(&sched_burst_protect_slice_prefer_key);
	return 0;
}

int sched_credit_cap_us_sysctl_handler(struct ctl_table *table, int write,
				       void __user *buffer, size_t *lenp,
				       loff_t *ppos)
{
	int ret = proc_douintvec_minmax(table, write, buffer, lenp, ppos);

	if (ret || !write)
		return ret;
	if (sched_credit_cap_us)
		static_branch_enable(&sched_credit_key);
	else
		static_branch_disable(&sched_credit_key);
	return 0;
}

int sched_min_base_slice_sysctl_handler(struct ctl_table *table, int write,
					void __user *buffer, size_t *lenp,
					loff_t *ppos)
{
	int ret = proc_douintvec(table, write, buffer, lenp, ppos);

	if (ret || !write)
		return ret;
	sched_update_min_base_slice();
	return 0;
}
#endif /* CONFIG_SCHED_BORE */
