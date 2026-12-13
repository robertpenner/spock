//! Formal verification of `crates/spock_engine/src/live.rs` CSR `Graph` construction,
//! transposition, and step enumeration (`Graph::new`, `Graph::reverse`, `Graph::steps`,
//! `Graph::step`).
//!
//! Proves (with 0 `assume` / 0 `admit` / 0 `external_body`):
//! 1. `Graph::new(states, steps)` produces a well-formed CSR graph (`Graph::wf`):
//!    - `start` has length `states + 1`, starts at 0, is monotone, and ends at `succ.len()`.
//!    - Every row `succ[start[s]..start[s+1]]` is strictly increasing, in-range (`< states`),
//!      and irreflexive (`!= s`), satisfying the `Graph::wf` precondition of `branch_ctl.rs`
//!      and `past_product.rs`.
//!    - Exact edge equivalence: `g.has_edge(s, t) <==> s != t && exists |k| steps[k] == (s, t)`.
//! 2. `Graph::reverse(&self)` produces a well-formed CSR graph (`rev.wf()`) whose rows are
//!    strictly increasing and satisfy `rev.is_reverse_of(&self)`:
//!    `rev.has_edge(t, s) <==> self.has_edge(s, t)`.
//! 3. `Graph::steps(s)` and `Graph::step(s, k)` agree with the canonical sorted step sequence
//!    inserting `(s, STUTTER)` after all successors `< s` and preserving absolute CSR indices
//!    on all non-stuttering edges.

use vstd::prelude::*;

verus! {

pub const STUTTER: u32 = u32::MAX;

/// Mirror of `live::Graph`: compressed sparse row (CSR) adjacency list.
pub struct Graph {
    pub start: Vec<u32>,
    pub succ: Vec<u32>,
}

/// Whether `s` is strictly increasing.
pub open spec fn strictly_increasing(s: Seq<u32>) -> bool {
    forall |i: int, j: int| 0 <= i < j < s.len() ==> s[i] < s[j]
}

/// Whether `s` is non-decreasing.
pub open spec fn nondecreasing(s: Seq<u32>) -> bool {
    forall |i: int, j: int| 0 <= i < j < s.len() ==> s[i] <= s[j]
}

/// Count of non-self edges with source `src` in `steps[0..len]`.
pub open spec fn count_src(steps: Seq<(u32, u32)>, len: int, src: int) -> nat
    decreases len,
{
    if len <= 0 {
        0
    } else {
        let e = steps[len - 1];
        let add: nat = if e.0 as int == src && e.0 != e.1 { 1 } else { 0 };
        count_src(steps, len - 1, src) + add
    }
}

/// Total count of non-self edges in `steps[0..len]`.
pub open spec fn count_non_self(steps: Seq<(u32, u32)>, len: int) -> nat
    decreases len,
{
    if len <= 0 {
        0
    } else {
        let e = steps[len - 1];
        let add: nat = if e.0 != e.1 { 1 } else { 0 };
        count_non_self(steps, len - 1) + add
    }
}

/// Sum of `count_src(steps, steps.len(), s)` for `0 <= s < k`.
pub open spec fn sum_count_src(steps: Seq<(u32, u32)>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        sum_count_src(steps, k - 1) + count_src(steps, steps.len() as int, k - 1)
    }
}

/// Whether `(src, dst)` appears in `steps[0..len]` as a non-self edge.
pub open spec fn step_in_prefix(steps: Seq<(u32, u32)>, len: int, src: int, dst: int) -> bool {
    exists |k: int| 0 <= k < len && steps[k].0 as int == src && steps[k].1 as int == dst && src != dst
}

/// Indegree of `dst` in `g` restricted to sources `0..src_limit`.
pub open spec fn count_in_sources(g: &Graph, src_limit: int, dst: int) -> nat
    decreases src_limit,
{
    if src_limit <= 0 {
        0
    } else {
        let add: nat = if g.has_edge(src_limit - 1, dst) { 1 } else { 0 };
        count_in_sources(g, src_limit - 1, dst) + add
    }
}

/// Count of occurrences of `dst` in `succ[0..len]`.
pub open spec fn count_val(succ: Seq<u32>, len: int, dst: int) -> nat
    decreases len,
{
    if len <= 0 {
        0
    } else {
        let add: nat = if succ[len - 1] as int == dst { 1 } else { 0 };
        count_val(succ, len - 1, dst) + add
    }
}

/// Sum of `count_val(succ, succ.len(), t)` for `0 <= t < k`.
pub open spec fn sum_count_val(succ: Seq<u32>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        sum_count_val(succ, k - 1) + count_val(succ, succ.len() as int, k - 1)
    }
}

/// Sequence of sources `0 <= s < src_limit` that have an edge `s -> dst` in `g`.
pub open spec fn rev_sources(g: &Graph, src_limit: int, dst: int) -> Seq<u32>
    decreases src_limit,
{
    if src_limit <= 0 {
        Seq::empty()
    } else {
        let prev = rev_sources(g, src_limit - 1, dst);
        if g.has_edge(src_limit - 1, dst) {
            prev.push((src_limit - 1) as u32)
        } else {
            prev
        }
    }
}

/// Partition point: number of elements in `row` strictly less than `s`.
pub open spec fn partition_point_spec(row: Seq<u32>, s: u32) -> int
    decreases row.len(),
{
    if row.len() == 0 {
        0
    } else if row[0] < s {
        1 + partition_point_spec(row.skip(1), s)
    } else {
        0
    }
}

impl Graph {
    pub open spec fn num_states(&self) -> int {
        self.start@.len() - 1
    }

    pub open spec fn row(&self, s: int) -> Seq<u32> {
        self.succ@.subrange(self.start@[s] as int, self.start@[s + 1] as int)
    }

    /// Well-formedness of CSR `Graph`:
    /// - `start` has length `n + 1` with `n <= u32::MAX` (so `n as u32` in `reverse` does not truncate)
    /// - `start[0] == 0`, `start` is monotone, `start[n] == succ.len()`
    /// - every row is strictly increasing, in-range (`< n`), and irreflexive (`!= s`).
    pub open spec fn wf(&self) -> bool {
        let n = self.num_states();
        &&& self.start@.len() >= 1
        &&& self.start@.len() <= usize::MAX
        &&& n <= u32::MAX as int
        &&& self.start@[0] == 0
        &&& self.start@[n] as int == self.succ@.len()
        &&& forall |a: int, b: int| 0 <= a <= b <= n ==> self.start@[a] <= self.start@[b]
        &&& forall |s: int| 0 <= s < n ==> {
            let r = #[trigger] self.row(s);
            &&& strictly_increasing(r)
            &&& forall |j: int| 0 <= j < r.len() ==> {
                &&& (r[j] as int) < n
                &&& (r[j] as int) != s
            }
        }
    }

    pub open spec fn has_edge(&self, from: int, to: int) -> bool {
        &&& 0 <= from < self.num_states()
        &&& 0 <= to < self.num_states()
        &&& exists |j: int| 0 <= j < self.row(from).len() && self.row(from)[j] as int == to
    }

    pub open spec fn is_reverse_of(&self, fwd: &Graph) -> bool {
        &&& self.wf()
        &&& fwd.wf()
        &&& self.num_states() == fwd.num_states()
        &&& forall |t: int, s: int| 0 <= t < self.num_states() && 0 <= s < self.num_states() ==>
            (self.has_edge(t, s) <==> fwd.has_edge(s, t))
    }

    /// Canonical sorted step sequence for state `s` with `(s, STUTTER)` inserted after all `< s`.
    pub open spec fn expected_steps(&self, s: int) -> Seq<(u32, u32)> {
        let lo = self.start@[s] as int;
        let hi = self.start@[s + 1] as int;
        let r = self.row(s);
        let below = partition_point_spec(r, s as u32);
        let before = Seq::new(below as nat, |i: int| (self.succ@[lo + i], (lo + i) as u32));
        let mid = seq![(s as u32, STUTTER)];
        let after = Seq::new(
            (hi - lo - below) as nat,
            |i: int| (self.succ@[lo + below + i], (lo + below + i) as u32),
        );
        before.add(mid).add(after)
    }
}

// ============================================================================
// Helper lemmas
// ============================================================================

/// Sum of `count_src` over all `0 <= s < states` equals `count_non_self`.
proof fn lemma_sum_count_src_eq_non_self(
    steps: Seq<(u32, u32)>,
    states: int,
    len: int,
)
    requires
        0 <= states,
        0 <= len <= steps.len(),
        forall |k: int| 0 <= k < len && steps[k].0 != steps[k].1 ==> (steps[k].0 as int) < states,
    ensures
        sum_count_src_prefix(steps, len, states) == count_non_self(steps, len),
    decreases len,
{
proof fn lemma_sum_count_src_prefix_zero(steps: Seq<(u32, u32)>, k: int)
    requires
        0 <= k,
    ensures
        sum_count_src_prefix(steps, 0, k) == 0,
    decreases k,
{
    if k > 0 {
        lemma_sum_count_src_prefix_zero(steps, k - 1);
    }
}

    if len == 0 {
        lemma_sum_count_src_prefix_zero(steps, states);
    } else {
        lemma_sum_count_src_eq_non_self(steps, states, len - 1);
        let e = steps[len - 1];
        lemma_sum_count_src_step(steps, len, states, e.0 as int);
    }
}

pub open spec fn sum_count_src_prefix(steps: Seq<(u32, u32)>, len: int, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        sum_count_src_prefix(steps, len, k - 1) + count_src(steps, len, k - 1)
    }
}

proof fn lemma_sum_count_src_step(
    steps: Seq<(u32, u32)>,
    len: int,
    k: int,
    src: int,
)
    requires
        1 <= len <= steps.len(),
        0 <= k,
        steps[len - 1].0 as int == src,
    ensures
        sum_count_src_prefix(steps, len, k)
            == sum_count_src_prefix(steps, len - 1, k)
                + if src < k && steps[len - 1].0 != steps[len - 1].1 { 1nat } else { 0nat },
    decreases k,
{
    if k > 0 {
        lemma_sum_count_src_step(steps, len, k - 1, src);
    }
}

proof fn lemma_sum_count_src_prefix_full(steps: Seq<(u32, u32)>, k: int)
    requires
        0 <= k,
    ensures
        sum_count_src_prefix(steps, steps.len() as int, k) == sum_count_src(steps, k),
    decreases k,
{
    if k > 0 {
        lemma_sum_count_src_prefix_full(steps, k - 1);
    }
}

/// Every non-self edge `(s, t)` in `steps` is counted in `count_src(steps, steps.len(), s)`.
proof fn lemma_count_src_mono(steps: Seq<(u32, u32)>, a: int, b: int, src: int)
    requires
        0 <= a <= b <= steps.len(),
    ensures
        count_src(steps, a, src) <= count_src(steps, b, src),
    decreases b - a,
{
    if a < b {
        lemma_count_src_mono(steps, a, b - 1, src);
    }
}

/// Whether `v` appears in `s[lo..hi]`.
pub open spec fn in_slice(s: Seq<u32>, lo: int, hi: int, v: u32) -> bool {
    exists |k: int| lo <= k < hi && s[k] == v
}

/// Verified in-place insertion sort on `succ[lo..hi]`.
/// Preserves elements outside `[lo, hi)`, makes `succ[lo..hi]` nondecreasing, and preserves
/// exact element membership in `[lo, hi)`.
fn sort_slice(succ: &mut Vec<u32>, lo: usize, hi: usize)
    requires
        lo <= hi <= old(succ)@.len(),
    ensures
        final(succ)@.len() == old(succ)@.len(),
        forall |i: int| 0 <= i < lo || hi <= i < final(succ)@.len() ==> final(succ)@[i] == old(succ)@[i],
        nondecreasing(final(succ)@.subrange(lo as int, hi as int)),
        forall |v: u32|
            #[trigger] in_slice(final(succ)@, lo as int, hi as int, v)
                <==> in_slice(old(succ)@, lo as int, hi as int, v),
{
    if hi - lo <= 1 {
        return;
    }
    let mut i: usize = lo + 1;
    while i < hi
        invariant
            lo < i <= hi <= succ@.len(),
            succ@.len() == old(succ)@.len(),
            forall |p: int| 0 <= p < lo || hi <= p < succ@.len() ==> succ@[p] == old(succ)@[p],
            forall |a: int, b: int| lo <= a < b < i ==> succ@[a] <= succ@[b],
            forall |v: u32|
                #[trigger] in_slice(succ@, lo as int, hi as int, v)
                    <==> in_slice(old(succ)@, lo as int, hi as int, v),
        decreases hi - i,
    {
        let mut j: usize = i;
        while j > lo && succ[j - 1] > succ[j]
            invariant
                lo <= j <= i < hi <= succ@.len(),
                succ@.len() == old(succ)@.len(),
                forall |p: int| 0 <= p < lo || hi <= p < succ@.len() ==> succ@[p] == old(succ)@[p],
                // Sorted on [lo, j) and [j, i+1), and everything in [lo, j) <= everything in [j+1, i+1).
                forall |a: int, b: int| lo <= a < b < j ==> succ@[a] <= succ@[b],
                forall |a: int, b: int| j <= a < b <= i ==> succ@[a] <= succ@[b],
                forall |a: int, b: int| lo <= a < j && j < b <= i ==> succ@[a] <= succ@[b],
                forall |v: u32|
                    #[trigger] in_slice(succ@, lo as int, hi as int, v)
                        <==> in_slice(old(succ)@, lo as int, hi as int, v),
            decreases j - lo,
        {
            let ghost prev = succ@;
            let a = succ[j - 1];
            let b = succ[j];
            succ.set(j - 1, b);
            succ.set(j, a);
            proof {
                assert forall |v: u32|
                    #[trigger] in_slice(succ@, lo as int, hi as int, v)
                        <==> in_slice(prev, lo as int, hi as int, v)
                by {
                    if in_slice(succ@, lo as int, hi as int, v) {
                        let k = choose |k: int| lo <= k < hi && succ@[k] == v;
                        if k == j - 1 {
                            assert(prev[j as int] == v);
                        } else if k == j {
                            assert(prev[(j - 1) as int] == v);
                        } else {
                            assert(prev[k] == v);
                        }
                    }
                    if in_slice(prev, lo as int, hi as int, v) {
                        let k = choose |k: int| lo <= k < hi && prev[k] == v;
                        if k == j - 1 {
                            assert(succ@[j as int] == v);
                        } else if k == j {
                            assert(succ@[(j - 1) as int] == v);
                        } else {
                            assert(succ@[k] == v);
                        }
                    }
                }
            }
            j = j - 1;
        }
        i = i + 1;
    }
}

/// Partition point helper: `below == partition_point_spec(row, s)` for strictly increasing `row`.
proof fn lemma_partition_point_props(row: Seq<u32>, s: u32)
    requires
        strictly_increasing(row),
        forall |j: int| 0 <= j < row.len() ==> row[j] != s,
    ensures
        0 <= partition_point_spec(row, s) <= row.len(),
        forall |j: int| 0 <= j < partition_point_spec(row, s) ==> row[j] < s,
        forall |j: int| partition_point_spec(row, s) <= j < row.len() ==> row[j] > s,
    decreases row.len(),
{
    if row.len() > 0 {
        if row[0] < s {
            let tail = row.skip(1);
            lemma_partition_point_props(tail, s);
            assert forall |j: int| 0 <= j < partition_point_spec(row, s) implies row[j] < s by {
                if j > 0 {
                    assert(row[j] == tail[j - 1]);
                }
            }
            assert forall |j: int| partition_point_spec(row, s) <= j < row.len() implies row[j] > s by {
                assert(row[j] == tail[j - 1]);
            }
        } else {
            assert(row[0] > s);
            assert forall |j: int| 0 <= j < row.len() implies row[j] > s by {
                if j > 0 {
                    assert(row[0] < row[j]);
                }
            }
        }
    }
}

/// Unique characterization of `partition_point_spec(row, s)`.
proof fn lemma_partition_point_unique(row: Seq<u32>, s: u32, p: int)
    requires
        strictly_increasing(row),
        forall |j: int| 0 <= j < row.len() ==> row[j] != s,
        0 <= p <= row.len(),
        forall |j: int| 0 <= j < p ==> row[j] < s,
        forall |j: int| p <= j < row.len() ==> row[j] > s,
    ensures
        p == partition_point_spec(row, s),
{
    lemma_partition_point_props(row, s);
    let q = partition_point_spec(row, s);
    if p < q {
        assert(row[p] > s);
        assert(row[p] < s);
    } else if q < p {
        assert(row[q] < s);
        assert(row[q] > s);
    }
}

/// Indegree helper: `count_val(g.succ@, g.start@[s], dst) == count_in_sources(g, s, dst)`.
proof fn lemma_count_val_eq_in_sources(g: &Graph, s: int, dst: int)
    requires
        g.wf(),
        0 <= s <= g.num_states(),
        0 <= dst < g.num_states(),
    ensures
        count_val(g.succ@, g.start@[s] as int, dst) == count_in_sources(g, s, dst),
    decreases s,
{
    if s == 0 {
        assert(g.start@[0] == 0u32);
    } else {
        lemma_count_val_eq_in_sources(g, s - 1, dst);
        let lo = g.start@[s - 1] as int;
        let hi = g.start@[s] as int;
        lemma_count_val_row(g, s - 1, lo, hi, dst);
        let seen = exists |j: int| 0 <= j < hi - lo && (#[trigger] g.succ@[lo + j]) as int == dst;
        assert(seen <==> g.has_edge(s - 1, dst)) by {
            let r = g.row(s - 1);
            if seen {
                let j = choose |j: int| 0 <= j < hi - lo && (#[trigger] g.succ@[lo + j]) as int == dst;
                assert(r[j] as int == dst);
            }
            if g.has_edge(s - 1, dst) {
                let j = choose |j: int| 0 <= j < r.len() && r[j] as int == dst;
                assert(g.succ@[lo + j] as int == dst);
            }
        }
    }
}

/// In a strictly increasing row `g.succ@[lo..hi]`, `dst` occurs once if `g.has_edge(s, dst)` else 0.
proof fn lemma_count_val_row(g: &Graph, s: int, lo: int, hi: int, dst: int)
    requires
        g.wf(),
        0 <= s < g.num_states(),
        lo == g.start@[s] as int,
        lo <= hi <= g.start@[s + 1] as int,
    ensures
        count_val(g.succ@, hi, dst)
            == count_val(g.succ@, lo, dst)
                + if exists |j: int| 0 <= j < hi - lo && (#[trigger] g.succ@[lo + j]) as int == dst {
                    1nat
                } else {
                    0nat
                },
    decreases hi - lo,
{
    if hi > lo {
        lemma_count_val_row(g, s, lo, hi - 1, dst);
        let r = g.row(s);
        let last = hi - 1 - lo;
        if g.succ@[hi - 1] as int == dst {
            assert(!(exists |j: int| 0 <= j < hi - 1 - lo && (#[trigger] g.succ@[lo + j]) as int == dst)) by {
                if exists |j: int| 0 <= j < hi - 1 - lo && (#[trigger] g.succ@[lo + j]) as int == dst {
                    let j = choose |j: int| 0 <= j < hi - 1 - lo && (#[trigger] g.succ@[lo + j]) as int == dst;
                    assert(r[j] == g.succ@[lo + j]);
                    assert(r[last] == g.succ@[hi - 1]);
                    assert(r[j] < r[last]);
                }
            }
            assert(g.succ@[lo + last] as int == dst);
        } else {
            assert((exists |j: int| 0 <= j < hi - lo && (#[trigger] g.succ@[lo + j]) as int == dst)
                <==> (exists |j: int| 0 <= j < hi - 1 - lo && (#[trigger] g.succ@[lo + j]) as int == dst)) by {
                if exists |j: int| 0 <= j < hi - lo && (#[trigger] g.succ@[lo + j]) as int == dst {
                    let j = choose |j: int| 0 <= j < hi - lo && (#[trigger] g.succ@[lo + j]) as int == dst;
                    assert(j < hi - 1 - lo);
                }
            }
        }
    }
}

/// Sum of `count_val(succ, len, t)` for `0 <= t < states` equals `len` when all entries `< states`.
proof fn lemma_sum_count_val_eq_len(succ: Seq<u32>, states: int, len: int)
    requires
        0 <= states,
        0 <= len <= succ.len(),
        forall |k: int| 0 <= k < len ==> (succ[k] as int) < states,
    ensures
        sum_count_val_prefix(succ, len, states) == len as nat,
    decreases len,
{
proof fn lemma_sum_count_val_prefix_zero(succ: Seq<u32>, k: int)
    requires
        0 <= k,
    ensures
        sum_count_val_prefix(succ, 0, k) == 0,
    decreases k,
{
    if k > 0 {
        lemma_sum_count_val_prefix_zero(succ, k - 1);
    }
}

    if len == 0 {
        lemma_sum_count_val_prefix_zero(succ, states);
    } else {
        lemma_sum_count_val_eq_len(succ, states, len - 1);
        lemma_sum_count_val_step(succ, len, states, succ[len - 1] as int);
    }
}

pub open spec fn sum_count_val_prefix(succ: Seq<u32>, len: int, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        sum_count_val_prefix(succ, len, k - 1) + count_val(succ, len, k - 1)
    }
}

proof fn lemma_sum_count_val_step(succ: Seq<u32>, len: int, k: int, dst: int)
    requires
        1 <= len <= succ.len(),
        0 <= k,
        succ[len - 1] as int == dst,
    ensures
        sum_count_val_prefix(succ, len, k)
            == sum_count_val_prefix(succ, len - 1, k) + if dst < k { 1nat } else { 0nat },
    decreases k,
{
    if k > 0 {
        lemma_sum_count_val_step(succ, len, k - 1, dst);
    }
}

proof fn lemma_sum_count_val_prefix_full(succ: Seq<u32>, k: int)
    requires
        0 <= k,
    ensures
        sum_count_val_prefix(succ, succ.len() as int, k) == sum_count_val(succ, k),
    decreases k,
{
    if k > 0 {
        lemma_sum_count_val_prefix_full(succ, k - 1);
    }
}

/// Properties of `rev_sources(g, src_limit, dst)`: length, strict monotonicity, range, membership.
proof fn lemma_rev_sources_props(g: &Graph, src_limit: int, dst: int)
    requires
        g.wf(),
        0 <= src_limit <= g.num_states(),
        0 <= dst < g.num_states(),
    ensures
        rev_sources(g, src_limit, dst).len() == count_in_sources(g, src_limit, dst),
        strictly_increasing(rev_sources(g, src_limit, dst)),
        forall |j: int| 0 <= j < rev_sources(g, src_limit, dst).len() ==> {
            let s = (#[trigger] rev_sources(g, src_limit, dst)[j]) as int;
            &&& 0 <= s < src_limit
            &&& s != dst
            &&& g.has_edge(s, dst)
        },
        forall |s: int| 0 <= s < src_limit ==> (
            g.has_edge(s, dst)
                <==> exists |j: int| 0 <= j < rev_sources(g, src_limit, dst).len()
                    && rev_sources(g, src_limit, dst)[j] as int == s
        ),
    decreases src_limit,
{
    if src_limit > 0 {
        lemma_rev_sources_props(g, src_limit - 1, dst);
        let prev = rev_sources(g, src_limit - 1, dst);
        let cur = rev_sources(g, src_limit, dst);
        if g.has_edge(src_limit - 1, dst) {
            assert(cur == prev.push((src_limit - 1) as u32));
            assert((src_limit - 1) != dst) by {
                let j = choose |j: int|
                    0 <= j < g.row(src_limit - 1).len()
                        && (#[trigger] g.row(src_limit - 1)[j]) as int == dst;
                assert(g.row(src_limit - 1)[j] as int != src_limit - 1);
            }
            assert forall |s: int| 0 <= s < src_limit implies (
                g.has_edge(s, dst)
                    <==> exists |j: int| 0 <= j < cur.len() && cur[j] as int == s
            ) by {
                if s == src_limit - 1 {
                    assert(cur[prev.len() as int] as int == s);
                } else {
                    if g.has_edge(s, dst) {
                        let j = choose |j: int| 0 <= j < prev.len() && prev[j] as int == s;
                        assert(cur[j] as int == s);
                    }
                    if exists |j: int| 0 <= j < cur.len() && cur[j] as int == s {
                        let j = choose |j: int| 0 <= j < cur.len() && cur[j] as int == s;
                        assert(j < prev.len());
                        assert(prev[j] as int == s);
                    }
                }
            }
        }
    }
}

/// Deduplicate a sorted slice `v[lo..hi]` in place into `v[first..at]`, where `first <= lo`.
/// Preserves `v[0..first]` and `v[hi..v.len()]`.
fn dedup_sorted_into(v: &mut Vec<u32>, lo: usize, hi: usize, first: usize) -> (at: usize)
    requires
        first <= lo <= hi <= old(v)@.len(),
        nondecreasing(old(v)@.subrange(lo as int, hi as int)),
    ensures
        final(v)@.len() == old(v)@.len(),
        first <= at <= hi,
        at - first <= hi - lo,
        forall |p: int| 0 <= p < first ==> final(v)@[p] == old(v)@[p],
        forall |p: int| hi <= p < final(v)@.len() ==> final(v)@[p] == old(v)@[p],
        strictly_increasing(final(v)@.subrange(first as int, at as int)),
        forall |x: u32|
            #[trigger] in_slice(final(v)@, first as int, at as int, x)
                <==> in_slice(old(v)@, lo as int, hi as int, x),
{
    let ghost orig = v@;
    let mut at = first;
    let mut k = lo;
    while k < hi
        invariant
            first <= lo <= k <= hi <= orig.len(),
            first <= at <= k,
            at - first <= k - lo,
            v@.len() == orig.len(),
            nondecreasing(orig.subrange(lo as int, hi as int)),
            forall |p: int| 0 <= p < first ==> v@[p] == orig[p],
            forall |p: int| k <= p < orig.len() ==> v@[p] == orig[p],
            strictly_increasing(v@.subrange(first as int, at as int)),
            at > first ==> v@[at - 1] == orig[k - 1],
            forall |x: u32|
                #[trigger] in_slice(v@, first as int, at as int, x)
                    <==> in_slice(orig, lo as int, k as int, x),
        decreases hi - k,
    {
        let val = v[k];
        if at == first || v[at - 1] != val {
            let ghost prev = v@;
            v.set(at, val);
            proof {
                if at > first {
                    let sr = orig.subrange(lo as int, hi as int);
                    assert(prev[at - 1] == orig[k - 1]);
                    assert(sr[k - 1 - lo] <= sr[k - lo]);
                    assert(prev[at - 1] < val);
                }
                let r_prev = prev.subrange(first as int, at as int);
                let r_new = v@.subrange(first as int, (at + 1) as int);
                assert forall |i: int, j: int| 0 <= i < j < r_new.len() implies r_new[i] < r_new[j] by {
                    if j < r_prev.len() {
                        assert(r_new[i] == r_prev[i] && r_new[j] == r_prev[j]);
                    } else {
                        assert(r_new[j] == val);
                        if i == r_prev.len() - 1 {
                            assert(r_new[i] == prev[at - 1]);
                        } else {
                            assert(r_prev[i] < r_prev[r_prev.len() - 1]);
                            assert(r_prev[r_prev.len() - 1] == prev[at - 1]);
                        }
                    }
                }
                assert forall |x: u32|
                    #[trigger] in_slice(v@, first as int, (at + 1) as int, x)
                        <==> in_slice(orig, lo as int, (k + 1) as int, x)
                by {
                    if in_slice(v@, first as int, (at + 1) as int, x) {
                        let p = choose |p: int| first <= p < at + 1 && v@[p] == x;
                        if p == at as int {
                            assert(orig[k as int] == x);
                        } else {
                            assert(prev[p] == x);
                            assert(in_slice(prev, first as int, at as int, x));
                        }
                    }
                    if in_slice(orig, lo as int, (k + 1) as int, x) {
                        let p = choose |p: int| lo <= p < k + 1 && orig[p] == x;
                        if p == k as int {
                            assert(v@[at as int] == x);
                        } else {
                            assert(in_slice(orig, lo as int, k as int, x));
                            assert(in_slice(prev, first as int, at as int, x));
                            let q = choose |q: int| first <= q < at && prev[q] == x;
                            assert(v@[q] == x);
                        }
                    }
                }
            }
            at = at + 1;
        } else {
            proof {
                assert(v@[at - 1] == val);
                assert forall |x: u32|
                    #[trigger] in_slice(v@, first as int, at as int, x)
                        <==> in_slice(orig, lo as int, (k + 1) as int, x)
                by {
                    if in_slice(orig, lo as int, (k + 1) as int, x) {
                        let p = choose |p: int| lo <= p < k + 1 && orig[p] == x;
                        if p == k as int {
                            assert(v@[at - 1] == x);
                        } else {
                            assert(in_slice(orig, lo as int, k as int, x));
                        }
                    }
                }
            }
        }
        k = k + 1;
    }
    at
}

pub open spec fn row_hi(start: Seq<u32>, s3: int, at: int, u: int) -> int {
    if u + 1 < s3 {
        start[u + 1] as int
    } else {
        at
    }
}

pub open spec fn finalized_row_ok(
    start: Seq<u32>,
    succ: Seq<u32>,
    steps: Seq<(u32, u32)>,
    states: int,
    s3: int,
    at: int,
    u: int,
) -> bool {
    let r = succ.subrange(start[u] as int, row_hi(start, s3, at, u));
    &&& strictly_increasing(r)
    &&& forall |j: int| 0 <= j < r.len() ==> (r[j] as int) < states && (r[j] as int) != u
    &&& forall |t: int| 0 <= t < states ==> (
        (exists |j: int| 0 <= j < r.len() && r[j] as int == t)
            <==> #[trigger] step_in_prefix(steps, steps.len() as int, u, t)
    )
}

/// Pass 4 of `Graph::new`: sort each bucket `orig_start[s]..orig_start[s + 1]` in place,
/// deduplicate into a compacted prefix of `succ`, and rewrite `start` + truncate `succ`.
fn sort_and_dedup_buckets(
    states: usize,
    steps: &Vec<(u32, u32)>,
    mut start: Vec<u32>,
    mut succ: Vec<u32>,
) -> (g: Graph)
    requires
        states <= u32::MAX as usize,
        states < usize::MAX,
        forall |m: int| 0 <= m < steps@.len() && steps@[m].0 != steps@[m].1 ==> {
            &&& (steps@[m].0 as int) < states
            &&& (steps@[m].1 as int) < states
        },
        start@.len() == states + 1,
        forall |a: int, b: int| 0 <= a <= b <= states ==> start@[a] <= start@[b],
        succ@.len() == start@[states as int] as int,
        forall |u: int, p: int|
            0 <= u < states && (#[trigger] start@[u]) <= p < start@[u + 1] ==>
                step_in_prefix(steps@, steps@.len() as int, u, (#[trigger] succ@[p]) as int),
        forall |u: int, t: int|
            0 <= u < states && 0 <= t < states
                && #[trigger] step_in_prefix(steps@, steps@.len() as int, u, t) ==>
                exists |p: int| start@[u] <= p < start@[u + 1] && succ@[p] as int == t,
    ensures
        g.wf(),
        g.num_states() == states as int,
        forall |s: int, t: int| 0 <= s < states && 0 <= t < states ==>
            (g.has_edge(s, t) <==> step_in_prefix(steps@, steps@.len() as int, s, t)),
{
    let ghost orig_start = start@;
    let total = succ.len();
    let mut at: usize = 0;
    let mut s3: usize = 0;
    while s3 < states
        invariant
            states <= u32::MAX as usize,
            states < usize::MAX,
            forall |m: int| 0 <= m < steps@.len() && steps@[m].0 != steps@[m].1 ==> {
                &&& (steps@[m].0 as int) < states
                &&& (steps@[m].1 as int) < states
            },
            s3 <= states,
            start@.len() == states + 1,
            orig_start.len() == states + 1,
            forall |a: int, b: int| 0 <= a <= b <= states ==> orig_start[a] <= orig_start[b],
            total == orig_start[states as int] as usize,
            succ@.len() == total,
            at <= orig_start[s3 as int] as usize,
            forall |u: int| s3 <= u <= states ==> start@[u] == orig_start[u],
            s3 > 0 ==> start@[0] == 0u32,
            s3 == 0 ==> at == 0,
            forall |a: int, b: int| 0 <= a <= b < s3 ==> start@[a] <= start@[b],
            forall |u: int| 0 <= u < s3 ==> start@[u] as usize <= at,
            forall |u: int| 0 <= u < s3 ==>
                #[trigger] finalized_row_ok(start@, succ@, steps@, states as int, s3 as int, at as int, u),
            forall |u: int, p: int|
                s3 <= u < states && (#[trigger] orig_start[u]) <= p < orig_start[u + 1] ==>
                    step_in_prefix(steps@, steps@.len() as int, u, (#[trigger] succ@[p]) as int),
            forall |u: int, t: int|
                s3 <= u < states && 0 <= t < states
                    && #[trigger] step_in_prefix(steps@, steps@.len() as int, u, t) ==>
                    exists |p: int| orig_start[u] <= p < orig_start[u + 1] && succ@[p] as int == t,
        decreases states - s3,
    {
        let lo = start[s3] as usize;
        let hi = start[s3 + 1] as usize;
        let ghost pre_sort_succ = succ@;
        proof {
            assert(orig_start[s3 as int] <= orig_start[(s3 + 1) as int]);
            assert(orig_start[(s3 + 1) as int] <= orig_start[states as int]);
        }
        sort_slice(&mut succ, lo, hi);
        let ghost sorted_succ = succ@;
        let ghost prev_start = start@;
        let first = at;
        start.set(s3, first as u32);
        at = dedup_sorted_into(&mut succ, lo, hi, first);
        proof {
            let r = succ@.subrange(first as int, at as int);
            assert forall |j: int| 0 <= j < r.len() implies
                (r[j] as int) < states && (r[j] as int) != s3 as int
            by {
                assert(succ@[first + j] == r[j]);
                assert(in_slice(succ@, first as int, at as int, r[j]));
                assert(in_slice(sorted_succ, lo as int, hi as int, r[j]));
                assert(in_slice(pre_sort_succ, lo as int, hi as int, r[j]));
                let p0 = choose |p: int| lo <= p < hi && pre_sort_succ[p] == r[j];
                assert(step_in_prefix(steps@, steps@.len() as int, s3 as int, r[j] as int));
                let m = choose |m: int|
                    0 <= m < steps@.len() && steps@[m].0 as int == s3 as int
                        && steps@[m].1 as int == r[j] as int && steps@[m].0 != steps@[m].1;
                assert((steps@[m].1 as int) < states);
            }
            assert forall |t: int| 0 <= t < states implies (
                (exists |j: int| 0 <= j < r.len() && r[j] as int == t)
                    <==> step_in_prefix(steps@, steps@.len() as int, s3 as int, t)
            ) by {
                if exists |j: int| 0 <= j < r.len() && r[j] as int == t {
                    let j = choose |j: int| 0 <= j < r.len() && r[j] as int == t;
                    assert(succ@[first + j] == t as u32);
                    assert(in_slice(succ@, first as int, at as int, t as u32));
                    assert(in_slice(sorted_succ, lo as int, hi as int, t as u32));
                    assert(in_slice(pre_sort_succ, lo as int, hi as int, t as u32));
                    let p0 = choose |p: int| lo <= p < hi && pre_sort_succ[p] == t as u32;
                    assert(step_in_prefix(steps@, steps@.len() as int, s3 as int, t));
                }
                if step_in_prefix(steps@, steps@.len() as int, s3 as int, t) {
                    let p0 = choose |p: int| lo <= p < hi && pre_sort_succ[p] as int == t;
                    assert(in_slice(pre_sort_succ, lo as int, hi as int, t as u32));
                    assert(in_slice(sorted_succ, lo as int, hi as int, t as u32));
                    assert(in_slice(succ@, first as int, at as int, t as u32));
                    let q = choose |q: int| first <= q < at && succ@[q] == t as u32;
                    assert(r[q - first] as int == t);
                }
            }
            assert forall |u: int| 0 <= u < s3 + 1 implies
                #[trigger] finalized_row_ok(start@, succ@, steps@, states as int, (s3 + 1) as int, at as int, u)
            by {
                if u < s3 {
                    assert(finalized_row_ok(prev_start, pre_sort_succ, steps@, states as int, s3 as int, first as int, u));
                    assert(row_hi(prev_start, s3 as int, first as int, u) == start@[u + 1] as int);
                    assert(row_hi(start@, (s3 + 1) as int, at as int, u) == start@[u + 1] as int);
                    assert(succ@.subrange(start@[u] as int, start@[u + 1] as int)
                        =~= pre_sort_succ.subrange(prev_start[u] as int, row_hi(prev_start, s3 as int, first as int, u)));
                } else {
                    assert(row_hi(start@, (s3 + 1) as int, at as int, u) == at as int);
                }
            }
        }
        s3 = s3 + 1;
    }

    let ghost pre_final_start = start@;
    let ghost pre_trunc = succ@;
    start.set(states, at as u32);
    succ.truncate(at);
    let g = Graph { start, succ };
    proof {
        assert(g.start@[0] == 0u32);
        assert(g.start@[states as int] as int == g.succ@.len());
        assert forall |a: int, b: int| 0 <= a <= b <= states implies g.start@[a] <= g.start@[b] by {
            if b < states {
                assert(g.start@[a] == pre_final_start[a] && g.start@[b] == pre_final_start[b]);
            } else if a < states {
                assert(g.start@[a] == pre_final_start[a]);
                assert(g.start@[b] == at as u32);
            }
        }
        assert forall |u: int| 0 <= u < states implies {
            &&& #[trigger] g.row(u) == pre_trunc.subrange(pre_final_start[u] as int, row_hi(pre_final_start, states as int, at as int, u))
            &&& strictly_increasing(g.row(u))
            &&& forall |j: int| 0 <= j < g.row(u).len() ==> (g.row(u)[j] as int) < states && (g.row(u)[j] as int) != u
        } by {
            assert(finalized_row_ok(pre_final_start, pre_trunc, steps@, states as int, states as int, at as int, u));
            assert(g.row(u) =~= pre_trunc.subrange(pre_final_start[u] as int, row_hi(pre_final_start, states as int, at as int, u)));
        }
        assert forall |s: int, t: int| 0 <= s < states && 0 <= t < states implies
            (g.has_edge(s, t) <==> step_in_prefix(steps@, steps@.len() as int, s, t))
        by {
            assert(finalized_row_ok(pre_final_start, pre_trunc, steps@, states as int, states as int, at as int, s));
            assert(g.row(s) =~= pre_trunc.subrange(pre_final_start[s] as int, row_hi(pre_final_start, states as int, at as int, s)));
        }
    }
    g
}

// ============================================================================
// Executable CSR `Graph` methods
// ============================================================================

impl Graph {
    /// Mirror of `live::Graph::new`: counting-sort bucketing by source, per-row sort,
    /// and in-place compaction/deduplication.
    pub fn new(states: usize, steps: &Vec<(u32, u32)>) -> (g: Graph)
        requires
            states <= u32::MAX as usize,
            states < usize::MAX,
            count_non_self(steps@, steps@.len() as int) <= u32::MAX as nat,
            forall |k: int| 0 <= k < steps@.len() && steps@[k].0 != steps@[k].1 ==> {
                &&& (steps@[k].0 as int) < states
                &&& (steps@[k].1 as int) < states
            },
        ensures
            g.wf(),
            g.num_states() == states as int,
            forall |s: int, t: int| 0 <= s < states && 0 <= t < states ==>
                (g.has_edge(s, t) <==> step_in_prefix(steps@, steps@.len() as int, s, t)),
    {
        // Pass 1: count non-self edges per source into `start[s + 1]`.
        let mut start: Vec<u32> = Vec::new();
        let mut idx: usize = 0;
        while idx < states + 1
            invariant
                states <= u32::MAX as usize,
                states < usize::MAX,
                idx <= states + 1,
                start@.len() == idx,
                forall |u: int| 0 <= u < idx ==> start@[u] == 0u32,
            decreases (states + 1) - idx,
        {
            start.push(0);
            idx = idx + 1;
        }

        let mut k: usize = 0;
        while k < steps.len()
            invariant
                states <= u32::MAX as usize,
                states < usize::MAX,
                count_non_self(steps@, steps@.len() as int) <= u32::MAX as nat,
                forall |m: int| 0 <= m < steps@.len() && steps@[m].0 != steps@[m].1 ==> {
                    &&& (steps@[m].0 as int) < states
                    &&& (steps@[m].1 as int) < states
                },
                k <= steps@.len(),
                start@.len() == states + 1,
                start@[0] == 0u32,
                forall |s: int| 0 <= s < states ==>
                    start@[s + 1] as nat == #[trigger] count_src(steps@, k as int, s),
                count_non_self(steps@, k as int) <= count_non_self(steps@, steps@.len() as int),
            decreases steps@.len() - k,
        {
            let (s, t) = steps[k];
            if s != t {
                proof {
                    lemma_count_src_le_non_self(steps@, (k + 1) as int, s as int);
                    lemma_non_self_mono(steps@, (k + 1) as int, steps@.len() as int);
                    assert(count_src(steps@, (k + 1) as int, s as int)
                        == count_src(steps@, k as int, s as int) + 1);
                }
                let prev = start[s as usize + 1];
                start.set(s as usize + 1, prev + 1);
                proof {
                    assert forall |ss: int| 0 <= ss < states implies
                        start@[ss + 1] as nat == #[trigger] count_src(steps@, (k + 1) as int, ss)
                    by {
                        if ss == s as int {
                            assert(start@[ss + 1] as nat == prev as nat + 1);
                        } else {
                            assert(start@[ss + 1] as nat == count_src(steps@, k as int, ss));
                        }
                    }
                }
            } else {
                proof {
                    lemma_non_self_mono(steps@, (k + 1) as int, steps@.len() as int);
                    assert forall |ss: int| 0 <= ss < states implies
                        start@[ss + 1] as nat == #[trigger] count_src(steps@, (k + 1) as int, ss)
                    by {
                        assert(start@[ss + 1] as nat == count_src(steps@, k as int, ss));
                    }
                }
            }
            k = k + 1;
        }

        // Pass 2: prefix sums in `start`.
        let mut s: usize = 0;
        while s < states
            invariant
                states <= u32::MAX as usize,
                states < usize::MAX,
                count_non_self(steps@, steps@.len() as int) <= u32::MAX as nat,
                forall |m: int| 0 <= m < steps@.len() && steps@[m].0 != steps@[m].1 ==> {
                    &&& (steps@[m].0 as int) < states
                    &&& (steps@[m].1 as int) < states
                },
                s <= states,
                start@.len() == states + 1,
                forall |u: int| 0 <= u <= s ==> start@[u] as nat == sum_count_src(steps@, u),
                forall |u: int| s < u <= states ==>
                    start@[u] as nat == count_src(steps@, steps@.len() as int, u - 1),
            decreases states - s,
        {
            proof {
                lemma_sum_count_src_mono(steps@, (s + 1) as int, states as int);
                lemma_sum_count_src_prefix_full(steps@, states as int);
                lemma_sum_count_src_eq_non_self(steps@, states as int, steps@.len() as int);
            }
            let a = start[s];
            let b = start[s + 1];
            start.set(s + 1, a + b);
            s = s + 1;
        }

        let ghost orig_start = start@;
        let total = start[states] as usize;
        proof {
            lemma_sum_count_src_prefix_full(steps@, states as int);
            lemma_sum_count_src_eq_non_self(steps@, states as int, steps@.len() as int);
            assert(total as nat == count_non_self(steps@, steps@.len() as int));
            assert forall |a: int, b: int| 0 <= a <= b <= states implies orig_start[a] <= orig_start[b] by {
                lemma_sum_count_src_mono(steps@, a, b);
            }
        }

        // Pass 3: scatter non-self targets into `succ[start[s]..start[s+1]]`.
        let mut fill: Vec<u32> = Vec::new();
        let mut f_idx: usize = 0;
        while f_idx < states + 1
            invariant
                states <= u32::MAX as usize,
                states < usize::MAX,
                f_idx <= states + 1,
                orig_start.len() == states + 1,
                start@ == orig_start,
                fill@.len() == f_idx,
                forall |u: int| 0 <= u < f_idx ==> fill@[u] == orig_start[u],
            decreases (states + 1) - f_idx,
        {
            fill.push(start[f_idx]);
            f_idx = f_idx + 1;
        }

        let mut succ: Vec<u32> = Vec::new();
        let mut z_idx: usize = 0;
        while z_idx < total
            invariant
                z_idx <= total,
                succ@.len() == z_idx,
            decreases total - z_idx,
        {
            succ.push(0);
            z_idx = z_idx + 1;
        }

        proof {
            assert forall |u: int| 0 <= u < states implies {
                &&& (#[trigger] fill@[u]) as nat == orig_start[u] as nat + count_src(steps@, 0, u)
                &&& fill@[u] <= orig_start[u + 1]
            } by {
                assert(orig_start[u] <= orig_start[u + 1]);
            }
        }

        let mut k2: usize = 0;
        while k2 < steps.len()
            invariant
                states <= u32::MAX as usize,
                states < usize::MAX,
                forall |m: int| 0 <= m < steps@.len() && steps@[m].0 != steps@[m].1 ==> {
                    &&& (steps@[m].0 as int) < states
                    &&& (steps@[m].1 as int) < states
                },
                k2 <= steps@.len(),
                start@ == orig_start,
                orig_start.len() == states + 1,
                forall |u: int| 0 <= u <= states ==> orig_start[u] as nat == sum_count_src(steps@, u),
                forall |a: int, b: int| 0 <= a <= b <= states ==> orig_start[a] <= orig_start[b],
                total == orig_start[states as int] as usize,
                succ@.len() == total,
                fill@.len() == states + 1,
                forall |u: int| 0 <= u < states ==> {
                    &&& (#[trigger] fill@[u]) as nat == orig_start[u] as nat + count_src(steps@, k2 as int, u)
                    &&& fill@[u] <= orig_start[u + 1]
                },
                // Every written slot in bucket `u` came from a non-self edge `(u, t)` in `steps[0..k2]`.
                forall |u: int, p: int|
                    0 <= u < states && (#[trigger] orig_start[u]) <= p < fill@[u] ==>
                        step_in_prefix(steps@, k2 as int, u, (#[trigger] succ@[p]) as int),
                // Every non-self edge `(u, t)` in `steps[0..k2]` appears in bucket `u`.
                forall |u: int, t: int|
                    0 <= u < states && 0 <= t < states && #[trigger] step_in_prefix(steps@, k2 as int, u, t) ==>
                        exists |p: int| orig_start[u] <= p < fill@[u] && succ@[p] as int == t,
            decreases steps@.len() - k2,
        {
            let (s2, t2) = steps[k2];
            if s2 != t2 {
                let pos = fill[s2 as usize];
                proof {
                    lemma_count_src_mono(steps@, (k2 + 1) as int, steps@.len() as int, s2 as int);
                    assert(orig_start[s2 as int] as nat + count_src(steps@, (k2 + 1) as int, s2 as int)
                        <= orig_start[(s2 + 1) as int] as nat);
                    lemma_sum_count_src_mono(steps@, (s2 + 1) as int, states as int);
                }
                let ghost prev_succ = succ@;
                let ghost prev_fill = fill@;
                succ.set(pos as usize, t2);
                fill.set(s2 as usize, pos + 1);
                proof {
                    assert forall |u: int, p: int|
                        0 <= u < states && (#[trigger] orig_start[u]) <= p < fill@[u] implies
                            step_in_prefix(steps@, (k2 + 1) as int, u, (#[trigger] succ@[p]) as int)
                    by {
                        if u == s2 as int && p == pos as int {
                            assert(steps@[k2 as int] == (s2, t2));
                            assert(succ@[p] == t2);
                        } else {
                            assert(p < prev_fill[u]);
                            assert(succ@[p] == prev_succ[p]);
                            let m = choose |m: int|
                                0 <= m < k2 && steps@[m].0 as int == u
                                    && steps@[m].1 as int == prev_succ[p] as int
                                    && u != prev_succ[p] as int;
                            assert(0 <= m < k2 + 1);
                        }
                    }
                    assert forall |u: int, t: int|
                        0 <= u < states && 0 <= t < states
                            && #[trigger] step_in_prefix(steps@, (k2 + 1) as int, u, t)
                        implies exists |p: int| orig_start[u] <= p < fill@[u] && succ@[p] as int == t
                    by {
                        let m = choose |m: int|
                            0 <= m < k2 + 1 && steps@[m].0 as int == u
                                && steps@[m].1 as int == t && u != t;
                        if m == k2 as int {
                            assert(u == s2 as int && t == t2 as int);
                            assert(orig_start[u] <= pos < fill@[u] && succ@[pos as int] as int == t);
                        } else {
                            assert(step_in_prefix(steps@, k2 as int, u, t));
                            let p = choose |p: int|
                                orig_start[u] <= p < prev_fill[u] && prev_succ[p] as int == t;
                            assert(p != pos as int);
                            assert(orig_start[u] <= p < fill@[u] && succ@[p] as int == t);
                        }
                    }
                }
            } else {
                proof {
                    assert forall |u: int, t: int|
                        0 <= u < states && 0 <= t < states
                            && #[trigger] step_in_prefix(steps@, (k2 + 1) as int, u, t)
                        implies exists |p: int| orig_start[u] <= p < fill@[u] && succ@[p] as int == t
                    by {
                        let m = choose |m: int|
                            0 <= m < k2 + 1 && steps@[m].0 as int == u
                                && steps@[m].1 as int == t && u != t;
                        assert(m < k2);
                        assert(step_in_prefix(steps@, k2 as int, u, t));
                    }
                }
            }
            k2 = k2 + 1;
        }

        // Pass 4: sort each bucket `[lo, hi)` and compact/dedup in place.
        sort_and_dedup_buckets(states, steps, start, succ)
    }

    pub fn states(&self) -> (n: usize)
        requires
            self.wf(),
        ensures
            n as int == self.num_states(),
            n < usize::MAX,
    {
        self.start.len() - 1
    }

    /// Mirror of `live::Graph::successors(s)`: returns the non-stuttering successor row of `s`.
    pub fn successors_vec(&self, s: u32) -> (out: Vec<u32>)
        requires
            self.wf(),
            (s as int) < self.num_states(),
        ensures
            out@ == self.row(s as int),
    {
        let lo = self.start[s as usize] as usize;
        let hi = self.start[s as usize + 1] as usize;
        let mut out: Vec<u32> = Vec::new();
        let mut e: usize = lo;
        while e < hi
            invariant
                self.wf(),
                (s as int) < self.num_states(),
                lo == self.start@[s as int] as usize,
                hi == self.start@[(s as int) + 1] as usize,
                lo <= e <= hi <= self.succ@.len(),
                out@.len() == e - lo,
                forall |j: int| 0 <= j < out@.len() ==> out@[j] == self.succ@[lo + j],
            decreases hi - e,
        {
            out.push(self.succ[e]);
            e = e + 1;
        }
        proof {
            assert(out@ =~= self.row(s as int));
        }
        out
    }

    /// Mirror of `live::Graph::reverse`: counting-sort transpose preserving strict row ordering.
    pub fn reverse(&self) -> (rev: Graph)
        requires
            self.wf(),
        ensures
            rev.is_reverse_of(self),
    {
        let n = self.states();
        let mut start: Vec<u32> = Vec::new();
        let mut idx: usize = 0;
        while idx < n + 1
            invariant
                n == self.num_states(),
                n <= u32::MAX as usize,
                n < usize::MAX,
                idx <= n + 1,
                start@.len() == idx,
                forall |u: int| 0 <= u < idx ==> start@[u] == 0u32,
            decreases (n + 1) - idx,
        {
            start.push(0);
            idx = idx + 1;
        }

        // Pass 1: count indegree of each target state `t`.
        let mut k: usize = 0;
        while k < self.succ.len()
            invariant
                self.wf(),
                n == self.num_states(),
                k <= self.succ@.len(),
                self.succ@.len() <= u32::MAX as int,
                start@.len() == n + 1,
                start@[0] == 0u32,
                forall |t: int| 0 <= t < n ==>
                    start@[t + 1] as nat == count_val(self.succ@, k as int, t),
            decreases self.succ@.len() - k,
        {
            let t = self.succ[k];
            proof {
                lemma_succ_in_range(self, k as int);
                lemma_count_val_le_len(self.succ@, (k + 1) as int, t as int);
                assert(count_val(self.succ@, (k + 1) as int, t as int)
                    == count_val(self.succ@, k as int, t as int) + 1);
            }
            let prev = start[t as usize + 1];
            start.set(t as usize + 1, prev + 1);
            proof {
                assert forall |tt: int| 0 <= tt < n implies
                    start@[tt + 1] as nat == #[trigger] count_val(self.succ@, (k + 1) as int, tt)
                by {
                    if tt == t as int {
                        assert(start@[tt + 1] as nat == prev as nat + 1);
                    } else {
                        assert(start@[tt + 1] as nat == count_val(self.succ@, k as int, tt));
                    }
                }
            }
            k = k + 1;
        }

        // Pass 2: prefix sums in `start`.
        let mut s: usize = 0;
        while s < n
            invariant
                self.wf(),
                n == self.num_states(),
                s <= n,
                self.succ@.len() <= u32::MAX as int,
                start@.len() == n + 1,
                forall |u: int| 0 <= u <= s ==> start@[u] as nat == sum_count_val(self.succ@, u),
                forall |u: int| s < u <= n ==>
                    start@[u] as nat == count_val(self.succ@, self.succ@.len() as int, u - 1),
            decreases n - s,
        {
            proof {
                lemma_sum_count_val_mono(self.succ@, (s + 1) as int, n as int);
                lemma_sum_count_val_prefix_full(self.succ@, n as int);
                lemma_all_succ_in_range(self);
                lemma_sum_count_val_eq_len(self.succ@, n as int, self.succ@.len() as int);
            }
            let a = start[s];
            let b = start[s + 1];
            start.set(s + 1, a + b);
            s = s + 1;
        }

        let ghost rev_start = start@;
        proof {
            lemma_sum_count_val_prefix_full(self.succ@, n as int);
            lemma_all_succ_in_range(self);
            lemma_sum_count_val_eq_len(self.succ@, n as int, self.succ@.len() as int);
            assert forall |a: int, b: int| 0 <= a <= b <= n implies rev_start[a] <= rev_start[b] by {
                lemma_sum_count_val_mono(self.succ@, a, b);
            }
        }

        let mut fill: Vec<u32> = Vec::new();
        let mut f_idx: usize = 0;
        while f_idx < n + 1
            invariant
                n == self.num_states(),
                n <= u32::MAX as usize,
                n < usize::MAX,
                f_idx <= n + 1,
                rev_start.len() == n + 1,
                start@ == rev_start,
                fill@.len() == f_idx,
                forall |u: int| 0 <= u < f_idx ==> fill@[u] == rev_start[u],
            decreases (n + 1) - f_idx,
        {
            fill.push(start[f_idx]);
            f_idx = f_idx + 1;
        }

        let total = self.succ.len();
        let mut succ: Vec<u32> = Vec::new();
        let mut z_idx: usize = 0;
        while z_idx < total
            invariant
                z_idx <= total,
                succ@.len() == z_idx,
            decreases total - z_idx,
        {
            succ.push(0);
            z_idx = z_idx + 1;
        }

        proof {
            assert forall |t: int| 0 <= t < n implies {
                let expected = rev_sources(self, 0, t);
                &&& (#[trigger] fill@[t]) as int == rev_start[t] as int + expected.len()
                &&& fill@[t] <= rev_start[t + 1]
                &&& succ@.subrange(rev_start[t] as int, fill@[t] as int) == expected
            } by {
                assert(rev_start[t] <= rev_start[n as int]);
                assert(succ@.subrange(rev_start[t] as int, fill@[t] as int) =~= Seq::empty());
            }
        }

        // Pass 3: scatter sources `0..n as u32` in increasing order into each target's bucket
        // (mirrors `for s in 0..n as u32` in `crates/spock_engine/src/live.rs:132`).
        let limit: u32 = n as u32;
        let mut src: u32 = 0;
        while src < limit
            invariant
                self.wf(),
                n == self.num_states(),
                limit as usize == n,
                src <= limit,
                start@ == rev_start,
                rev_start.len() == n + 1,
                forall |u: int| 0 <= u <= n ==> rev_start[u] as nat == sum_count_val(self.succ@, u),
                forall |a: int, b: int| 0 <= a <= b <= n ==> rev_start[a] <= rev_start[b],
                total == self.succ@.len(),
                rev_start[n as int] as int == total,
                succ@.len() == total,
                fill@.len() == n + 1,
                forall |t: int| 0 <= t < n ==> {
                    let expected = rev_sources(self, src as int, t);
                    &&& (#[trigger] fill@[t]) as int == rev_start[t] as int + expected.len()
                    &&& fill@[t] <= rev_start[t + 1]
                    &&& succ@.subrange(rev_start[t] as int, fill@[t] as int) == expected
                },
            decreases limit - src,
        {
            let lo = self.start[src as usize] as usize;
            let hi = self.start[src as usize + 1] as usize;
            let mut e: usize = lo;
            while e < hi
                invariant
                    self.wf(),
                    n == self.num_states(),
                    limit as usize == n,
                    src < limit,
                    lo == self.start@[src as int] as usize,
                    hi == self.start@[(src as int) + 1] as usize,
                    lo <= e <= hi <= total,
                    start@ == rev_start,
                    rev_start.len() == n + 1,
                    forall |u: int| 0 <= u <= n ==> rev_start[u] as nat == sum_count_val(self.succ@, u),
                    forall |a: int, b: int| 0 <= a <= b <= n ==> rev_start[a] <= rev_start[b],
                    rev_start[n as int] as int == total,
                    succ@.len() == total,
                    fill@.len() == n + 1,
                    forall |t: int| 0 <= t < n ==> {
                        let base = rev_sources(self, src as int, t);
                        let seen = exists |j: int| 0 <= j < e - lo && (#[trigger] self.succ@[lo + j]) as int == t;
                        let expected = if seen { base.push(src) } else { base };
                        &&& (#[trigger] fill@[t]) as int == rev_start[t] as int + expected.len()
                        &&& fill@[t] <= rev_start[t + 1]
                        &&& succ@.subrange(rev_start[t] as int, fill@[t] as int) == expected
                    },
                decreases hi - e,
            {
                let t = self.succ[e];
                proof {
                    let r = self.row(src as int);
                    assert(r[e - lo] == t);
                    assert((t as int) < n);
                    // `t` has not been seen earlier in `lo..e` because `r` is strictly increasing.
                    assert(!(exists |j: int| 0 <= j < e - lo && (#[trigger] self.succ@[lo + j]) as int == t as int)) by {
                        if exists |j: int| 0 <= j < e - lo && (#[trigger] self.succ@[lo + j]) as int == t as int {
                            let j = choose |j: int| 0 <= j < e - lo && (#[trigger] self.succ@[lo + j]) as int == t as int;
                            assert(r[j] < r[e - lo]);
                        }
                    }
                    // Prove `fill[t] < rev_start[t + 1] <= total`.
                    lemma_rev_sources_props(self, src as int, t as int);
                    lemma_rev_sources_props(self, (src as int) + 1, t as int);
                    lemma_count_in_sources_mono(self, (src as int) + 1, n as int, t as int);
                    lemma_count_val_eq_in_sources(self, n as int, t as int);
                    assert(self.has_edge(src as int, t as int)) by {
                        assert(r[e - lo] == t);
                    }
                }
                let pos = fill[t as usize];
                let ghost prev_succ = succ@;
                let ghost prev_fill = fill@;
                succ.set(pos as usize, src);
                fill.set(t as usize, pos + 1);
                proof {
                    assert forall |tt: int| 0 <= tt < n implies {
                        let base = rev_sources(self, src as int, tt);
                        let seen = exists |j: int| 0 <= j < e + 1 - lo && (#[trigger] self.succ@[lo + j]) as int == tt;
                        let expected = if seen { base.push(src) } else { base };
                        &&& (#[trigger] fill@[tt]) as int == rev_start[tt] as int + expected.len()
                        &&& fill@[tt] <= rev_start[tt + 1]
                        &&& succ@.subrange(rev_start[tt] as int, fill@[tt] as int) == expected
                    } by {
                        let base = rev_sources(self, src as int, tt);
                        if tt == t as int {
                            assert(self.succ@[lo + (e - lo)] as int == tt);
                            assert(succ@.subrange(rev_start[tt] as int, fill@[tt] as int)
                                =~= prev_succ.subrange(rev_start[tt] as int, prev_fill[tt] as int).push(src));
                        } else {
                            assert(succ@.subrange(rev_start[tt] as int, fill@[tt] as int)
                                =~= prev_succ.subrange(rev_start[tt] as int, prev_fill[tt] as int));
                        }
                    }
                }
                e = e + 1;
            }
            proof {
                assert forall |t: int| 0 <= t < n implies {
                    let expected = rev_sources(self, (src as int) + 1, t);
                    &&& (#[trigger] fill@[t]) as int == rev_start[t] as int + expected.len()
                    &&& fill@[t] <= rev_start[t + 1]
                    &&& succ@.subrange(rev_start[t] as int, fill@[t] as int) == expected
                } by {
                    let seen = exists |j: int| 0 <= j < hi - lo && (#[trigger] self.succ@[lo + j]) as int == t;
                    assert(seen <==> self.has_edge(src as int, t)) by {
                        let r = self.row(src as int);
                        if seen {
                            let j = choose |j: int| 0 <= j < hi - lo && (#[trigger] self.succ@[lo + j]) as int == t;
                            assert(r[j] as int == t);
                        }
                        if self.has_edge(src as int, t) {
                            let j = choose |j: int| 0 <= j < r.len() && r[j] as int == t;
                            assert(self.succ@[lo + j] as int == t);
                        }
                    }
                }
            }
            src = src + 1;
        }

        let rev = Graph { start, succ };
        proof {
            assert forall |t: int| 0 <= t < n implies {
                &&& (#[trigger] rev.row(t)) == rev_sources(self, n as int, t)
            } by {
                lemma_rev_sources_props(self, n as int, t);
                lemma_count_val_eq_in_sources(self, n as int, t);
                assert(fill@[t] as int == rev_start[t + 1] as int);
            }
            assert forall |t: int| 0 <= t < n implies {
                let r = #[trigger] rev.row(t);
                &&& strictly_increasing(r)
                &&& forall |j: int| 0 <= j < r.len() ==> (r[j] as int) < n && (r[j] as int) != t
            } by {
                lemma_rev_sources_props(self, n as int, t);
            }
            assert forall |t: int, s: int| 0 <= t < n && 0 <= s < n implies
                (rev.has_edge(t, s) <==> self.has_edge(s, t))
            by {
                lemma_rev_sources_props(self, n as int, t);
                assert(rev.row(t) == rev_sources(self, n as int, t));
            }
        }
        rev
    }

    /// Binary search `partition_point(|t| *t < s)` on `self.succ[lo..hi]`.
    fn partition_point_row(&self, s: u32) -> (below: usize)
        requires
            self.wf(),
            (s as int) < self.num_states(),
        ensures
            below as int == partition_point_spec(self.row(s as int), s),
            below <= self.row(s as int).len(),
    {
        let lo = self.start[s as usize] as usize;
        let hi = self.start[s as usize + 1] as usize;
        let len = hi - lo;
        let mut l: usize = 0;
        let mut r: usize = len;
        while l < r
            invariant
                self.wf(),
                (s as int) < self.num_states(),
                lo == self.start@[s as int] as usize,
                hi == self.start@[s as int + 1] as usize,
                len == hi - lo,
                l <= r <= len,
                forall |j: int| 0 <= j < l ==> self.row(s as int)[j] < s,
                forall |j: int| r <= j < len ==> self.row(s as int)[j] > s,
            decreases r - l,
        {
            let mid = l + (r - l) / 2;
            if self.succ[lo + mid] < s {
                proof {
                    let row = self.row(s as int);
                    assert(row[mid as int] == self.succ@[lo + mid]);
                    assert forall |j: int| 0 <= j < mid + 1 implies row[j] < s by {
                        if j < mid as int {
                            assert(row[j] < row[mid as int]);
                        }
                    }
                }
                l = mid + 1;
            } else {
                proof {
                    let row = self.row(s as int);
                    assert(row[mid as int] == self.succ@[lo + mid]);
                    assert(row[mid as int] != s);
                    assert(row[mid as int] > s);
                    assert forall |j: int| mid <= j < len implies row[j] > s by {
                        if j > mid as int {
                            assert(row[mid as int] < row[j]);
                        }
                    }
                }
                r = mid;
            }
        }
        proof {
            lemma_partition_point_unique(self.row(s as int), s, l as int);
        }
        l
    }

    /// Mirror of `live::Graph::steps`: returns the sorted `(target, step_id)` sequence
    /// including `(s, STUTTER)`.
    pub fn steps(&self, s: u32) -> (out: Vec<(u32, u32)>)
        requires
            self.wf(),
            (s as int) < self.num_states(),
        ensures
            out@ == self.expected_steps(s as int),
    {
        let lo = self.start[s as usize] as usize;
        let hi = self.start[s as usize + 1] as usize;
        let below = self.partition_point_row(s);
        let at = lo + below;
        let mut out: Vec<(u32, u32)> = Vec::new();
        let mut e: usize = lo;
        while e < at
            invariant
                self.wf(),
                (s as int) < self.num_states(),
                lo == self.start@[s as int] as usize,
                hi == self.start@[s as int + 1] as usize,
                below == partition_point_spec(self.row(s as int), s),
                at == lo + below,
                lo <= e <= at <= hi,
                out@.len() == e - lo,
                forall |i: int| 0 <= i < e - lo ==> out@[i] == (self.succ@[lo + i], (lo + i) as u32),
            decreases at - e,
        {
            out.push((self.succ[e], e as u32));
            e = e + 1;
        }
        out.push((s, STUTTER));
        let mut e2: usize = at;
        while e2 < hi
            invariant
                self.wf(),
                (s as int) < self.num_states(),
                lo == self.start@[s as int] as usize,
                hi == self.start@[s as int + 1] as usize,
                below == partition_point_spec(self.row(s as int), s),
                at == lo + below,
                at <= e2 <= hi,
                out@.len() == below + 1 + (e2 - at),
                forall |i: int| 0 <= i < below ==> out@[i] == (self.succ@[lo + i], (lo + i) as u32),
                out@[below as int] == (s, STUTTER),
                forall |j: int| below + 1 <= j < out@.len() ==>
                    out@[j] == (self.succ@[at + (j - below - 1)], (at + (j - below - 1)) as u32),
            decreases hi - e2,
        {
            out.push((self.succ[e2], e2 as u32));
            e2 = e2 + 1;
        }
        proof {
            assert(out@ =~= self.expected_steps(s as int));
        }
        out
    }

    /// Mirror of `live::Graph::step`: returns the `k`-th element of `steps(s)`, if in range.
    pub fn step(&self, s: u32, k: u32) -> (res: Option<(u32, u32)>)
        requires
            self.wf(),
            (s as int) < self.num_states(),
        ensures
            match res {
                Some(pair) => (k as int) < self.expected_steps(s as int).len()
                    && pair == self.expected_steps(s as int)[k as int],
                None => (k as int) >= self.expected_steps(s as int).len(),
            },
    {
        let lo = self.start[s as usize] as usize;
        let hi = self.start[s as usize + 1] as usize;
        let deg = hi - lo;
        proof {
            lemma_partition_point_props(self.row(s as int), s);
        }
        let k = k as usize;
        if k > deg {
            return None;
        }
        let below = self.partition_point_row(s);
        if k < below {
            Some((self.succ[lo + k], (lo + k) as u32))
        } else if k == below {
            Some((s, STUTTER))
        } else {
            Some((self.succ[lo + k - 1], (lo + k - 1) as u32))
        }
    }
}

// ============================================================================
// Small arithmetic helper lemmas
// ============================================================================

proof fn lemma_count_src_le_non_self(steps: Seq<(u32, u32)>, len: int, src: int)
    requires
        0 <= len <= steps.len(),
    ensures
        count_src(steps, len, src) <= count_non_self(steps, len),
    decreases len,
{
    if len > 0 {
        lemma_count_src_le_non_self(steps, len - 1, src);
    }
}

proof fn lemma_non_self_mono(steps: Seq<(u32, u32)>, a: int, b: int)
    requires
        0 <= a <= b <= steps.len(),
    ensures
        count_non_self(steps, a) <= count_non_self(steps, b),
    decreases b - a,
{
    if a < b {
        lemma_non_self_mono(steps, a, b - 1);
    }
}

proof fn lemma_sum_count_src_mono(steps: Seq<(u32, u32)>, a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        sum_count_src(steps, a) <= sum_count_src(steps, b),
    decreases b - a,
{
    if a < b {
        lemma_sum_count_src_mono(steps, a, b - 1);
    }
}

proof fn lemma_count_val_le_len(succ: Seq<u32>, len: int, dst: int)
    requires
        0 <= len <= succ.len(),
    ensures
        count_val(succ, len, dst) <= len as nat,
    decreases len,
{
    if len > 0 {
        lemma_count_val_le_len(succ, len - 1, dst);
    }
}

proof fn lemma_sum_count_val_mono(succ: Seq<u32>, a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        sum_count_val(succ, a) <= sum_count_val(succ, b),
    decreases b - a,
{
    if a < b {
        lemma_sum_count_val_mono(succ, a, b - 1);
    }
}

proof fn lemma_count_in_sources_mono(g: &Graph, a: int, b: int, dst: int)
    requires
        0 <= a <= b,
    ensures
        count_in_sources(g, a, dst) <= count_in_sources(g, b, dst),
    decreases b - a,
{
    if a < b {
        lemma_count_in_sources_mono(g, a, b - 1, dst);
    }
}

proof fn lemma_succ_in_range(g: &Graph, k: int)
    requires
        g.wf(),
        0 <= k < g.succ@.len(),
    ensures
        (g.succ@[k] as int) < g.num_states(),
{
    let s = lemma_find_row(g, k, g.num_states());
    let lo = g.start@[s] as int;
    let r = g.row(s);
    assert(r[k - lo] == g.succ@[k]);
}

proof fn lemma_find_row(g: &Graph, k: int, hi: int) -> (s: int)
    requires
        g.wf(),
        0 <= hi <= g.num_states(),
        0 <= k < g.start@[hi] as int,
    ensures
        0 <= s < hi,
        g.start@[s] as int <= k < g.start@[s + 1] as int,
    decreases hi,
{
    if k >= g.start@[hi - 1] as int {
        hi - 1
    } else {
        lemma_find_row(g, k, hi - 1)
    }
}

proof fn lemma_all_succ_in_range(g: &Graph)
    requires
        g.wf(),
    ensures
        forall |k: int| 0 <= k < g.succ@.len() ==> (g.succ@[k] as int) < g.num_states(),
{
    assert forall |k: int| 0 <= k < g.succ@.len() implies (g.succ@[k] as int) < g.num_states() by {
        lemma_succ_in_range(g, k);
    }
}

fn main() {}

} // verus!
