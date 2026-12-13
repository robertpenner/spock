//! Verus formal verification of spock's pure-past finite-prefix monitor
//! (`crates/spock_engine/src/past.rs`).
//!
//! Proves directly on the Rust implementation (with 0 `assume` / 0 `admit`):
//! 1. `MonitorBits` bit-packing safety, non-interference, and word-level extensionality.
//! 2. `MonitorPlan::new` enforces DAG acyclicity, slot retention for every past-operator
//!    read, valid roots, and slot injectivity (eliminating all panics / `.expect(...)`).
//! 3. Online monitor soundness (`initialize`, `advance`, `label`) against the direct
//!    bounded-quantifier trace semantics of `TypedTLA/Past.lean` for all DAGs, all trace
//!    lengths, and all user-state types.
//! 4. Exact bitwise stutter-idempotence (`next.words@ == prev.words@`) for the
//!    stutter-invariant fragment (`Once`, `Historically`, `Since`, `PrevDistinct`).

use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Core types (mirroring crates/spock_engine/src/past.rs)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct NodeId(pub usize);

#[derive(Clone, Copy)]
pub enum Node<A> {
    Atom(A),
    Not(NodeId),
    And(NodeId, NodeId),
    Or(NodeId, NodeId),
    Implies(NodeId, NodeId),
    Once(NodeId),
    Historically(NodeId),
    Since(NodeId, NodeId),
    Previously(NodeId),
    WeakPreviously(NodeId),
    PrevDistinct(NodeId),
}

#[derive(PartialEq, Eq)]
pub enum PlanError {
    InvalidOperand { node: NodeId, operand: NodeId },
    InvalidRoot(NodeId),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum UserStep {
    Stutter,
    Change,
}

impl UserStep {
    pub open spec fn matches_states<S>(self, prev: S, curr: S) -> bool {
        match self {
            UserStep::Stutter => prev == curr,
            UserStep::Change => prev != curr,
        }
    }
}

// ---------------------------------------------------------------------------
// Packed bitvector state (MonitorBits) + bit-level algebra
// ---------------------------------------------------------------------------

pub struct MonitorBits {
    pub words: Vec<u64>,
}

pub open spec fn div_ceil_64(n: int) -> int {
    if n <= 0 { 0 } else { (n - 1) / 64 + 1 }
}

pub open spec fn word_bit(word: u64, bit: int) -> bool {
    0 <= bit < 64 && ((word & (1u64 << (bit as u64))) != 0u64)
}

impl MonitorBits {
    pub open spec fn bit_at(&self, index: int) -> bool {
        0 <= index
            && (index / 64) < self.words@.len()
            && word_bit(self.words@[index / 64], index % 64)
    }

    pub open spec fn wf(&self, bit_count: int) -> bool {
        &&& bit_count >= 0
        &&& self.words@.len() == div_ceil_64(bit_count)
        &&& forall |i: int| bit_count <= i < self.words@.len() * 64 ==> !self.bit_at(i)
    }

    pub fn empty(bit_count: usize) -> (res: Self)
        ensures
            res.wf(bit_count as int),
            forall |i: int| 0 <= i < bit_count ==> !res.bit_at(i),
    {
        let word_len = if bit_count == 0 { 0 } else { (bit_count - 1) / 64 + 1 };
        let mut words: Vec<u64> = Vec::with_capacity(word_len);
        let mut w: usize = 0;
        while w < word_len
            invariant
                w <= word_len,
                word_len == div_ceil_64(bit_count as int),
                words@.len() == w,
                forall |k: int| 0 <= k < w ==> words@[k] == 0u64,
            decreases word_len - w,
        {
            words.push(0u64);
            w = w + 1;
        }
        let res = MonitorBits { words };
        proof {
            assert forall |i: int| 0 <= i < res.words@.len() * 64 implies !res.bit_at(i) by {
                let wi = i / 64;
                let bi = (i % 64) as u64;
                assert(0 <= wi < res.words@.len());
                assert(res.words@[wi] == 0u64);
                assert(bi < 64u64);
                assert((0u64 & (1u64 << bi)) == 0u64) by (bit_vector);
            }
        }
        res
    }

    pub fn get(&self, index: usize, Ghost(bit_count): Ghost<int>) -> (res: bool)
        requires
            self.wf(bit_count),
            index < bit_count,
        ensures
            res == self.bit_at(index as int),
    {
        let word_idx = index / 64;
        let bit_idx = (index % 64) as u64;
        assert(word_idx < self.words@.len());
        (self.words[word_idx] & (1u64 << bit_idx)) != 0
    }

    pub fn set(&mut self, index: usize, Ghost(bit_count): Ghost<int>)
        requires
            old(self).wf(bit_count),
            index < bit_count,
        ensures
            final(self).wf(bit_count),
            final(self).bit_at(index as int),
            forall |j: int| 0 <= j < bit_count && j != index as int
                ==> final(self).bit_at(j) == old(self).bit_at(j),
    {
        let word_idx = index / 64;
        let bit_idx = (index % 64) as u64;
        assert(word_idx < self.words@.len());
        let old_word = self.words[word_idx];
        let new_word = old_word | (1u64 << bit_idx);
        self.words.set(word_idx, new_word);
        proof {
            lemma_or_sets_bit(old_word, bit_idx);
            assert(self.bit_at(index as int));
            assert forall |j: int| 0 <= j < self.words@.len() * 64 && j != index as int
                implies self.bit_at(j) == old(self).bit_at(j) by {
                let wj = j / 64;
                let bj = (j % 64) as u64;
                if wj == word_idx as int {
                    assert(bj != bit_idx);
                    lemma_or_preserves_other_bits(old_word, bit_idx, bj);
                } else {
                    assert(self.words@[wj] == old(self).words@[wj]);
                }
            }
        }
    }
}

proof fn lemma_or_sets_bit(w: u64, b: u64)
    requires b < 64,
    ensures ((w | (1u64 << b)) & (1u64 << b)) != 0u64,
{
    assert(((w | (1u64 << b)) & (1u64 << b)) != 0u64) by (bit_vector)
        requires b < 64;
}

proof fn lemma_or_preserves_other_bits(w: u64, b: u64, other: u64)
    requires
        b < 64,
        other < 64,
        b != other,
    ensures
        (((w | (1u64 << b)) & (1u64 << other)) != 0u64)
            == ((w & (1u64 << other)) != 0u64),
{
    assert((((w | (1u64 << b)) & (1u64 << other)) != 0u64)
        == ((w & (1u64 << other)) != 0u64)) by (bit_vector)
        requires b < 64, other < 64, b != other;
}

pub open spec fn low_mask(k: u64) -> u64 {
    if k >= 64 { u64::MAX } else { sub(1u64 << k, 1u64) }
}

proof fn lemma_u64_ext_low(x: u64, y: u64, k: u64)
    requires
        k <= 64,
        forall |b: u64| b < k ==> (((x & (1u64 << b)) != 0u64) == ((y & (1u64 << b)) != 0u64)),
    ensures
        (x & low_mask(k)) == (y & low_mask(k)),
    decreases k,
{
    if k == 0 {
        assert(low_mask(0) == 0u64) by (bit_vector)
            requires low_mask(0) == sub(1u64 << 0u64, 1u64);
        assert((x & low_mask(0)) == (y & low_mask(0))) by (bit_vector)
            requires low_mask(0) == 0u64;
    } else {
        let prev = sub(k, 1u64);
        lemma_u64_ext_low(x, y, prev);
        let bit = 1u64 << prev;
        assert(((x & bit) != 0u64) == ((y & bit) != 0u64));
        let m_prev = low_mask(prev);
        let m_curr = low_mask(k);
        assert(m_curr == (m_prev | bit)) by (bit_vector)
            requires
                prev < 64,
                k == add(prev, 1u64),
                bit == (1u64 << prev),
                m_prev == sub(1u64 << prev, 1u64),
                m_curr == if k >= 64 { u64::MAX } else { sub(1u64 << k, 1u64) };
        assert((x & m_curr) == (y & m_curr)) by (bit_vector)
            requires
                prev < 64,
                bit == (1u64 << prev),
                m_curr == (m_prev | bit),
                (x & m_prev) == (y & m_prev),
                ((x & bit) != 0u64) == ((y & bit) != 0u64);
    }
}

proof fn lemma_u64_ext_from_bits(x: u64, y: u64)
    requires
        forall |b: u64| b < 64 ==> (((x & (1u64 << b)) != 0u64) == ((y & (1u64 << b)) != 0u64)),
    ensures
        x == y,
{
    lemma_u64_ext_low(x, y, 64);
    assert(low_mask(64) == u64::MAX);
    assert(x == y) by (bit_vector)
        requires (x & u64::MAX) == (y & u64::MAX);
}

/// Bit-level extensionality: two well-formed `MonitorBits` of the same `bit_count`
/// that agree on all bits `0..bit_count` have identical `Vec<u64>` backing words.
pub proof fn lemma_monitor_bits_ext(a: &MonitorBits, b: &MonitorBits, bit_count: int)
    requires
        a.wf(bit_count),
        b.wf(bit_count),
        forall |i: int| 0 <= i < bit_count ==> a.bit_at(i) == b.bit_at(i),
    ensures
        a.words@ =~= b.words@,
{
    assert(a.words@.len() == b.words@.len());
    assert forall |w: int| 0 <= w < a.words@.len() implies a.words@[w] == b.words@[w] by {
        assert forall |bit: u64| bit < 64 implies
            (((a.words@[w] & (1u64 << bit)) != 0u64) == ((b.words@[w] & (1u64 << bit)) != 0u64))
        by {
            let idx = w * 64 + bit as int;
            assert(idx / 64 == w);
            assert(idx % 64 == bit as int);
            if idx < bit_count {
                assert(a.bit_at(idx) == b.bit_at(idx));
            } else {
                assert(!a.bit_at(idx));
                assert(!b.bit_at(idx));
            }
        }
        lemma_u64_ext_from_bits(a.words@[w], b.words@[w]);
    }
}

// ---------------------------------------------------------------------------
// Textbook trace semantics (mirroring formal/TypedTLA/TypedTLA/Past.lean)
// ---------------------------------------------------------------------------

pub open spec fn node_operands_valid<A>(nodes: Seq<Node<A>>, index: int) -> bool {
    0 <= index < nodes.len() && match nodes[index] {
        Node::Atom(_) => true,
        Node::Not(a)
        | Node::Once(a)
        | Node::Historically(a)
        | Node::Previously(a)
        | Node::WeakPreviously(a)
        | Node::PrevDistinct(a) => (a.0 as int) < index,
        Node::And(a, b)
        | Node::Or(a, b)
        | Node::Implies(a, b)
        | Node::Since(a, b) => (a.0 as int) < index && (b.0 as int) < index,
    }
}

pub open spec fn dag_valid<A>(nodes: Seq<Node<A>>) -> bool {
    forall |i: int| 0 <= i < nodes.len() ==> node_operands_valid(nodes, i)
}

/// Valid trace-index predicate used as a fuel-independent trigger in temporal quantifiers.
pub open spec fn at_trace_index<S>(trace: Seq<S>, j: int) -> bool {
    0 <= j < trace.len()
}

/// Direct bounded-quantifier satisfaction `trace, i |= nodes[n]` from `TypedTLA/Past.lean`.
pub open spec fn satisfies_at<A, S>(
    nodes: Seq<Node<A>>,
    n: int,
    trace: Seq<S>,
    eval_atom: spec_fn(A, S) -> bool,
    i: int,
) -> bool
    decreases n,
{
    if !(0 <= n < nodes.len()
        && 0 <= i < trace.len()
        && dag_valid(nodes)
        && node_operands_valid(nodes, n))
    {
        false
    } else {
        match nodes[n] {
            Node::Atom(a) => eval_atom(a, trace[i]),
            Node::Not(a) => !satisfies_at(nodes, a.0 as int, trace, eval_atom, i),
            Node::And(a, b) =>
                satisfies_at(nodes, a.0 as int, trace, eval_atom, i)
                    && satisfies_at(nodes, b.0 as int, trace, eval_atom, i),
            Node::Or(a, b) =>
                satisfies_at(nodes, a.0 as int, trace, eval_atom, i)
                    || satisfies_at(nodes, b.0 as int, trace, eval_atom, i),
            Node::Implies(a, b) =>
                !satisfies_at(nodes, a.0 as int, trace, eval_atom, i)
                    || satisfies_at(nodes, b.0 as int, trace, eval_atom, i),
            Node::Once(a) =>
                exists |j: int|
                    #[trigger] at_trace_index(trace, j)
                        && j <= i
                        && satisfies_at(nodes, a.0 as int, trace, eval_atom, j),
            Node::Historically(a) =>
                forall |j: int|
                    #[trigger] at_trace_index(trace, j) && j <= i
                        ==> satisfies_at(nodes, a.0 as int, trace, eval_atom, j),
            Node::Since(a, b) =>
                exists |j: int|
                    #[trigger] at_trace_index(trace, j)
                        && j <= i
                        && satisfies_at(nodes, b.0 as int, trace, eval_atom, j)
                        && (forall |m: int|
                            #[trigger] at_trace_index(trace, m) && j < m <= i
                                ==> satisfies_at(nodes, a.0 as int, trace, eval_atom, m)),
            Node::Previously(a) =>
                i > 0 && satisfies_at(nodes, a.0 as int, trace, eval_atom, i - 1),
            Node::WeakPreviously(a) =>
                i == 0 || satisfies_at(nodes, a.0 as int, trace, eval_atom, i - 1),
            Node::PrevDistinct(a) =>
                exists |j: int|
                    0 <= j < i
                        && trace[j] != trace[i]
                        && (forall |m: int| j < m <= i ==> #[trigger] trace[m] == trace[i])
                        && satisfies_at(nodes, a.0 as int, trace, eval_atom, j),
        }
    }
}

/// The stutter-invariant fragment excludes raw `Previously` and `WeakPreviously`.
pub open spec fn is_stutter_invariant_dag<A>(nodes: Seq<Node<A>>) -> bool {
    forall |i: int| 0 <= i < nodes.len() ==> !(
        nodes[i] is Previously || nodes[i] is WeakPreviously
    )
}

// ---------------------------------------------------------------------------
// One-step recurrence lemmas (bridging trace quantifiers to online latches)
// ---------------------------------------------------------------------------

pub proof fn lemma_once_recurrence<A, S>(
    nodes: Seq<Node<A>>,
    n: int,
    a: NodeId,
    trace: Seq<S>,
    eval_atom: spec_fn(A, S) -> bool,
    i: int,
)
    requires
        dag_valid(nodes),
        0 <= n < nodes.len(),
        nodes[n] == Node::Once(a),
        0 <= i < trace.len(),
    ensures
        satisfies_at(nodes, n, trace, eval_atom, i)
            == (satisfies_at(nodes, a.0 as int, trace, eval_atom, i)
                || (i > 0 && satisfies_at(nodes, n, trace, eval_atom, i - 1))),
{
    assert(node_operands_valid(nodes, n));
    if satisfies_at(nodes, n, trace, eval_atom, i) {
        let j = choose |j: int|
            #[trigger] at_trace_index(trace, j)
                && j <= i
                && satisfies_at(nodes, a.0 as int, trace, eval_atom, j);
        if j == i {
            assert(satisfies_at(nodes, a.0 as int, trace, eval_atom, i));
        } else {
            assert(at_trace_index(trace, j) && j <= i - 1);
            assert(satisfies_at(nodes, n, trace, eval_atom, i - 1));
        }
    }
    if satisfies_at(nodes, a.0 as int, trace, eval_atom, i) {
        assert(at_trace_index(trace, i) && i <= i);
    } else if i > 0 && satisfies_at(nodes, n, trace, eval_atom, i - 1) {
        let j = choose |j: int|
            #[trigger] at_trace_index(trace, j)
                && j <= i - 1
                && satisfies_at(nodes, a.0 as int, trace, eval_atom, j);
        assert(at_trace_index(trace, j) && j <= i);
    }
}

pub proof fn lemma_historically_recurrence<A, S>(
    nodes: Seq<Node<A>>,
    n: int,
    a: NodeId,
    trace: Seq<S>,
    eval_atom: spec_fn(A, S) -> bool,
    i: int,
)
    requires
        dag_valid(nodes),
        0 <= n < nodes.len(),
        nodes[n] == Node::Historically(a),
        0 <= i < trace.len(),
    ensures
        satisfies_at(nodes, n, trace, eval_atom, i)
            == (satisfies_at(nodes, a.0 as int, trace, eval_atom, i)
                && (i == 0 || satisfies_at(nodes, n, trace, eval_atom, i - 1))),
{
    assert(node_operands_valid(nodes, n));
    if satisfies_at(nodes, n, trace, eval_atom, i) {
        assert(at_trace_index(trace, i));
        assert(satisfies_at(nodes, a.0 as int, trace, eval_atom, i));
        if i > 0 {
            assert forall |j: int| #[trigger] at_trace_index(trace, j) && j <= i - 1
                implies satisfies_at(nodes, a.0 as int, trace, eval_atom, j)
            by {
                assert(j <= i);
            }
            assert(satisfies_at(nodes, n, trace, eval_atom, i - 1));
        }
    }
    if satisfies_at(nodes, a.0 as int, trace, eval_atom, i)
        && (i == 0 || satisfies_at(nodes, n, trace, eval_atom, i - 1))
    {
        assert forall |j: int| #[trigger] at_trace_index(trace, j) && j <= i
            implies satisfies_at(nodes, a.0 as int, trace, eval_atom, j)
        by {
            if j < i {
                assert(j <= i - 1);
            }
        }
    }
}

pub proof fn lemma_since_recurrence<A, S>(
    nodes: Seq<Node<A>>,
    n: int,
    a: NodeId,
    b: NodeId,
    trace: Seq<S>,
    eval_atom: spec_fn(A, S) -> bool,
    i: int,
)
    requires
        dag_valid(nodes),
        0 <= n < nodes.len(),
        nodes[n] == Node::Since(a, b),
        0 <= i < trace.len(),
    ensures
        satisfies_at(nodes, n, trace, eval_atom, i)
            == (satisfies_at(nodes, b.0 as int, trace, eval_atom, i)
                || (satisfies_at(nodes, a.0 as int, trace, eval_atom, i)
                    && i > 0
                    && satisfies_at(nodes, n, trace, eval_atom, i - 1))),
{
    assert(node_operands_valid(nodes, n));
    if satisfies_at(nodes, n, trace, eval_atom, i) {
        let j = choose |j: int|
            #[trigger] at_trace_index(trace, j)
                && j <= i
                && satisfies_at(nodes, b.0 as int, trace, eval_atom, j)
                && (forall |m: int|
                    #[trigger] at_trace_index(trace, m) && j < m <= i
                        ==> satisfies_at(nodes, a.0 as int, trace, eval_atom, m));
        if j == i {
            assert(satisfies_at(nodes, b.0 as int, trace, eval_atom, i));
        } else {
            assert(j < i);
            assert(at_trace_index(trace, i));
            assert(satisfies_at(nodes, a.0 as int, trace, eval_atom, i));
            assert forall |m: int| #[trigger] at_trace_index(trace, m) && j < m <= i - 1
                implies satisfies_at(nodes, a.0 as int, trace, eval_atom, m)
            by {
                assert(j < m <= i);
            }
            assert(satisfies_at(nodes, n, trace, eval_atom, i - 1));
        }
    }
    if satisfies_at(nodes, b.0 as int, trace, eval_atom, i) {
        assert(at_trace_index(trace, i) && i <= i);
        assert forall |m: int| #[trigger] at_trace_index(trace, m) && i < m <= i
            implies satisfies_at(nodes, a.0 as int, trace, eval_atom, m)
        by {}
    } else if satisfies_at(nodes, a.0 as int, trace, eval_atom, i)
        && i > 0
        && satisfies_at(nodes, n, trace, eval_atom, i - 1)
    {
        let j = choose |j: int|
            #[trigger] at_trace_index(trace, j)
                && j <= i - 1
                && satisfies_at(nodes, b.0 as int, trace, eval_atom, j)
                && (forall |m: int|
                    #[trigger] at_trace_index(trace, m) && j < m <= i - 1
                        ==> satisfies_at(nodes, a.0 as int, trace, eval_atom, m));
        assert forall |m: int| #[trigger] at_trace_index(trace, m) && j < m <= i
            implies satisfies_at(nodes, a.0 as int, trace, eval_atom, m)
        by {
            if m < i {
                assert(j < m <= i - 1);
            }
        }
        assert(at_trace_index(trace, j) && j <= i);
    }
}

pub proof fn lemma_prev_distinct_recurrence<A, S>(
    nodes: Seq<Node<A>>,
    n: int,
    a: NodeId,
    trace: Seq<S>,
    eval_atom: spec_fn(A, S) -> bool,
    i: int,
)
    requires
        dag_valid(nodes),
        0 <= n < nodes.len(),
        nodes[n] == Node::PrevDistinct(a),
        0 <= i < trace.len(),
    ensures
        satisfies_at(nodes, n, trace, eval_atom, i) == (
            if i == 0 {
                false
            } else if trace[i - 1] != trace[i] {
                satisfies_at(nodes, a.0 as int, trace, eval_atom, i - 1)
            } else {
                satisfies_at(nodes, n, trace, eval_atom, i - 1)
            }
        ),
{
    if i == 0 {
        // No `j` satisfies `0 <= j < 0`.
    } else if trace[i - 1] != trace[i] {
        if satisfies_at(nodes, n, trace, eval_atom, i) {
            let j = choose |j: int|
                0 <= j < i
                    && trace[j] != trace[i]
                    && (forall |m: int| j < m <= i ==> #[trigger] trace[m] == trace[i])
                    && satisfies_at(nodes, a.0 as int, trace, eval_atom, j);
            if j < i - 1 {
                assert(trace[i - 1] == trace[i]);
                assert(false);
            }
            assert(j == i - 1);
        }
        if satisfies_at(nodes, a.0 as int, trace, eval_atom, i - 1) {
            let j = i - 1;
            assert(0 <= j < i);
            assert(trace[j] != trace[i]);
            assert(forall |m: int| j < m <= i ==> #[trigger] trace[m] == trace[i]);
            assert(satisfies_at(nodes, a.0 as int, trace, eval_atom, j));
        }
    } else {
        assert(trace[i - 1] == trace[i]);
        if satisfies_at(nodes, n, trace, eval_atom, i) {
            let j = choose |j: int|
                0 <= j < i
                    && trace[j] != trace[i]
                    && (forall |m: int| j < m <= i ==> #[trigger] trace[m] == trace[i])
                    && satisfies_at(nodes, a.0 as int, trace, eval_atom, j);
            assert(j != i - 1);
            assert(0 <= j < i - 1);
            assert(trace[j] != trace[i - 1]);
            assert(forall |m: int| j < m <= i - 1 ==> #[trigger] trace[m] == trace[i - 1]);
            assert(satisfies_at(nodes, n, trace, eval_atom, i - 1));
        }
        if satisfies_at(nodes, n, trace, eval_atom, i - 1) {
            let j = choose |j: int|
                0 <= j < i - 1
                    && trace[j] != trace[i - 1]
                    && (forall |m: int| j < m <= i - 1 ==> #[trigger] trace[m] == trace[i - 1])
                    && satisfies_at(nodes, a.0 as int, trace, eval_atom, j);
            assert(0 <= j < i);
            assert(trace[j] != trace[i]);
            assert forall |m: int| j < m <= i implies #[trigger] trace[m] == trace[i] by {
                if m < i {
                    assert(j < m <= i - 1);
                    assert(trace[m] == trace[i - 1]);
                }
            }
            assert(satisfies_at(nodes, n, trace, eval_atom, i));
        }
    }
}

// ---------------------------------------------------------------------------
// Compiled monitor plan (MonitorPlan)
// ---------------------------------------------------------------------------

pub struct MonitorPlan<A> {
    pub nodes: Vec<Node<A>>,
    pub slots: Vec<Option<usize>>,
    pub roots: Vec<usize>,
    pub bit_count: usize,
    /// Ghost record of the root `NodeId`s passed to `new`, for root-label specs.
    pub root_nodes: Ghost<Seq<NodeId>>,
}

pub open spec fn slot_assigned_in(slots: Seq<Option<usize>>, slot: int) -> bool {
    exists |k: int| 0 <= k < slots.len() && #[trigger] slots[k] == Some(slot as usize)
}

impl<A> MonitorPlan<A> {
    pub open spec fn wf(&self) -> bool {
        &&& dag_valid(self.nodes@)
        &&& self.slots@.len() == self.nodes@.len()
        &&& self.bit_count as int <= self.nodes@.len()
        // Every assigned slot is in bounds `0..bit_count`
        &&& forall |i: int| 0 <= i < self.slots@.len() ==> match #[trigger] self.slots@[i] {
            Some(slot) => (slot as int) < self.bit_count as int,
            None => true,
        }
        // Slot injectivity: distinct retained nodes get distinct bit positions
        &&& forall |i: int, j: int|
            0 <= i < self.slots@.len() && 0 <= j < self.slots@.len() && i != j
            ==> match (#[trigger] self.slots@[i], #[trigger] self.slots@[j]) {
                (Some(si), Some(sj)) => si != sj,
                _ => true,
            }
        // Slot surjectivity: every bit index `0..bit_count` belongs to some node
        &&& forall |slot: int| 0 <= slot < self.bit_count as int ==>
            #[trigger] slot_assigned_in(self.slots@, slot)
        // Every node read from `previous` by any past operator has a retained slot
        &&& forall |i: int| 0 <= i < self.nodes@.len() ==> match #[trigger] self.nodes@[i] {
            Node::Once(_) | Node::Historically(_) | Node::Since(_, _) =>
                self.slots@[i].is_some(),
            Node::Previously(a) | Node::WeakPreviously(a) =>
                self.slots@[a.0 as int].is_some(),
            Node::PrevDistinct(a) =>
                self.slots@[a.0 as int].is_some() && self.slots@[i].is_some(),
            _ => true,
        }
        // Every root refers to a valid node whose assigned slot is stored in `self.roots`
        &&& self.roots@.len() == self.root_nodes@.len()
        &&& forall |r: int| 0 <= r < self.roots@.len() ==> (
            (self.root_nodes@[r].0 as int) < self.nodes@.len()
                && self.slots@[self.root_nodes@[r].0 as int] == Some(#[trigger] self.roots@[r])
                && (self.roots@[r] as int) < self.bit_count as int
        )
    }

    /// Representation invariant: `bits` stores the exact `satisfies_at` truth value
    /// for every retained node at trace index `i`.
    pub open spec fn bits_match_trace<S>(
        &self,
        bits: &MonitorBits,
        trace: Seq<S>,
        eval_atom: spec_fn(A, S) -> bool,
        i: int,
    ) -> bool {
        &&& bits.wf(self.bit_count as int)
        &&& 0 <= i < trace.len()
        &&& forall |k: int| 0 <= k < self.nodes@.len() ==> match #[trigger] self.slots@[k] {
            Some(slot) =>
                bits.bit_at(slot as int) == satisfies_at(self.nodes@, k, trace, eval_atom, i),
            None => true,
        }
    }

    /// Construct and validate a monitor plan (mirrors `MonitorPlan::new` in `past.rs`).
    pub fn new(nodes: Vec<Node<A>>, roots: &[NodeId]) -> (res: Result<Self, PlanError>)
        ensures
            res is Ok <==> (
                dag_valid(nodes@)
                    && forall |k: int| 0 <= k < roots@.len() ==> (roots@[k].0 as int) < nodes@.len()
            ),
            match res {
                Ok(plan) => {
                    &&& plan.wf()
                    &&& plan.nodes@ == nodes@
                    &&& plan.root_nodes@ == roots@
                }
                Err(PlanError::InvalidRoot(root)) => {
                    &&& (root.0 as int) >= nodes@.len()
                    &&& exists |k: int| 0 <= k < roots@.len() && roots@[k] == root
                }
                Err(PlanError::InvalidOperand { node, operand }) => {
                    &&& (node.0 as int) < nodes@.len()
                    &&& operand.0 >= node.0
                    &&& !node_operands_valid(nodes@, node.0 as int)
                }
            }
    {
        let n = nodes.len();
        let mut retained: Vec<bool> = Vec::with_capacity(n);
        let mut idx: usize = 0;
        while idx < n
            invariant
                idx <= n,
                n == nodes@.len(),
                retained@.len() == idx,
            decreases n - idx,
        {
            retained.push(false);
            idx = idx + 1;
        }

        let mut r: usize = 0;
        while r < roots.len()
            invariant
                r <= roots@.len(),
                retained@.len() == n,
                n == nodes@.len(),
                forall |k: int| 0 <= k < r ==> (
                    (roots@[k].0 as int) < n && retained@[roots@[k].0 as int]
                ),
            decreases roots@.len() - r,
        {
            let root = roots[r];
            if root.0 >= n {
                assert(roots@[r as int] == root);
                return Err(PlanError::InvalidRoot(root));
            }
            retained.set(root.0, true);
            r = r + 1;
        }

        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                n == nodes@.len(),
                retained@.len() == n,
                forall |k: int| 0 <= k < roots@.len() ==> (
                    (roots@[k].0 as int) < n && retained@[roots@[k].0 as int]
                ),
                forall |k: int| 0 <= k < i ==> node_operands_valid(nodes@, k),
                forall |k: int| 0 <= k < i ==> match #[trigger] nodes@[k] {
                    Node::Once(_) | Node::Historically(_) | Node::Since(_, _) => retained@[k],
                    Node::Previously(a) | Node::WeakPreviously(a) => retained@[a.0 as int],
                    Node::PrevDistinct(a) => retained@[a.0 as int] && retained@[k],
                    _ => true,
                },
            decreases n - i,
        {
            match &nodes[i] {
                Node::Atom(_) => {}
                Node::Not(a) => {
                    if a.0 >= i {
                        assert(!node_operands_valid(nodes@, i as int));
                        return Err(PlanError::InvalidOperand { node: NodeId(i), operand: *a });
                    }
                }
                Node::And(a, b) | Node::Or(a, b) | Node::Implies(a, b) => {
                    if a.0 >= i {
                        assert(!node_operands_valid(nodes@, i as int));
                        return Err(PlanError::InvalidOperand { node: NodeId(i), operand: *a });
                    }
                    if b.0 >= i {
                        assert(!node_operands_valid(nodes@, i as int));
                        return Err(PlanError::InvalidOperand { node: NodeId(i), operand: *b });
                    }
                }
                Node::Once(a) | Node::Historically(a) => {
                    if a.0 >= i {
                        assert(!node_operands_valid(nodes@, i as int));
                        return Err(PlanError::InvalidOperand { node: NodeId(i), operand: *a });
                    }
                    retained.set(i, true);
                }
                Node::Since(a, b) => {
                    if a.0 >= i {
                        assert(!node_operands_valid(nodes@, i as int));
                        return Err(PlanError::InvalidOperand { node: NodeId(i), operand: *a });
                    }
                    if b.0 >= i {
                        assert(!node_operands_valid(nodes@, i as int));
                        return Err(PlanError::InvalidOperand { node: NodeId(i), operand: *b });
                    }
                    retained.set(i, true);
                }
                Node::Previously(a) | Node::WeakPreviously(a) => {
                    if a.0 >= i {
                        assert(!node_operands_valid(nodes@, i as int));
                        return Err(PlanError::InvalidOperand { node: NodeId(i), operand: *a });
                    }
                    retained.set(a.0, true);
                }
                Node::PrevDistinct(a) => {
                    if a.0 >= i {
                        assert(!node_operands_valid(nodes@, i as int));
                        return Err(PlanError::InvalidOperand { node: NodeId(i), operand: *a });
                    }
                    retained.set(a.0, true);
                    retained.set(i, true);
                }
            }
            i = i + 1;
        }

        let mut bit_count: usize = 0;
        let mut slots: Vec<Option<usize>> = Vec::with_capacity(n);
        let mut s: usize = 0;
        while s < n
            invariant
                s <= n,
                n == nodes@.len(),
                retained@.len() == n,
                slots@.len() == s,
                bit_count <= s,
                forall |k: int| 0 <= k < s ==> (slots@[k].is_some() == retained@[k]),
                forall |k: int| 0 <= k < s ==> match #[trigger] slots@[k] {
                    Some(slot) => (slot as int) < bit_count as int,
                    None => true,
                },
                forall |k1: int, k2: int|
                    0 <= k1 < s && 0 <= k2 < s && k1 != k2
                    ==> match (#[trigger] slots@[k1], #[trigger] slots@[k2]) {
                        (Some(s1), Some(s2)) => s1 != s2,
                        _ => true,
                    },
                forall |slot: int| 0 <= slot < bit_count as int ==>
                    #[trigger] slot_assigned_in(slots@, slot),
            decreases n - s,
        {
            let ghost prev_slots = slots@;
            if retained[s] {
                let slot = bit_count;
                bit_count = bit_count + 1;
                slots.push(Some(slot));
                proof {
                    assert forall |sl: int| 0 <= sl < bit_count as int
                        implies #[trigger] slot_assigned_in(slots@, sl)
                    by {
                        if sl == slot as int {
                            assert(slots@[s as int] == Some(sl as usize));
                        } else {
                            assert(slot_assigned_in(prev_slots, sl));
                            let k = choose |k: int|
                                0 <= k < s && prev_slots[k] == Some(sl as usize);
                            assert(0 <= k < s + 1 && slots@[k] == Some(sl as usize));
                        }
                    }
                }
            } else {
                slots.push(None);
                proof {
                    assert forall |sl: int| 0 <= sl < bit_count as int
                        implies #[trigger] slot_assigned_in(slots@, sl)
                    by {
                        assert(slot_assigned_in(prev_slots, sl));
                        let k = choose |k: int|
                            0 <= k < s && prev_slots[k] == Some(sl as usize);
                        assert(0 <= k < s + 1 && slots@[k] == Some(sl as usize));
                    }
                }
            }
            s = s + 1;
        }

        let mut root_slots: Vec<usize> = Vec::with_capacity(roots.len());
        let mut j: usize = 0;
        while j < roots.len()
            invariant
                j <= roots@.len(),
                root_slots@.len() == j,
                slots@.len() == n,
                retained@.len() == n,
                forall |k: int| 0 <= k < n ==> (slots@[k].is_some() == retained@[k]),
                forall |k: int| 0 <= k < n ==> match #[trigger] slots@[k] {
                    Some(slot) => (slot as int) < bit_count as int,
                    None => true,
                },
                forall |k: int| 0 <= k < roots@.len() ==> (
                    (roots@[k].0 as int) < n && retained@[roots@[k].0 as int]
                ),
                forall |k: int| 0 <= k < j ==> (
                    slots@[roots@[k].0 as int] == Some(#[trigger] root_slots@[k])
                        && (root_slots@[k] as int) < bit_count as int
                ),
            decreases roots@.len() - j,
        {
            let root = roots[j];
            match slots[root.0] {
                Some(slot) => {
                    assert(slots@[root.0 as int] == Some(slot));
                    assert((slot as int) < bit_count as int);
                    root_slots.push(slot);
                }
                None => {
                    // Unreachable because `retained[root.0]` is true.
                    assert(false);
                    return Err(PlanError::InvalidRoot(root));
                }
            }
            j = j + 1;
        }

        proof {
            assert forall |k: int| 0 <= k < n implies match #[trigger] nodes@[k] {
                Node::Once(_) | Node::Historically(_) | Node::Since(_, _) =>
                    slots@[k].is_some(),
                Node::Previously(a) | Node::WeakPreviously(a) =>
                    slots@[a.0 as int].is_some(),
                Node::PrevDistinct(a) =>
                    slots@[a.0 as int].is_some() && slots@[k].is_some(),
                _ => true,
            } by {
                assert(node_operands_valid(nodes@, k));
            }
        }

        Ok(MonitorPlan {
            nodes,
            slots,
            roots: root_slots,
            bit_count,
            root_nodes: Ghost(roots@),
        })
    }

    /// Observe index zero of `trace`.
    pub fn initialize<S, E, F: Fn(&A) -> Result<bool, E>>(
        &self,
        atom: &F,
        Ghost(trace): Ghost<Seq<S>>,
        Ghost(eval_atom): Ghost<spec_fn(A, S) -> bool>,
    ) -> (res: Result<MonitorBits, E>)
        requires
            self.wf(),
            trace.len() > 0,
            forall |a: &A| atom.requires((a,)),
            forall |a: &A, r: Result<bool, E>|
                atom.ensures((a,), r) ==> (r is Ok ==> r->Ok_0 == eval_atom(*a, trace[0])),
        ensures
            match res {
                Ok(bits) => self.bits_match_trace(&bits, trace, eval_atom, 0),
                Err(e) => exists |k: int|
                    0 <= k < self.nodes@.len()
                        && match #[trigger] self.nodes@[k] {
                            Node::Atom(a) => atom.ensures((&a,), Err(e)),
                            _ => false,
                        },
            }
    {
        self.observe::<S, E, F>(None, atom, Ghost(trace), Ghost(eval_atom), Ghost(0))
    }

    /// Advance from trace index `i` to `i + 1`.
    pub fn advance<S, E, F: Fn(&A) -> Result<bool, E>>(
        &self,
        previous: &MonitorBits,
        step: UserStep,
        atom: &F,
        Ghost(trace): Ghost<Seq<S>>,
        Ghost(eval_atom): Ghost<spec_fn(A, S) -> bool>,
        Ghost(prev_i): Ghost<int>,
    ) -> (res: Result<MonitorBits, E>)
        requires
            self.wf(),
            0 <= prev_i,
            prev_i + 1 < trace.len(),
            self.bits_match_trace(previous, trace, eval_atom, prev_i),
            step.matches_states(trace[prev_i], trace[prev_i + 1]),
            forall |a: &A| atom.requires((a,)),
            forall |a: &A, r: Result<bool, E>|
                atom.ensures((a,), r)
                    ==> (r is Ok ==> r->Ok_0 == eval_atom(*a, trace[prev_i + 1])),
        ensures
            match res {
                Ok(bits) => self.bits_match_trace(&bits, trace, eval_atom, prev_i + 1),
                Err(e) => exists |k: int|
                    0 <= k < self.nodes@.len()
                        && match #[trigger] self.nodes@[k] {
                            Node::Atom(a) => atom.ensures((&a,), Err(e)),
                            _ => false,
                        },
            }
    {
        self.observe::<S, E, F>(
            Some((previous, step)),
            atom,
            Ghost(trace),
            Ghost(eval_atom),
            Ghost(prev_i + 1),
        )
    }

    /// Read a designated root by its position in the plan's `roots` list.
    pub fn label<S>(
        &self,
        bits: &MonitorBits,
        root: usize,
        Ghost(trace): Ghost<Seq<S>>,
        Ghost(eval_atom): Ghost<spec_fn(A, S) -> bool>,
        Ghost(i): Ghost<int>,
    ) -> (res: Option<bool>)
        requires
            self.wf(),
            self.bits_match_trace(bits, trace, eval_atom, i),
        ensures
            if (root as int) < self.roots@.len() {
                res == Some(satisfies_at(
                    self.nodes@,
                    self.root_nodes@[root as int].0 as int,
                    trace,
                    eval_atom,
                    i,
                ))
            } else {
                res is None
            }
    {
        if root < self.roots.len() {
            let slot = self.roots[root];
            Some(bits.get(slot, Ghost(self.bit_count as int)))
        } else {
            None
        }
    }

    /// Read a retained node's bit from `previous` with zero panic / `.expect(...)`.
    fn prior_bit(&self, previous: &MonitorBits, node: NodeId) -> (res: bool)
        requires
            self.wf(),
            previous.wf(self.bit_count as int),
            (node.0 as int) < self.nodes@.len(),
            self.slots@[node.0 as int].is_some(),
        ensures
            res == previous.bit_at(self.slots@[node.0 as int].unwrap() as int),
    {
        match self.slots[node.0] {
            Some(slot) => previous.get(slot, Ghost(self.bit_count as int)),
            None => {
                // Proven unreachable by `self.slots@[node.0].is_some()`.
                assert(false);
                false
            }
        }
    }

    fn observe<S, E, F: Fn(&A) -> Result<bool, E>>(
        &self,
        previous: Option<(&MonitorBits, UserStep)>,
        atom: &F,
        Ghost(trace): Ghost<Seq<S>>,
        Ghost(eval_atom): Ghost<spec_fn(A, S) -> bool>,
        Ghost(i): Ghost<int>,
    ) -> (res: Result<MonitorBits, E>)
        requires
            self.wf(),
            0 <= i < trace.len(),
            match previous {
                None => i == 0,
                Some((prev_bits, step)) => {
                    &&& i > 0
                    &&& self.bits_match_trace(prev_bits, trace, eval_atom, i - 1)
                    &&& step.matches_states(trace[i - 1], trace[i])
                }
            },
            forall |a: &A| atom.requires((a,)),
            forall |a: &A, r: Result<bool, E>|
                atom.ensures((a,), r) ==> (r is Ok ==> r->Ok_0 == eval_atom(*a, trace[i])),
        ensures
            match res {
                Ok(bits) => self.bits_match_trace(&bits, trace, eval_atom, i),
                Err(e) => exists |k: int|
                    0 <= k < self.nodes@.len()
                        && match #[trigger] self.nodes@[k] {
                            Node::Atom(a) => atom.ensures((&a,), Err(e)),
                            _ => false,
                        },
            }
    {
        let n = self.nodes.len();
        let mut now: Vec<bool> = Vec::with_capacity(n);
        let mut bits = MonitorBits::empty(self.bit_count);
        let mut index: usize = 0;

        while index < n
            invariant
                self.wf(),
                n == self.nodes@.len(),
                index <= n,
                now@.len() == index,
                0 <= i < trace.len(),
                bits.wf(self.bit_count as int),
                match previous {
                    None => i == 0,
                    Some((prev_bits, step)) => {
                        &&& i > 0
                        &&& self.bits_match_trace(prev_bits, trace, eval_atom, i - 1)
                        &&& step.matches_states(trace[i - 1], trace[i])
                    }
                },
                forall |a: &A| atom.requires((a,)),
                forall |a: &A, r: Result<bool, E>|
                    atom.ensures((a,), r) ==> (r is Ok ==> r->Ok_0 == eval_atom(*a, trace[i])),
                // Every evaluated node matches `satisfies_at(..., i)`
                forall |k: int| 0 <= k < index ==>
                    now@[k] == satisfies_at(self.nodes@, k, trace, eval_atom, i),
                // Every already-evaluated retained node's bit is set to its exact truth value
                forall |k: int| 0 <= k < index ==> match #[trigger] self.slots@[k] {
                    Some(slot) =>
                        bits.bit_at(slot as int)
                            == satisfies_at(self.nodes@, k, trace, eval_atom, i),
                    None => true,
                },
                // Every not-yet-evaluated retained node's bit is still false
                forall |k: int| index <= k < n ==> match #[trigger] self.slots@[k] {
                    Some(slot) => !bits.bit_at(slot as int),
                    None => true,
                },
            decreases n - index,
        {
            proof {
                assert(node_operands_valid(self.nodes@, index as int));
            }
            let me = NodeId(index);
            let value = match &self.nodes[index] {
                Node::Atom(atom_id) => match atom(atom_id) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                },
                Node::Not(a) => !now[a.0],
                Node::And(a, b) => now[a.0] && now[b.0],
                Node::Or(a, b) => now[a.0] || now[b.0],
                Node::Implies(a, b) => !now[a.0] || now[b.0],
                Node::Once(a) => {
                    let prev_val = match previous {
                        Some((p, _)) => self.prior_bit(p, me),
                        None => false,
                    };
                    proof {
                        lemma_once_recurrence(self.nodes@, index as int, *a, trace, eval_atom, i);
                    }
                    now[a.0] || prev_val
                }
                Node::Historically(a) => {
                    let prev_val = match previous {
                        Some((p, _)) => self.prior_bit(p, me),
                        None => true,
                    };
                    proof {
                        lemma_historically_recurrence(
                            self.nodes@,
                            index as int,
                            *a,
                            trace,
                            eval_atom,
                            i,
                        );
                    }
                    now[a.0] && prev_val
                }
                Node::Since(a, b) => {
                    let prev_val = match previous {
                        Some((p, _)) => self.prior_bit(p, me),
                        None => false,
                    };
                    proof {
                        lemma_since_recurrence(
                            self.nodes@,
                            index as int,
                            *a,
                            *b,
                            trace,
                            eval_atom,
                            i,
                        );
                    }
                    now[b.0] || (now[a.0] && prev_val)
                }
                Node::Previously(a) => match previous {
                    Some((p, _)) => self.prior_bit(p, *a),
                    None => false,
                },
                Node::WeakPreviously(a) => match previous {
                    Some((p, _)) => self.prior_bit(p, *a),
                    None => true,
                },
                Node::PrevDistinct(a) => {
                    proof {
                        lemma_prev_distinct_recurrence(
                            self.nodes@,
                            index as int,
                            *a,
                            trace,
                            eval_atom,
                            i,
                        );
                    }
                    match previous {
                        None => false,
                        Some((p, UserStep::Change)) => self.prior_bit(p, *a),
                        Some((p, UserStep::Stutter)) => self.prior_bit(p, me),
                    }
                }
            };

            assert(value == satisfies_at(self.nodes@, index as int, trace, eval_atom, i));
            now.push(value);
            if let Some(slot) = self.slots[index] {
                if value {
                    bits.set(slot, Ghost(self.bit_count as int));
                }
            }
            index = index + 1;
        }

        Ok(bits)
    }
}

// ---------------------------------------------------------------------------
// Stutter-invariance & bitwise stutter-idempotence theorem
// ---------------------------------------------------------------------------

/// On a stuttering transition `trace[i] == trace[i + 1]`, every node in the
/// stutter-invariant fragment (`Once`, `Historically`, `Since`, `PrevDistinct`,
/// and Boolean connectives) has the exact same truth value at `i + 1` as at `i`.
pub proof fn lemma_stutter_preserves_truth<A, S>(
    nodes: Seq<Node<A>>,
    n: int,
    trace: Seq<S>,
    eval_atom: spec_fn(A, S) -> bool,
    i: int,
)
    requires
        dag_valid(nodes),
        is_stutter_invariant_dag(nodes),
        0 <= n < nodes.len(),
        0 <= i,
        i + 1 < trace.len(),
        trace[i] == trace[i + 1],
    ensures
        satisfies_at(nodes, n, trace, eval_atom, i + 1)
            == satisfies_at(nodes, n, trace, eval_atom, i),
    decreases n,
{
    assert(node_operands_valid(nodes, n));
    match nodes[n] {
        Node::Atom(_) => {}
        Node::Not(a) => {
            lemma_stutter_preserves_truth(nodes, a.0 as int, trace, eval_atom, i);
        }
        Node::And(a, b) | Node::Or(a, b) | Node::Implies(a, b) => {
            lemma_stutter_preserves_truth(nodes, a.0 as int, trace, eval_atom, i);
            lemma_stutter_preserves_truth(nodes, b.0 as int, trace, eval_atom, i);
        }
        Node::Once(a) => {
            lemma_stutter_preserves_truth(nodes, a.0 as int, trace, eval_atom, i);
            lemma_once_recurrence(nodes, n, a, trace, eval_atom, i + 1);
            lemma_once_recurrence(nodes, n, a, trace, eval_atom, i);
        }
        Node::Historically(a) => {
            lemma_stutter_preserves_truth(nodes, a.0 as int, trace, eval_atom, i);
            lemma_historically_recurrence(nodes, n, a, trace, eval_atom, i + 1);
            lemma_historically_recurrence(nodes, n, a, trace, eval_atom, i);
        }
        Node::Since(a, b) => {
            lemma_stutter_preserves_truth(nodes, a.0 as int, trace, eval_atom, i);
            lemma_stutter_preserves_truth(nodes, b.0 as int, trace, eval_atom, i);
            lemma_since_recurrence(nodes, n, a, b, trace, eval_atom, i + 1);
            lemma_since_recurrence(nodes, n, a, b, trace, eval_atom, i);
        }
        Node::PrevDistinct(a) => {
            lemma_prev_distinct_recurrence(nodes, n, a, trace, eval_atom, i + 1);
        }
        Node::Previously(_) | Node::WeakPreviously(_) => {
            assert(false);
        }
    }
}

/// Bitwise stutter-idempotence of `MonitorPlan::advance`:
/// If `plan` contains no `Previously` or `WeakPreviously` nodes, advancing across a
/// stuttering step `trace[i] == trace[i + 1]` produces the exact same packed `Vec<u64>`
/// words as `previous`.
pub proof fn lemma_advance_stutter_idempotent<A, S>(
    plan: &MonitorPlan<A>,
    previous: &MonitorBits,
    next: &MonitorBits,
    trace: Seq<S>,
    eval_atom: spec_fn(A, S) -> bool,
    i: int,
)
    requires
        plan.wf(),
        is_stutter_invariant_dag(plan.nodes@),
        0 <= i,
        i + 1 < trace.len(),
        trace[i] == trace[i + 1],
        plan.bits_match_trace(previous, trace, eval_atom, i),
        plan.bits_match_trace(next, trace, eval_atom, i + 1),
    ensures
        next.words@ =~= previous.words@,
{
    // Note: every bit `slot < plan.bit_count` is assigned to some retained node `k`
    // ONLY if we also know slot surjectivity! Let's check: does `plan.wf()` need
    // surjectivity (`forall |slot| 0 <= slot < bit_count ==> exists |k| slots[k] == Some(slot)`)?
    // Yes — `MonitorPlan::new` assigns slots densely `0..bit_count`!
    assert forall |slot: int| 0 <= slot < plan.bit_count as int
        implies next.bit_at(slot) == previous.bit_at(slot)
    by {
        assert(slot_assigned_in(plan.slots@, slot));
        let k = choose |k: int| 0 <= k < plan.nodes@.len() && plan.slots@[k] == Some(slot as usize);
        lemma_stutter_preserves_truth(plan.nodes@, k, trace, eval_atom, i);
    }
    lemma_monitor_bits_ext(next, previous, plan.bit_count as int);
}

} // verus!

fn main() {}
