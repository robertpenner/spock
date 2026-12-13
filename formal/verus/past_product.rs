//! Verus verification of `spock_engine::past::product` (`always(pure_past)`).
//!
//! Mirrors `crates/spock_engine/src/past/product.rs` and builds directly on the
//! verified `MonitorPlan` and `MonitorBits` in `past_monitor.rs`.
//!
//! Proves (with 0 `assume` / 0 `admit` / 0 `external_body`):
//! 1. **Counterexample soundness**: whenever `check` returns
//!    `Ok(Some(Failure { root, states }))`, `states` is a valid finite execution
//!    prefix of `graph` starting in `initial` (allowing stutter self-loops) and
//!    `satisfies_at(plan.nodes@, plan.root_nodes@[root].0, states@, eval_atom, states@.len() - 1) == false`.
//! 2. **Safety completeness**: whenever `check` returns `Ok(None)`, for *every*
//!    valid finite execution prefix `trace` of `graph` starting in `initial`
//!    (of arbitrary length, with arbitrary stuttering) and *every* root `r`,
//!    `satisfies_at(plan.nodes@, plan.root_nodes@[r].0, trace, eval_atom, trace.len() - 1) == true`.
//! 3. **Parent-chain trace reconstruction**: `Product::trace` terminates (strictly
//!    decreasing parent index) and reconstructs the exact valid execution prefix.

#[path = "past_monitor.rs"]
pub mod past_monitor;

use vstd::prelude::*;
use past_monitor::{
    MonitorBits, MonitorPlan, Node, UserStep, lemma_monitor_bits_ext, satisfies_at,
};

verus! {

/// Finite user-state transition graph (mirrors `crate::live::Graph`).
///
/// Explicit self-edges may be omitted from `adj`; `is_edge` always admits
/// stuttering (`from == to`), matching `past/product.rs`.
pub struct Graph {
    pub num_states: usize,
    pub adj: Vec<Vec<u32>>,
}

impl Graph {
    pub open spec fn wf(&self) -> bool {
        &&& self.adj@.len() == self.num_states
        &&& forall |u: int, j: int|
            0 <= u < self.num_states && 0 <= j < self.adj@[u]@.len() ==>
                (#[trigger] self.adj@[u]@[j] as int) < self.num_states
    }

    /// Valid single-step transition in the user-state graph, including stuttering.
    pub open spec fn is_edge(&self, from: u32, to: u32) -> bool {
        &&& (from as int) < self.num_states
        &&& (to as int) < self.num_states
        &&& (from == to || self.adj@[from as int]@.contains(to))
    }
}

/// A valid finite execution prefix of `graph` starting from an initial state,
/// where every consecutive step is either a graph edge or a stutter self-loop.
pub open spec fn valid_prefix(graph: &Graph, initial: Seq<u32>, trace: Seq<u32>) -> bool {
    &&& trace.len() >= 1
    &&& initial.contains(trace[0])
    &&& (forall |i: int| 0 <= i < trace.len() ==> (trace[i] as int) < graph.num_states)
    &&& (forall |i: int| 0 <= i < trace.len() - 1 ==> graph.is_edge(#[trigger] trace[i], trace[i + 1]))
}

#[derive(PartialEq, Eq)]
pub struct Failure {
    /// The failing root's position in the monitor plan.
    pub root: usize,
    /// Finite prefix in base graph state numbers, with repeats for stutters.
    pub states: Vec<u32>,
}

pub enum ProductError<E> {
    InitialOutOfBounds(u32),
    ProductLimitExceeded(usize),
    AtomError(E),
}

/// Executable equality check on `MonitorBits` (matches `#[derive(PartialEq, Eq)]`).
fn bits_eq(a: &MonitorBits, b: &MonitorBits) -> (eq: bool)
    ensures
        eq == (a.words@ == b.words@),
{
    if a.words.len() != b.words.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.words.len()
        invariant
            i <= a.words@.len(),
            a.words@.len() == b.words@.len(),
            forall |k: int| 0 <= k < i ==> a.words@[k] == b.words@[k],
        decreases a.words@.len() - i,
    {
        if a.words[i] != b.words[i] {
            return false;
        }
        i = i + 1;
    }
    assert(a.words@ =~= b.words@);
    true
}

/// Clone a `MonitorBits` preserving its exact word array.
fn bits_clone(b: &MonitorBits) -> (out: MonitorBits)
    ensures
        out.words@ == b.words@,
{
    let mut words: Vec<u64> = Vec::with_capacity(b.words.len());
    let mut i: usize = 0;
    while i < b.words.len()
        invariant
            i <= b.words@.len(),
            words@.len() == i,
            forall |k: int| 0 <= k < i ==> words@[k] == b.words@[k],
        decreases b.words@.len() - i,
    {
        words.push(b.words[i]);
        i = i + 1;
    }
    assert(words@ =~= b.words@);
    MonitorBits { words }
}

/// Product automaton BFS state.
///
/// Every discovered product state `(state, bits)` is appended to `nodes` with
/// its parent index in `parents`. The FIFO queue of unexpanded states is the
/// slice `head..nodes.len()`.
struct Product<'a, A> {
    plan: &'a MonitorPlan<A>,
    limit: usize,
    nodes: Vec<(u32, MonitorBits)>,
    parents: Vec<Option<usize>>,
    /// Ghost witness trace for each discovered product state.
    witness_traces: Ghost<Seq<Seq<u32>>>,
}

impl<'a, A> Product<'a, A> {
    /// Whether `(state, words)` is already present in `self.nodes`.
    spec fn contains_state(&self, state: u32, words: Seq<u64>) -> bool {
        exists |k: int|
            0 <= k < self.nodes@.len()
                && (#[trigger] self.nodes@[k]).0 == state
                && self.nodes@[k].1.words@ == words
    }

    /// Structural and semantic invariant of the discovered product states.
    #[verifier::opaque]
    spec fn inv(
        &self,
        graph: &Graph,
        initial: Seq<u32>,
        eval_atom: spec_fn(A, u32) -> bool,
    ) -> bool {
        &&& self.plan.wf()
        &&& graph.wf()
        &&& self.nodes@.len() == self.parents@.len()
        &&& self.nodes@.len() == self.witness_traces@.len()
        &&& self.nodes@.len() <= self.limit
        &&& forall |i: int, j: int|
            0 <= i <= j < self.nodes@.len()
            ==> (#[trigger] self.witness_traces@[i]).len()
                <= (#[trigger] self.witness_traces@[j]).len()
        &&& forall |idx: int| 0 <= idx < self.nodes@.len() ==> {
            let (st, bits) = #[trigger] self.nodes@[idx];
            let tr = self.witness_traces@[idx];
            &&& (st as int) < graph.num_states
            &&& valid_prefix(graph, initial, tr)
            &&& tr[tr.len() - 1] == st
            &&& self.plan.bits_match_trace(&bits, tr, eval_atom, tr.len() - 1)
            // Every accepted product state satisfies every root at its last step
            &&& (forall |r: int| 0 <= r < self.plan.roots@.len() ==>
                bits.bit_at(self.plan.roots@[r] as int))
            // Parent chain matches `witness_traces` and is strictly acyclic
            &&& match self.parents@[idx] {
                None => tr.len() == 1 && initial.contains(st),
                Some(p) =>
                    (p as int) < idx
                        && tr == self.witness_traces@[p as int].push(st),
            }
        }
    }

    proof fn lemma_inv_meta(
        &self,
        graph: &Graph,
        initial: Seq<u32>,
        eval_atom: spec_fn(A, u32) -> bool,
    )
        requires
            self.inv(graph, initial, eval_atom),
        ensures
            self.plan.wf(),
            graph.wf(),
            self.nodes@.len() == self.parents@.len(),
            self.nodes@.len() == self.witness_traces@.len(),
            self.nodes@.len() <= self.limit,
    {
        reveal(Product::inv);
    }

    proof fn lemma_inv_node(
        &self,
        graph: &Graph,
        initial: Seq<u32>,
        eval_atom: spec_fn(A, u32) -> bool,
        idx: int,
    )
        requires
            self.inv(graph, initial, eval_atom),
            0 <= idx < self.nodes@.len(),
        ensures
            (self.nodes@[idx].0 as int) < graph.num_states,
            valid_prefix(graph, initial, self.witness_traces@[idx]),
            self.witness_traces@[idx][self.witness_traces@[idx].len() - 1] == self.nodes@[idx].0,
            self.plan.bits_match_trace(
                &self.nodes@[idx].1,
                self.witness_traces@[idx],
                eval_atom,
                self.witness_traces@[idx].len() - 1,
            ),
            forall |r: int| 0 <= r < self.plan.roots@.len() ==>
                self.nodes@[idx].1.bit_at(self.plan.roots@[r] as int),
            match self.parents@[idx] {
                None => self.witness_traces@[idx] == seq![self.nodes@[idx].0],
                Some(p) =>
                    (p as int) < idx
                        && self.witness_traces@[idx]
                            == self.witness_traces@[p as int].push(self.nodes@[idx].0),
            },
    {
        reveal(Product::inv);
    }

    proof fn lemma_inv_depth_mono(
        &self,
        graph: &Graph,
        initial: Seq<u32>,
        eval_atom: spec_fn(A, u32) -> bool,
        i: int,
        j: int,
    )
        requires
            self.inv(graph, initial, eval_atom),
            0 <= i <= j < self.nodes@.len(),
        ensures
            self.witness_traces@[i].len() <= self.witness_traces@[j].len(),
    {
        reveal(Product::inv);
    }

    /// Every discovered state at index `idx < expanded` has all of its product
    /// successors (every `graph.is_edge(from, to)`) already present in `self.nodes`
    /// at depth at most `witness_traces[idx].len() + 1`.
    #[verifier::opaque]
    spec fn closed_up_to(
        &self,
        expanded: int,
        graph: &Graph,
        eval_atom: spec_fn(A, u32) -> bool,
    ) -> bool {
        forall |idx: int, to: u32|
            0 <= idx < expanded && idx < self.nodes@.len()
                && #[trigger] graph.is_edge(self.nodes@[idx].0, to)
            ==> exists |k: int|
                0 <= k < self.nodes@.len()
                    && (#[trigger] self.nodes@[k]).0 == to
                    && self.witness_traces@[k].len() <= self.witness_traces@[idx].len() + 1
                    && self.plan.bits_match_trace(
                        &self.nodes@[k].1,
                        self.witness_traces@[idx].push(to),
                        eval_atom,
                        self.witness_traces@[idx].len() as int,
                    )
    }

    proof fn lemma_closed_get(
        &self,
        expanded: int,
        graph: &Graph,
        eval_atom: spec_fn(A, u32) -> bool,
        idx: int,
        to: u32,
    )
        requires
            self.closed_up_to(expanded, graph, eval_atom),
            0 <= idx < expanded,
            idx < self.nodes@.len(),
            graph.is_edge(self.nodes@[idx].0, to),
        ensures
            exists |k: int|
                0 <= k < self.nodes@.len()
                    && (#[trigger] self.nodes@[k]).0 == to
                    && self.witness_traces@[k].len() <= self.witness_traces@[idx].len() + 1
                    && self.plan.bits_match_trace(
                        &self.nodes@[k].1,
                        self.witness_traces@[idx].push(to),
                        eval_atom,
                        self.witness_traces@[idx].len() as int,
                    ),
    {
        reveal(Product::closed_up_to);
    }

    proof fn lemma_closed_advance(
        &self,
        expanded: int,
        graph: &Graph,
        eval_atom: spec_fn(A, u32) -> bool,
    )
        requires
            self.closed_up_to(expanded, graph, eval_atom),
            0 <= expanded < self.nodes@.len(),
            forall |to: u32| #[trigger] graph.is_edge(self.nodes@[expanded].0, to) ==>
                exists |k: int|
                    0 <= k < self.nodes@.len()
                        && (#[trigger] self.nodes@[k]).0 == to
                        && self.witness_traces@[k].len() <= self.witness_traces@[expanded].len() + 1
                        && self.plan.bits_match_trace(
                            &self.nodes@[k].1,
                            self.witness_traces@[expanded].push(to),
                            eval_atom,
                            self.witness_traces@[expanded].len() as int,
                        ),
        ensures
            self.closed_up_to(expanded + 1, graph, eval_atom),
    {
        reveal(Product::closed_up_to);
    }

    fn new(
        plan: &'a MonitorPlan<A>,
        limit: usize,
        graph: Ghost<&Graph>,
        initial: Ghost<Seq<u32>>,
        eval_atom: Ghost<spec_fn(A, u32) -> bool>,
    ) -> (out: Self)
        requires
            plan.wf(),
            graph@.wf(),
        ensures
            out.plan == plan,
            out.limit == limit,
            out.nodes@.len() == 0,
            out.inv(graph@, initial@, eval_atom@),
            out.closed_up_to(0, graph@, eval_atom@),
    {
        let out = Product {
            plan,
            limit,
            nodes: Vec::new(),
            parents: Vec::new(),
            witness_traces: Ghost(Seq::empty()),
        };
        proof {
            reveal(Product::inv);
            reveal(Product::closed_up_to);
        }
        out
    }

    /// Linear membership check on `self.nodes` (equivalent to `FxHashSet::contains`).
    fn seen_contains(&self, state: u32, bits: &MonitorBits) -> (found: bool)
        ensures
            found == self.contains_state(state, bits.words@),
    {
        let mut i: usize = 0;
        while i < self.nodes.len()
            invariant
                i <= self.nodes@.len(),
                forall |k: int| 0 <= k < i ==> !(
                    (#[trigger] self.nodes@[k]).0 == state
                        && self.nodes@[k].1.words@ == bits.words@
                ),
            decreases self.nodes@.len() - i,
        {
            if self.nodes[i].0 == state && bits_eq(&self.nodes[i].1, bits) {
                assert(self.nodes@[i as int].0 == state && self.nodes@[i as int].1.words@ == bits.words@);
                return true;
            }
            i = i + 1;
        }
        false
    }

    /// Reconstruct the execution prefix ending at `(state, parent)` by walking
    /// `self.parents` backward and reversing (mirrors `Product::trace`).
    fn trace(
        &self,
        state: u32,
        parent: Option<usize>,
        graph: Ghost<&Graph>,
        initial: Ghost<Seq<u32>>,
        eval_atom: Ghost<spec_fn(A, u32) -> bool>,
    ) -> (out: Vec<u32>)
        requires
            self.inv(graph@, initial@, eval_atom@),
            match parent {
                None => true,
                Some(p) => (p as int) < self.nodes@.len(),
            },
        ensures
            out@ == match parent {
                None => seq![state],
                Some(p) => self.witness_traces@[p as int].push(state),
            },
    {
        proof {
            self.lemma_inv_meta(graph@, initial@, eval_atom@);
            match parent {
                None => {}
                Some(p) => {
                    self.lemma_inv_node(graph@, initial@, eval_atom@, p as int);
                }
            }
        }
        let mut rev: Vec<u32> = Vec::new();
        rev.push(state);
        let mut cur: Option<usize> = parent;

        let ghost target: Seq<u32> = match parent {
            None => seq![state],
            Some(p) => self.witness_traces@[p as int].push(state),
        };

        while cur.is_some()
            invariant
                self.inv(graph@, initial@, eval_atom@),
                match cur {
                    None => rev@.len() == target.len()
                        && (forall |k: int| 0 <= k < rev@.len() ==>
                            rev@[k] == target[target.len() - 1 - k]),
                    Some(idx) => {
                        let prefix = self.witness_traces@[idx as int];
                        &&& (idx as int) < self.nodes@.len()
                        &&& prefix.len() + rev@.len() == target.len()
                        &&& target.take(prefix.len() as int) == prefix
                        &&& (forall |k: int| 0 <= k < rev@.len() ==>
                            rev@[k] == target[target.len() - 1 - k])
                    }
                },
            decreases match cur {
                None => 0int,
                Some(idx) => (idx as int) + 1,
            },
        {
            let idx = cur.unwrap();
            proof {
                self.lemma_inv_meta(graph@, initial@, eval_atom@);
                self.lemma_inv_node(graph@, initial@, eval_atom@, idx as int);
            }
            let ghost prefix = self.witness_traces@[idx as int];
            let st = self.nodes[idx].0;
            let prev = self.parents[idx];
            assert(prefix[prefix.len() - 1] == st);
            assert(target[prefix.len() - 1] == st);
            rev.push(st);
            proof {
                match prev {
                    None => {
                        assert(prefix.len() == 1);
                        assert(rev@.len() == target.len());
                    }
                    Some(p) => {
                        let p_tr = self.witness_traces@[p as int];
                        assert((p as int) < (idx as int));
                        assert(prefix == p_tr.push(st));
                        assert(target.take(p_tr.len() as int) =~= p_tr);
                    }
                }
            }
            cur = prev;
        }

        // Reverse `rev` into `out`.
        let len = rev.len();
        let mut out: Vec<u32> = Vec::with_capacity(len);
        let mut i: usize = 0;
        while i < len
            invariant
                i <= len,
                len == rev@.len(),
                len == target.len(),
                out@.len() == i,
                forall |k: int| 0 <= k < rev@.len() ==> rev@[k] == target[target.len() - 1 - k],
                forall |k: int| 0 <= k < i ==> out@[k] == target[k],
            decreases len - i,
        {
            out.push(rev[len - 1 - i]);
            i = i + 1;
        }
        assert(out@ =~= target);
        out
    }

    /// Discover a product state `(state, bits)` reached via `parent`.
    /// Mirrors `Product::discover` in `past/product.rs`.
    fn discover<E>(
        &mut self,
        state: u32,
        bits: MonitorBits,
        parent: Option<usize>,
        graph: Ghost<&Graph>,
        initial: Ghost<Seq<u32>>,
        eval_atom: Ghost<spec_fn(A, u32) -> bool>,
        trace_ghost: Ghost<Seq<u32>>,
        expanded: Ghost<int>,
    ) -> (res: Result<Option<Failure>, ProductError<E>>)
        requires
            old(self).inv(graph@, initial@, eval_atom@),
            old(self).closed_up_to(expanded@, graph@, eval_atom@),
            expanded@ <= old(self).nodes@.len(),
            (state as int) < graph@.num_states,
            valid_prefix(graph@, initial@, trace_ghost@),
            trace_ghost@[trace_ghost@.len() - 1] == state,
            old(self).plan.bits_match_trace(
                &bits,
                trace_ghost@,
                eval_atom@,
                trace_ghost@.len() - 1,
            ),
            match parent {
                None => trace_ghost@ == seq![state] && initial@.contains(state),
                Some(p) =>
                    (p as int) < old(self).nodes@.len()
                        && trace_ghost@ == old(self).witness_traces@[p as int].push(state),
            },
            forall |k: int| 0 <= k < old(self).nodes@.len() ==>
                (#[trigger] old(self).witness_traces@[k]).len() <= trace_ghost@.len(),
        ensures
            final(self).plan == old(self).plan,
            final(self).limit == old(self).limit,
            final(self).inv(graph@, initial@, eval_atom@),
            final(self).closed_up_to(expanded@, graph@, eval_atom@),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            forall |k: int| 0 <= k < old(self).nodes@.len() ==>
                #[trigger] final(self).nodes@[k] == old(self).nodes@[k],
            forall |k: int| 0 <= k < old(self).nodes@.len() ==>
                #[trigger] final(self).parents@[k] == old(self).parents@[k],
            forall |k: int| 0 <= k < old(self).nodes@.len() ==>
                #[trigger] final(self).witness_traces@[k] == old(self).witness_traces@[k],
            forall |k: int| old(self).nodes@.len() <= k < final(self).nodes@.len() ==>
                #[trigger] final(self).witness_traces@[k] == trace_ghost@,
            match res {
                Ok(Some(failure)) => {
                    &&& final(self).nodes@ == old(self).nodes@
                    &&& final(self).witness_traces@ == old(self).witness_traces@
                    &&& (failure.root as int) < final(self).plan.roots@.len()
                    &&& failure.states@ == trace_ghost@
                    &&& valid_prefix(graph@, initial@, failure.states@)
                    &&& !satisfies_at(
                        final(self).plan.nodes@,
                        final(self).plan.root_nodes@[failure.root as int].0 as int,
                        failure.states@,
                        eval_atom@,
                        failure.states@.len() - 1,
                    )
                }
                Ok(None) => {
                    exists |k: int|
                        0 <= k < final(self).nodes@.len()
                            && (#[trigger] final(self).nodes@[k]).0 == state
                            && final(self).witness_traces@[k].len() <= trace_ghost@.len()
                            && final(self).plan.bits_match_trace(
                                &final(self).nodes@[k].1,
                                trace_ghost@,
                                eval_atom@,
                                trace_ghost@.len() - 1,
                            )
                }
                Err(ProductError::ProductLimitExceeded(lim)) => {
                    &&& lim == old(self).limit
                    &&& old(self).nodes@.len() >= old(self).limit
                }
                Err(_) => false,
            },
    {
        proof {
            reveal(Product::inv);
        }
        if self.seen_contains(state, &bits) {
            proof {
                let k = choose |k: int|
                    0 <= k < self.nodes@.len()
                        && (#[trigger] self.nodes@[k]).0 == state
                        && self.nodes@[k].1.words@ == bits.words@;
                lemma_bits_match_trace_congr(
                    self.plan,
                    &bits,
                    &self.nodes@[k].1,
                    trace_ghost@,
                    eval_atom@,
                    trace_ghost@.len() - 1,
                );
            }
            return Ok(None);
        }

        // Check every root before enforcing the product limit, matching `past/product.rs`.
        let mut r: usize = 0;
        while r < self.plan.roots.len()
            invariant
                *self == *old(self),
                r <= self.plan.roots@.len(),
                self.plan.wf(),
                self.inv(graph@, initial@, eval_atom@),
                self.closed_up_to(expanded@, graph@, eval_atom@),
                valid_prefix(graph@, initial@, trace_ghost@),
                trace_ghost@.len() >= 1,
                trace_ghost@[trace_ghost@.len() - 1] == state,
                match parent {
                    None => trace_ghost@ == seq![state],
                    Some(p) => (p as int) < self.nodes@.len()
                        && trace_ghost@ == self.witness_traces@[p as int].push(state),
                },
                self.plan.bits_match_trace(
                    &bits,
                    trace_ghost@,
                    eval_atom@,
                    trace_ghost@.len() - 1,
                ),
                forall |j: int| 0 <= j < r ==> bits.bit_at(self.plan.roots@[j] as int),
            decreases self.plan.roots@.len() - r,
        {
            let lbl = self.plan.label(
                &bits,
                r,
                Ghost(trace_ghost@),
                eval_atom,
                Ghost(trace_ghost@.len() - 1),
            );
            match lbl {
                Some(false) => {
                    let states = self.trace(state, parent, graph, initial, eval_atom);
                    return Ok(Some(Failure { root: r, states }));
                }
                Some(true) => {}
                None => {
                    // Unreachable since `r < self.plan.roots.len()`.
                    assert(false);
                }
            }
            r = r + 1;
        }

        if self.nodes.len() >= self.limit {
            return Err(ProductError::ProductLimitExceeded(self.limit));
        }

        let ghost old_len: int = self.nodes@.len() as int;
        let ghost bits_words = bits.words@;
        self.nodes.push((state, bits));
        self.parents.push(parent);
        self.witness_traces = Ghost(self.witness_traces@.push(trace_ghost@));

        proof {
            reveal(Product::inv);
            reveal(Product::closed_up_to);
            // Preserve `closed_up_to(expanded@)` since `nodes` only grew at `old_len`.
            assert forall |idx: int, to: u32|
                0 <= idx < expanded@ && idx < self.nodes@.len()
                    && #[trigger] graph@.is_edge(self.nodes@[idx].0, to)
                implies exists |k: int|
                    0 <= k < self.nodes@.len()
                        && (#[trigger] self.nodes@[k]).0 == to
                        && self.witness_traces@[k].len() <= self.witness_traces@[idx].len() + 1
                        && self.plan.bits_match_trace(
                            &self.nodes@[k].1,
                            self.witness_traces@[idx].push(to),
                            eval_atom@,
                            self.witness_traces@[idx].len() as int,
                        )
            by {
                if idx < old_len {
                    assert(old(self).nodes@[idx] == self.nodes@[idx]);
                    assert(old(self).witness_traces@[idx] == self.witness_traces@[idx]);
                    let k = choose |k: int|
                        0 <= k < old_len
                            && (#[trigger] old(self).nodes@[k]).0 == to
                            && old(self).witness_traces@[k].len() <= old(self).witness_traces@[idx].len() + 1
                            && self.plan.bits_match_trace(
                                &old(self).nodes@[k].1,
                                old(self).witness_traces@[idx].push(to),
                                eval_atom@,
                                old(self).witness_traces@[idx].len() as int,
                            );
                    assert(self.nodes@[k] == old(self).nodes@[k]);
                    assert(self.witness_traces@[k] == old(self).witness_traces@[k]);
                }
            }
            assert(self.nodes@[old_len].0 == state && self.nodes@[old_len].1.words@ == bits_words);
        }

        Ok(None)
    }
}

/// If two `MonitorBits` have identical word arrays, they have identical
/// `bits_match_trace` satisfaction.
proof fn lemma_bits_match_trace_congr<A>(
    plan: &MonitorPlan<A>,
    b1: &MonitorBits,
    b2: &MonitorBits,
    trace: Seq<u32>,
    eval_atom: spec_fn(A, u32) -> bool,
    i: int,
)
    requires
        b1.words@ == b2.words@,
        plan.bits_match_trace(b1, trace, eval_atom, i),
    ensures
        plan.bits_match_trace(b2, trace, eval_atom, i),
{
    assert forall |idx: int| plan.bit_count as int <= idx < b2.words@.len() * 64
        implies !b2.bit_at(idx)
    by {
        assert(!b1.bit_at(idx));
        assert(b1.bit_at(idx) == b2.bit_at(idx));
    }
    assert(b2.wf(plan.bit_count as int));
    assert forall |k: int| 0 <= k < plan.nodes@.len() implies match #[trigger] plan.slots@[k] {
        Some(slot) => b2.bit_at(slot as int) == satisfies_at(plan.nodes@, k, trace, eval_atom, i),
        None => true,
    } by {
        match plan.slots@[k] {
            Some(slot) => {
                assert(b1.bit_at(slot as int) == b2.bit_at(slot as int));
            }
            None => {}
        }
    }
}

/// Pure-past `bits_match_trace` at index `i < trace.len()` is preserved when
/// appending a future state `to` to `trace`.
proof fn lemma_bits_match_trace_push<A>(
    plan: &MonitorPlan<A>,
    bits: &MonitorBits,
    trace: Seq<u32>,
    to: u32,
    eval_atom: spec_fn(A, u32) -> bool,
    i: int,
)
    requires
        plan.wf(),
        0 <= i < trace.len(),
        plan.bits_match_trace(bits, trace, eval_atom, i),
    ensures
        plan.bits_match_trace(bits, trace.push(to), eval_atom, i),
{
    assert forall |k: int| 0 <= k < plan.nodes@.len() implies match #[trigger] plan.slots@[k] {
        Some(slot) =>
            bits.bit_at(slot as int)
                == satisfies_at(plan.nodes@, k, trace.push(to), eval_atom, i),
        None => true,
    } by {
        match plan.slots@[k] {
            Some(_slot) => {
                lemma_prefix_satisfies_irrelevant(plan.nodes@, k, trace, to, eval_atom, i);
            }
            None => {}
        }
    }
}

/// Helper: if a product state `(state, bits)` is in `nodes` and matches `trace`
/// at `trace.len() - 1`, then every other `MonitorBits` matching `trace` has
/// identical bit readings (and identical words by `lemma_monitor_bits_ext`).
proof fn lemma_step_bits_agreement<A>(
    plan: &MonitorPlan<A>,
    b1: &MonitorBits,
    b2: &MonitorBits,
    trace1: Seq<u32>,
    trace2: Seq<u32>,
    eval_atom: spec_fn(A, u32) -> bool,
    to: u32,
)
    requires
        plan.wf(),
        trace1.len() >= 1,
        trace2.len() >= 1,
        trace1[trace1.len() - 1] == trace2[trace2.len() - 1],
        plan.bits_match_trace(b1, trace1, eval_atom, trace1.len() - 1),
        plan.bits_match_trace(b2, trace2, eval_atom, trace2.len() - 1),
        b1.words@ == b2.words@,
    ensures
        forall |n: int| 0 <= n < plan.nodes@.len() ==>
            satisfies_at(plan.nodes@, n, trace1.push(to), eval_atom, trace1.len() as int)
                == satisfies_at(plan.nodes@, n, trace2.push(to), eval_atom, trace2.len() as int),
{
    lemma_step_bits_agreement_up_to(
        plan, b1, b2, trace1, trace2, eval_atom, to, plan.nodes@.len() as int,
    );
}

proof fn lemma_step_bits_agreement_up_to<A>(
    plan: &MonitorPlan<A>,
    b1: &MonitorBits,
    b2: &MonitorBits,
    trace1: Seq<u32>,
    trace2: Seq<u32>,
    eval_atom: spec_fn(A, u32) -> bool,
    to: u32,
    limit: int,
)
    requires
        plan.wf(),
        0 <= limit <= plan.nodes@.len(),
        trace1.len() >= 1,
        trace2.len() >= 1,
        trace1[trace1.len() - 1] == trace2[trace2.len() - 1],
        plan.bits_match_trace(b1, trace1, eval_atom, trace1.len() - 1),
        plan.bits_match_trace(b2, trace2, eval_atom, trace2.len() - 1),
        b1.words@ == b2.words@,
    ensures
        forall |n: int| 0 <= n < limit ==>
            satisfies_at(plan.nodes@, n, trace1.push(to), eval_atom, trace1.len() as int)
                == satisfies_at(plan.nodes@, n, trace2.push(to), eval_atom, trace2.len() as int),
    decreases limit,
{
    if limit == 0 {
        return;
    }
    lemma_step_bits_agreement_up_to(
        plan, b1, b2, trace1, trace2, eval_atom, to, limit - 1,
    );
    let n = limit - 1;
    let t1 = trace1.push(to);
    let t2 = trace2.push(to);
    let i1 = trace1.len() as int;
    let i2 = trace2.len() as int;

    assert(past_monitor::node_operands_valid(plan.nodes@, n));
    assert(t1[i1] == to && t2[i2] == to);
    assert(t1[i1 - 1] == trace1[i1 - 1] && t2[i2 - 1] == trace2[i2 - 1]);
    assert((t1[i1 - 1] == t1[i1]) == (t2[i2 - 1] == t2[i2]));

    // Every retained slot agrees between `t1` at `i1 - 1` and `t2` at `i2 - 1`
    // because `b1.words@ == b2.words@` and `satisfies_at` depends only on prefix `0..=i-1`.
    match plan.nodes@[n] {
        past_monitor::Node::Atom(_) => {}
        past_monitor::Node::Not(a) => {
            assert(0 <= a.0 as int && (a.0 as int) < n);
            assert(satisfies_at(plan.nodes@, a.0 as int, t1, eval_atom, i1)
                == satisfies_at(plan.nodes@, a.0 as int, t2, eval_atom, i2));
        }
        past_monitor::Node::And(a, b)
        | past_monitor::Node::Or(a, b)
        | past_monitor::Node::Implies(a, b) => {
            assert(0 <= a.0 as int && (a.0 as int) < n);
            assert(0 <= b.0 as int && (b.0 as int) < n);
            assert(satisfies_at(plan.nodes@, a.0 as int, t1, eval_atom, i1)
                == satisfies_at(plan.nodes@, a.0 as int, t2, eval_atom, i2));
            assert(satisfies_at(plan.nodes@, b.0 as int, t1, eval_atom, i1)
                == satisfies_at(plan.nodes@, b.0 as int, t2, eval_atom, i2));
        }
        past_monitor::Node::Once(a) => {
            assert(satisfies_at(plan.nodes@, a.0 as int, t1, eval_atom, i1)
                == satisfies_at(plan.nodes@, a.0 as int, t2, eval_atom, i2));
            past_monitor::lemma_once_recurrence(plan.nodes@, n, a, t1, eval_atom, i1);
            past_monitor::lemma_once_recurrence(plan.nodes@, n, a, t2, eval_atom, i2);
            lemma_prefix_satisfies_irrelevant(plan.nodes@, n, trace1, to, eval_atom, i1 - 1);
            lemma_prefix_satisfies_irrelevant(plan.nodes@, n, trace2, to, eval_atom, i2 - 1);
            assert(plan.slots@[n].is_some());
            let slot = plan.slots@[n].unwrap();
            assert(plan.slots@[n] == Some(slot));
            assert(b1.bit_at(slot as int) == b2.bit_at(slot as int));
        }
        past_monitor::Node::Historically(a) => {
            assert(satisfies_at(plan.nodes@, a.0 as int, t1, eval_atom, i1)
                == satisfies_at(plan.nodes@, a.0 as int, t2, eval_atom, i2));
            past_monitor::lemma_historically_recurrence(plan.nodes@, n, a, t1, eval_atom, i1);
            past_monitor::lemma_historically_recurrence(plan.nodes@, n, a, t2, eval_atom, i2);
            lemma_prefix_satisfies_irrelevant(plan.nodes@, n, trace1, to, eval_atom, i1 - 1);
            lemma_prefix_satisfies_irrelevant(plan.nodes@, n, trace2, to, eval_atom, i2 - 1);
            assert(plan.slots@[n].is_some());
            let slot = plan.slots@[n].unwrap();
            assert(plan.slots@[n] == Some(slot));
            assert(b1.bit_at(slot as int) == b2.bit_at(slot as int));
        }
        past_monitor::Node::Since(a, b) => {
            assert(satisfies_at(plan.nodes@, a.0 as int, t1, eval_atom, i1)
                == satisfies_at(plan.nodes@, a.0 as int, t2, eval_atom, i2));
            assert(satisfies_at(plan.nodes@, b.0 as int, t1, eval_atom, i1)
                == satisfies_at(plan.nodes@, b.0 as int, t2, eval_atom, i2));
            past_monitor::lemma_since_recurrence(plan.nodes@, n, a, b, t1, eval_atom, i1);
            past_monitor::lemma_since_recurrence(plan.nodes@, n, a, b, t2, eval_atom, i2);
            lemma_prefix_satisfies_irrelevant(plan.nodes@, n, trace1, to, eval_atom, i1 - 1);
            lemma_prefix_satisfies_irrelevant(plan.nodes@, n, trace2, to, eval_atom, i2 - 1);
            assert(plan.slots@[n].is_some());
            let slot = plan.slots@[n].unwrap();
            assert(plan.slots@[n] == Some(slot));
            assert(b1.bit_at(slot as int) == b2.bit_at(slot as int));
        }
        past_monitor::Node::Previously(a) | past_monitor::Node::WeakPreviously(a) => {
            lemma_prefix_satisfies_irrelevant(plan.nodes@, a.0 as int, trace1, to, eval_atom, i1 - 1);
            lemma_prefix_satisfies_irrelevant(plan.nodes@, a.0 as int, trace2, to, eval_atom, i2 - 1);
            assert(plan.slots@[a.0 as int].is_some());
            let slot = plan.slots@[a.0 as int].unwrap();
            assert(plan.slots@[a.0 as int] == Some(slot));
            assert(b1.bit_at(slot as int) == b2.bit_at(slot as int));
        }
        past_monitor::Node::PrevDistinct(a) => {
            past_monitor::lemma_prev_distinct_recurrence(plan.nodes@, n, a, t1, eval_atom, i1);
            past_monitor::lemma_prev_distinct_recurrence(plan.nodes@, n, a, t2, eval_atom, i2);
            lemma_prefix_satisfies_irrelevant(plan.nodes@, a.0 as int, trace1, to, eval_atom, i1 - 1);
            lemma_prefix_satisfies_irrelevant(plan.nodes@, a.0 as int, trace2, to, eval_atom, i2 - 1);
            lemma_prefix_satisfies_irrelevant(plan.nodes@, n, trace1, to, eval_atom, i1 - 1);
            lemma_prefix_satisfies_irrelevant(plan.nodes@, n, trace2, to, eval_atom, i2 - 1);
            assert(plan.slots@[a.0 as int].is_some());
            assert(plan.slots@[n].is_some());
            let sa = plan.slots@[a.0 as int].unwrap();
            let sn = plan.slots@[n].unwrap();
            assert(plan.slots@[a.0 as int] == Some(sa));
            assert(plan.slots@[n] == Some(sn));
            assert(b1.bit_at(sa as int) == b2.bit_at(sa as int));
            assert(b1.bit_at(sn as int) == b2.bit_at(sn as int));
        }
    }
    assert(satisfies_at(plan.nodes@, n, t1, eval_atom, i1)
        == satisfies_at(plan.nodes@, n, t2, eval_atom, i2));
}

/// Pure-past satisfaction at index `i < trace.len()` is unaffected by appending
/// a future state `to` to `trace`.
proof fn lemma_prefix_satisfies_irrelevant<A, S>(
    nodes: Seq<past_monitor::Node<A>>,
    n: int,
    trace: Seq<S>,
    to: S,
    eval_atom: spec_fn(A, S) -> bool,
    i: int,
)
    requires
        past_monitor::dag_valid(nodes),
        0 <= n < nodes.len(),
        0 <= i < trace.len(),
    ensures
        satisfies_at(nodes, n, trace.push(to), eval_atom, i)
            == satisfies_at(nodes, n, trace, eval_atom, i),
    decreases n, i,
{
    let ext = trace.push(to);
    assert(past_monitor::node_operands_valid(nodes, n));
    assert(ext[i] == trace[i]);
    match nodes[n] {
        past_monitor::Node::Atom(_) => {}
        past_monitor::Node::Not(a) => {
            lemma_prefix_satisfies_irrelevant(nodes, a.0 as int, trace, to, eval_atom, i);
        }
        past_monitor::Node::And(a, b)
        | past_monitor::Node::Or(a, b)
        | past_monitor::Node::Implies(a, b) => {
            lemma_prefix_satisfies_irrelevant(nodes, a.0 as int, trace, to, eval_atom, i);
            lemma_prefix_satisfies_irrelevant(nodes, b.0 as int, trace, to, eval_atom, i);
        }
        past_monitor::Node::Once(a) => {
            past_monitor::lemma_once_recurrence(nodes, n, a, ext, eval_atom, i);
            past_monitor::lemma_once_recurrence(nodes, n, a, trace, eval_atom, i);
            lemma_prefix_satisfies_irrelevant(nodes, a.0 as int, trace, to, eval_atom, i);
            if i > 0 {
                lemma_prefix_satisfies_irrelevant(nodes, n, trace, to, eval_atom, i - 1);
            }
        }
        past_monitor::Node::Historically(a) => {
            past_monitor::lemma_historically_recurrence(nodes, n, a, ext, eval_atom, i);
            past_monitor::lemma_historically_recurrence(nodes, n, a, trace, eval_atom, i);
            lemma_prefix_satisfies_irrelevant(nodes, a.0 as int, trace, to, eval_atom, i);
            if i > 0 {
                lemma_prefix_satisfies_irrelevant(nodes, n, trace, to, eval_atom, i - 1);
            }
        }
        past_monitor::Node::Since(a, b) => {
            past_monitor::lemma_since_recurrence(nodes, n, a, b, ext, eval_atom, i);
            past_monitor::lemma_since_recurrence(nodes, n, a, b, trace, eval_atom, i);
            lemma_prefix_satisfies_irrelevant(nodes, a.0 as int, trace, to, eval_atom, i);
            lemma_prefix_satisfies_irrelevant(nodes, b.0 as int, trace, to, eval_atom, i);
            if i > 0 {
                lemma_prefix_satisfies_irrelevant(nodes, n, trace, to, eval_atom, i - 1);
            }
        }
        past_monitor::Node::Previously(a) | past_monitor::Node::WeakPreviously(a) => {
            if i > 0 {
                lemma_prefix_satisfies_irrelevant(nodes, a.0 as int, trace, to, eval_atom, i - 1);
            }
        }
        past_monitor::Node::PrevDistinct(a) => {
            past_monitor::lemma_prev_distinct_recurrence(nodes, n, a, ext, eval_atom, i);
            past_monitor::lemma_prev_distinct_recurrence(nodes, n, a, trace, eval_atom, i);
            if i > 0 {
                assert(ext[i - 1] == trace[i - 1]);
                lemma_prefix_satisfies_irrelevant(nodes, a.0 as int, trace, to, eval_atom, i - 1);
                lemma_prefix_satisfies_irrelevant(nodes, n, trace, to, eval_atom, i - 1);
            }
        }
    }
}

/// Every valid finite execution prefix of ANY length is represented by some
/// product state in `product.nodes`.
proof fn lemma_trace_has_product_node<A>(
    product: &Product<'_, A>,
    graph: &Graph,
    initial: Seq<u32>,
    eval_atom: spec_fn(A, u32) -> bool,
    trace: Seq<u32>,
)
    requires
        product.inv(graph, initial, eval_atom),
        product.closed_up_to(product.nodes@.len() as int, graph, eval_atom),
        forall |s: u32| initial.contains(s) ==> exists |k: int|
            0 <= k < product.nodes@.len()
                && (#[trigger] product.nodes@[k]).0 == s
                && product.plan.bits_match_trace(&product.nodes@[k].1, seq![s], eval_atom, 0),
        valid_prefix(graph, initial, trace),
    ensures
        exists |k: int|
            0 <= k < product.nodes@.len()
                && (#[trigger] product.nodes@[k]).0 == trace[trace.len() - 1]
                && product.plan.bits_match_trace(
                    &product.nodes@[k].1,
                    trace,
                    eval_atom,
                    trace.len() - 1,
                ),
    decreases trace.len(),
{
    if trace.len() == 1 {
        assert(trace =~= seq![trace[0]]);
        assert(initial.contains(trace[0]));
        let k = choose |k: int|
            0 <= k < product.nodes@.len()
                && (#[trigger] product.nodes@[k]).0 == trace[0]
                && product.plan.bits_match_trace(&product.nodes@[k].1, seq![trace[0]], eval_atom, 0);
        assert(product.nodes@[k].0 == trace[trace.len() - 1]);
    } else {
        let prefix = trace.take(trace.len() - 1);
        let to = trace[trace.len() - 1];
        assert(trace =~= prefix.push(to));
        assert(prefix.len() >= 1);
        assert(prefix[0] == trace[0]);
        assert forall |i: int| 0 <= i < prefix.len() - 1
            implies graph.is_edge(#[trigger] prefix[i], prefix[i + 1])
        by {
            assert(prefix[i] == trace[i] && prefix[i + 1] == trace[i + 1]);
        }
        assert(valid_prefix(graph, initial, prefix));
        lemma_trace_has_product_node(product, graph, initial, eval_atom, prefix);
        let prev_idx = choose |idx: int|
            0 <= idx < product.nodes@.len()
                && (#[trigger] product.nodes@[idx]).0 == prefix[prefix.len() - 1]
                && product.plan.bits_match_trace(
                    &product.nodes@[idx].1,
                    prefix,
                    eval_atom,
                    prefix.len() - 1,
                );
        assert(trace[trace.len() - 2] == prefix[prefix.len() - 1]);
        assert(graph.is_edge(product.nodes@[prev_idx].0, to));
        product.lemma_inv_meta(graph, initial, eval_atom);
        product.lemma_inv_node(graph, initial, eval_atom, prev_idx);
        product.lemma_closed_get(product.nodes@.len() as int, graph, eval_atom, prev_idx, to);
        let next_idx = choose |j: int|
            0 <= j < product.nodes@.len()
                && (#[trigger] product.nodes@[j]).0 == to
                && product.plan.bits_match_trace(
                    &product.nodes@[j].1,
                    product.witness_traces@[prev_idx].push(to),
                    eval_atom,
                    product.witness_traces@[prev_idx].len() as int,
                );
        lemma_step_bits_agreement(
            product.plan,
            &product.nodes@[prev_idx].1,
            &product.nodes@[prev_idx].1,
            product.witness_traces@[prev_idx],
            prefix,
            eval_atom,
            to,
        );
        assert forall |n: int| 0 <= n < product.plan.nodes@.len() implies
            match #[trigger] product.plan.slots@[n] {
                Some(slot) => product.nodes@[next_idx].1.bit_at(slot as int)
                    == satisfies_at(product.plan.nodes@, n, trace, eval_atom, trace.len() - 1),
                None => true,
            }
        by {
            match product.plan.slots@[n] {
                Some(_slot) => {
                    assert(satisfies_at(
                        product.plan.nodes@,
                        n,
                        product.witness_traces@[prev_idx].push(to),
                        eval_atom,
                        product.witness_traces@[prev_idx].len() as int,
                    ) == satisfies_at(
                        product.plan.nodes@,
                        n,
                        prefix.push(to),
                        eval_atom,
                        prefix.len() as int,
                    ));
                }
                None => {}
            }
        }
        assert(product.nodes@[next_idx].0 == trace[trace.len() - 1]);
        assert(product.plan.bits_match_trace(
            &product.nodes@[next_idx].1,
            trace,
            eval_atom,
            trace.len() - 1,
        ));
    }
}

/// Core completeness theorem: if every initial state was discovered and every
/// discovered product state is closed under all graph + stutter transitions,
/// then EVERY valid finite execution prefix of ANY length satisfies every root.
proof fn lemma_complete_search_implies_safety<A>(
    product: &Product<'_, A>,
    graph: &Graph,
    initial: Seq<u32>,
    eval_atom: spec_fn(A, u32) -> bool,
    trace: Seq<u32>,
)
    requires
        product.inv(graph, initial, eval_atom),
        product.closed_up_to(product.nodes@.len() as int, graph, eval_atom),
        forall |s: u32| initial.contains(s) ==> exists |k: int|
            0 <= k < product.nodes@.len()
                && (#[trigger] product.nodes@[k]).0 == s
                && product.plan.bits_match_trace(&product.nodes@[k].1, seq![s], eval_atom, 0),
        valid_prefix(graph, initial, trace),
    ensures
        forall |r: int| 0 <= r < product.plan.roots@.len() ==>
            satisfies_at(
                product.plan.nodes@,
                product.plan.root_nodes@[r].0 as int,
                trace,
                eval_atom,
                trace.len() - 1,
            ),
{
    lemma_trace_has_product_node(product, graph, initial, eval_atom, trace);
    let k = choose |k: int|
        0 <= k < product.nodes@.len()
            && (#[trigger] product.nodes@[k]).0 == trace[trace.len() - 1]
            && product.plan.bits_match_trace(
                &product.nodes@[k].1,
                trace,
                eval_atom,
                trace.len() - 1,
            );
    product.lemma_inv_meta(graph, initial, eval_atom);
    product.lemma_inv_node(graph, initial, eval_atom, k);
    assert forall |r: int| 0 <= r < product.plan.roots@.len() implies
        satisfies_at(
            product.plan.nodes@,
            product.plan.root_nodes@[r].0 as int,
            trace,
            eval_atom,
            trace.len() - 1,
        )
    by {
        let root_node = product.plan.root_nodes@[r].0 as int;
        let root_slot = product.plan.roots@[r];
        assert(product.plan.slots@[root_node] == Some(root_slot));
        assert(product.nodes@[k].1.bit_at(root_slot as int));
    }
}

pub open spec fn initial_state_discovered<A>(
    nodes: Seq<(u32, MonitorBits)>,
    witness_traces: Seq<Seq<u32>>,
    plan: &MonitorPlan<A>,
    eval_atom: spec_fn(A, u32) -> bool,
    s: u32,
) -> bool {
    exists |idx: int|
        0 <= idx < nodes.len()
            && (#[trigger] nodes[idx]).0 == s
            && witness_traces[idx].len() <= 1
            && plan.bits_match_trace(&nodes[idx].1, seq![s], eval_atom, 0)
}

/// Bounded-depth completeness for FIFO BFS: if all initial states are
/// discovered at depth 1 and all nodes `< head` are closed, then every valid
/// prefix of length `<= witness_traces[head].len()` has a matching discovered
/// node at depth `<= trace.len()`.
proof fn lemma_bounded_trace_has_product_node<A>(
    product: &Product<'_, A>,
    graph: &Graph,
    initial: Seq<u32>,
    eval_atom: spec_fn(A, u32) -> bool,
    head: int,
    trace: Seq<u32>,
)
    requires
        product.inv(graph, initial, eval_atom),
        product.closed_up_to(head, graph, eval_atom),
        0 <= head < product.nodes@.len(),
        forall |k: int| 0 <= k < initial.len() ==>
            initial_state_discovered(
                product.nodes@,
                product.witness_traces@,
                product.plan,
                eval_atom,
                #[trigger] initial[k],
            ),
        valid_prefix(graph, initial, trace),
        trace.len() <= product.witness_traces@[head].len(),
    ensures
        exists |k: int|
            0 <= k < product.nodes@.len()
                && (#[trigger] product.nodes@[k]).0 == trace[trace.len() - 1]
                && product.witness_traces@[k].len() <= trace.len()
                && product.plan.bits_match_trace(
                    &product.nodes@[k].1,
                    trace,
                    eval_atom,
                    trace.len() - 1,
                ),
    decreases trace.len(),
{
    product.lemma_inv_meta(graph, initial, eval_atom);
    if trace.len() == 1 {
        assert(trace =~= seq![trace[0]]);
        assert(initial.contains(trace[0]));
        let ik = choose |ik: int| 0 <= ik < initial.len() && initial[ik] == trace[0];
        assert(initial_state_discovered(
            product.nodes@,
            product.witness_traces@,
            product.plan,
            eval_atom,
            initial[ik],
        ));
        let k = choose |k: int|
            0 <= k < product.nodes@.len()
                && (#[trigger] product.nodes@[k]).0 == trace[0]
                && product.witness_traces@[k].len() <= 1
                && product.plan.bits_match_trace(&product.nodes@[k].1, seq![trace[0]], eval_atom, 0);
        assert(product.nodes@[k].0 == trace[trace.len() - 1]);
    } else {
        let prefix = trace.take(trace.len() - 1);
        let to = trace[trace.len() - 1];
        assert(trace =~= prefix.push(to));
        assert(prefix.len() >= 1);
        assert(prefix[0] == trace[0]);
        assert forall |i: int| 0 <= i < prefix.len() - 1
            implies graph.is_edge(#[trigger] prefix[i], prefix[i + 1])
        by {
            assert(prefix[i] == trace[i] && prefix[i + 1] == trace[i + 1]);
        }
        assert(valid_prefix(graph, initial, prefix));
        lemma_bounded_trace_has_product_node(product, graph, initial, eval_atom, head, prefix);
        let k_prev = choose |k: int|
            0 <= k < product.nodes@.len()
                && (#[trigger] product.nodes@[k]).0 == prefix[prefix.len() - 1]
                && product.witness_traces@[k].len() <= prefix.len()
                && product.plan.bits_match_trace(
                    &product.nodes@[k].1,
                    prefix,
                    eval_atom,
                    prefix.len() - 1,
                );
        // Since `witness_traces[k_prev].len() <= prefix.len() < trace.len() <= witness_traces[head].len()`,
        // monotonicity of BFS depth forces `k_prev < head`.
        if k_prev >= head {
            product.lemma_inv_depth_mono(graph, initial, eval_atom, head, k_prev);
            assert(false);
        }
        assert(0 <= k_prev < head);
        let from = prefix[prefix.len() - 1];
        assert(trace[trace.len() - 2] == from);
        assert(graph.is_edge(from, to));
        product.lemma_closed_get(head, graph, eval_atom, k_prev, to);
        let k_next = choose |k: int|
            0 <= k < product.nodes@.len()
                && (#[trigger] product.nodes@[k]).0 == to
                && product.witness_traces@[k].len() <= product.witness_traces@[k_prev].len() + 1
                && product.plan.bits_match_trace(
                    &product.nodes@[k].1,
                    product.witness_traces@[k_prev].push(to),
                    eval_atom,
                    product.witness_traces@[k_prev].len() as int,
                );
        product.lemma_inv_node(graph, initial, eval_atom, k_prev);
        lemma_step_bits_agreement(
            product.plan,
            &product.nodes@[k_prev].1,
            &product.nodes@[k_prev].1,
            product.witness_traces@[k_prev],
            prefix,
            eval_atom,
            to,
        );
        assert(product.plan.bits_match_trace(
            &product.nodes@[k_next].1,
            trace,
            eval_atom,
            trace.len() - 1,
        ));
        assert(product.witness_traces@[k_next].len() <= trace.len());
    }
}

proof fn lemma_bounded_all_roots_hold<A>(
    product: &Product<'_, A>,
    graph: &Graph,
    initial: Seq<u32>,
    eval_atom: spec_fn(A, u32) -> bool,
    head: int,
    trace: Seq<u32>,
)
    requires
        product.inv(graph, initial, eval_atom),
        product.closed_up_to(head, graph, eval_atom),
        0 <= head < product.nodes@.len(),
        forall |k: int| 0 <= k < initial.len() ==>
            initial_state_discovered(
                product.nodes@,
                product.witness_traces@,
                product.plan,
                eval_atom,
                #[trigger] initial[k],
            ),
        valid_prefix(graph, initial, trace),
        trace.len() <= product.witness_traces@[head].len(),
    ensures
        forall |r: int| 0 <= r < product.plan.roots@.len() ==>
            satisfies_at(
                product.plan.nodes@,
                product.plan.root_nodes@[r].0 as int,
                trace,
                eval_atom,
                trace.len() - 1,
            ),
{
    lemma_bounded_trace_has_product_node(product, graph, initial, eval_atom, head, trace);
    let k = choose |k: int|
        0 <= k < product.nodes@.len()
            && (#[trigger] product.nodes@[k]).0 == trace[trace.len() - 1]
            && product.witness_traces@[k].len() <= trace.len()
            && product.plan.bits_match_trace(
                &product.nodes@[k].1,
                trace,
                eval_atom,
                trace.len() - 1,
            );
    product.lemma_inv_meta(graph, initial, eval_atom);
    product.lemma_inv_node(graph, initial, eval_atom, k);
    assert forall |r: int| 0 <= r < product.plan.roots@.len() implies
        satisfies_at(
            product.plan.nodes@,
            product.plan.root_nodes@[r].0 as int,
            trace,
            eval_atom,
            trace.len() - 1,
        )
    by {
        let root_node = product.plan.root_nodes@[r].0 as int;
        let root_slot = product.plan.roots@[r];
        assert(product.plan.slots@[root_node] == Some(root_slot));
        assert(product.nodes@[k].1.bit_at(root_slot as int));
    }
}

/// Witness predicate for `ProductError::AtomError(e)`: `atom(st, &a)` returned
/// `Err(e)` for some valid graph state `st` and some `Node::Atom(a)` in `plan`.
#[verifier::prophetic]
pub open spec fn atom_error_witness<A, E, F: Fn(u32, &A) -> Result<bool, E>>(
    graph: &Graph,
    plan: &MonitorPlan<A>,
    atom: &F,
    e: E,
) -> bool {
    exists |st: u32, k: int, a: A|
        (st as int) < graph.num_states
            && 0 <= k < plan.nodes@.len()
            && #[trigger] plan.nodes@[k] == Node::Atom(a)
            && #[trigger] atom.ensures((st, &a), Err(e))
}

/// Execute one successor step `(from -> to)` from product node `head`.
fn expand_step<'a, A, E, F: Fn(u32, &A) -> Result<bool, E>>(
    product: &mut Product<'a, A>,
    head: usize,
    from: u32,
    bits: &MonitorBits,
    to: u32,
    graph: &Graph,
    initial: &[u32],
    plan: &'a MonitorPlan<A>,
    atom: &F,
    eval_atom: Ghost<spec_fn(A, u32) -> bool>,
) -> (res: Result<Option<Failure>, ProductError<E>>)
    requires
        (head as int) < old(product).nodes@.len(),
        graph.wf(),
        plan.wf(),
        old(product).plan == plan,
        old(product).inv(graph, initial@, eval_atom@),
        old(product).closed_up_to(head as int, graph, eval_atom@),
        from == old(product).nodes@[head as int].0,
        bits.words@ == old(product).nodes@[head as int].1.words@,
        graph.is_edge(from, to),
        forall |k: int| 0 <= k < initial@.len() ==> (initial@[k] as int) < graph.num_states,
        forall |k: int| 0 <= k < initial@.len() ==>
            initial_state_discovered(
                old(product).nodes@,
                old(product).witness_traces@,
                plan,
                eval_atom@,
                #[trigger] initial@[k],
            ),
        forall |k: int| 0 <= k < old(product).nodes@.len() ==>
            (#[trigger] old(product).witness_traces@[k]).len()
                <= old(product).witness_traces@[head as int].len() + 1,
        forall |st: u32, a: &A| atom.requires((st, a)),
        forall |st: u32, a: &A, r: Result<bool, E>|
            atom.ensures((st, a), r) ==> match r {
                Ok(v) => v == (eval_atom@)(*a, st),
                Err(_) => true,
            },
    ensures
        final(product).plan == plan,
        final(product).limit == old(product).limit,
        final(product).inv(graph, initial@, eval_atom@),
        final(product).closed_up_to(head as int, graph, eval_atom@),
        final(product).nodes@.len() >= old(product).nodes@.len(),
        forall |k: int| 0 <= k < old(product).nodes@.len() ==>
            #[trigger] final(product).nodes@[k] == old(product).nodes@[k],
        forall |k: int| 0 <= k < old(product).nodes@.len() ==>
            #[trigger] final(product).witness_traces@[k] == old(product).witness_traces@[k],
        forall |k: int| 0 <= k < final(product).nodes@.len() ==>
            (#[trigger] final(product).witness_traces@[k]).len()
                <= old(product).witness_traces@[head as int].len() + 1,
        match res {
            Ok(None) => {
                exists |k: int|
                    0 <= k < final(product).nodes@.len()
                        && (#[trigger] final(product).nodes@[k]).0 == to
                        && final(product).witness_traces@[k].len()
                            <= old(product).witness_traces@[head as int].len() + 1
                        && plan.bits_match_trace(
                            &final(product).nodes@[k].1,
                            old(product).witness_traces@[head as int].push(to),
                            eval_atom@,
                            old(product).witness_traces@[head as int].len() as int,
                        )
            }
            Ok(Some(failure)) => {
                &&& (failure.root as int) < plan.roots@.len()
                &&& valid_prefix(graph, initial@, failure.states@)
                &&& !satisfies_at(
                    plan.nodes@,
                    plan.root_nodes@[failure.root as int].0 as int,
                    failure.states@,
                    eval_atom@,
                    failure.states@.len() - 1,
                )
                &&& forall |shorter: Seq<u32>, r: int|
                    valid_prefix(graph, initial@, shorter)
                        && shorter.len() < failure.states@.len()
                        && 0 <= r < plan.roots@.len()
                    ==> satisfies_at(
                        plan.nodes@,
                        plan.root_nodes@[r].0 as int,
                        shorter,
                        eval_atom@,
                        shorter.len() - 1,
                    )
            }
            Err(ProductError::AtomError(e)) => atom_error_witness(graph, plan, atom, e),
            Err(ProductError::ProductLimitExceeded(lim)) => lim == old(product).limit,
            Err(ProductError::InitialOutOfBounds(_)) => false,
        },
{
    let ghost from_tr = product.witness_traces@[head as int];
    let step = if from == to { UserStep::Stutter } else { UserStep::Change };
    let ghost next_tr = from_tr.push(to);
    proof {
        product.lemma_inv_meta(graph, initial@, eval_atom@);
        product.lemma_inv_node(graph, initial@, eval_atom@, head as int);
        assert((to as int) < graph.num_states);
        assert forall |idx: int| 0 <= idx < next_tr.len() - 1
            implies graph.is_edge(#[trigger] next_tr[idx], next_tr[idx + 1])
        by {
            if idx < from_tr.len() - 1 {
                assert(next_tr[idx] == from_tr[idx]);
                assert(next_tr[idx + 1] == from_tr[idx + 1]);
            } else {
                assert(next_tr[idx] == from && next_tr[idx + 1] == to);
            }
        }
        assert(valid_prefix(graph, initial@, next_tr));
        lemma_bits_match_trace_congr(
            plan,
            &product.nodes@[head as int].1,
            bits,
            from_tr,
            eval_atom@,
            from_tr.len() - 1,
        );
        lemma_bits_match_trace_push(
            plan,
            bits,
            from_tr,
            to,
            eval_atom@,
            from_tr.len() - 1,
        );
    }
    let eval_to = |a: &A| -> (r: Result<bool, E>)
        ensures
            r is Ok ==> r->Ok_0 == (eval_atom@)(*a, to),
            r is Err ==> atom.ensures((to, a), r),
    {
        atom(to, a)
    };
    let next_bits = match plan.advance::<u32, E, _>(
        bits,
        step,
        &eval_to,
        Ghost(next_tr),
        eval_atom,
        Ghost(from_tr.len() - 1),
    ) {
        Ok(b) => b,
        Err(e) => {
            proof {
                let k = choose |k: int|
                    0 <= k < plan.nodes@.len()
                        && match #[trigger] plan.nodes@[k] {
                            Node::Atom(a) => eval_to.ensures((&a,), Err(e)),
                            _ => false,
                        };
                assert((to as int) < graph.num_states);
                match plan.nodes@[k] {
                    Node::Atom(a) => {
                        assert(plan.nodes@[k] == Node::Atom(a));
                        assert(atom.ensures((to, &a), Err(e)));
                        assert(atom_error_witness(graph, plan, atom, e));
                    }
                    _ => {}
                }
            }
            return Err(ProductError::AtomError(e));
        }
    };
    let ghost prev_nodes = product.nodes@;
    let ghost prev_traces = product.witness_traces@;
    match product.discover::<E>(
        to,
        next_bits,
        Some(head),
        Ghost(graph),
        Ghost(initial@),
        eval_atom,
        Ghost(next_tr),
        Ghost(head as int),
    )? {
        Some(failure) => {
            proof {
                assert forall |shorter: Seq<u32>, r: int|
                    valid_prefix(graph, initial@, shorter)
                        && shorter.len() < failure.states@.len()
                        && 0 <= r < plan.roots@.len()
                    implies satisfies_at(
                        plan.nodes@,
                        plan.root_nodes@[r].0 as int,
                        shorter,
                        eval_atom@,
                        shorter.len() - 1,
                    )
                by {
                    assert(shorter.len() <= from_tr.len());
                    lemma_bounded_all_roots_hold(
                        product,
                        graph,
                        initial@,
                        eval_atom@,
                        head as int,
                        shorter,
                    );
                }
            }
            return Ok(Some(failure));
        }
        None => {
            proof {
                assert forall |k: int| 0 <= k < product.nodes@.len() implies
                    (#[trigger] product.witness_traces@[k]).len() <= from_tr.len() + 1
                by {
                    if k < prev_nodes.len() {
                        assert(product.witness_traces@[k] == prev_traces[k]);
                    } else {
                        assert(product.witness_traces@[k] == next_tr);
                    }
                }
            }
            Ok(None)
        }
    }
}

/// Expand a single product frontier node at index `head` in state-ID order
/// (`others[..at]`, then stutter `from`, then `others[at..]`), mirroring
/// the inner loop of `check` in `crates/spock_engine/src/past/product.rs`.
fn expand_product_node<'a, A, E, F: Fn(u32, &A) -> Result<bool, E>>(
    product: &mut Product<'a, A>,
    head: usize,
    graph: &Graph,
    initial: &[u32],
    plan: &'a MonitorPlan<A>,
    atom: &F,
    eval_atom: Ghost<spec_fn(A, u32) -> bool>,
) -> (res: Result<Option<Failure>, ProductError<E>>)
    requires
        (head as int) < old(product).nodes@.len(),
        graph.wf(),
        plan.wf(),
        old(product).plan == plan,
        old(product).inv(graph, initial@, eval_atom@),
        old(product).closed_up_to(head as int, graph, eval_atom@),
        forall |k: int| 0 <= k < initial@.len() ==> (initial@[k] as int) < graph.num_states,
        forall |k: int| 0 <= k < initial@.len() ==>
            initial_state_discovered(
                old(product).nodes@,
                old(product).witness_traces@,
                plan,
                eval_atom@,
                #[trigger] initial@[k],
            ),
        forall |k: int| 0 <= k < old(product).nodes@.len() ==>
            (#[trigger] old(product).witness_traces@[k]).len()
                <= old(product).witness_traces@[head as int].len() + 1,
        forall |st: u32, a: &A| atom.requires((st, a)),
        forall |st: u32, a: &A, r: Result<bool, E>|
            atom.ensures((st, a), r) ==> match r {
                Ok(v) => v == (eval_atom@)(*a, st),
                Err(_) => true,
            },
    ensures
        final(product).plan == plan,
        final(product).limit == old(product).limit,
        final(product).inv(graph, initial@, eval_atom@),
        match res {
            Ok(None) => {
                &&& (head as int) < final(product).nodes@.len()
                &&& final(product).closed_up_to(head as int + 1, graph, eval_atom@)
                &&& forall |k: int| 0 <= k < initial@.len() ==>
                    initial_state_discovered(
                        final(product).nodes@,
                        final(product).witness_traces@,
                        plan,
                        eval_atom@,
                        #[trigger] initial@[k],
                    )
                &&& forall |k: int| 0 <= k < final(product).nodes@.len() ==>
                    (#[trigger] final(product).witness_traces@[k]).len()
                        <= old(product).witness_traces@[head as int].len() + 1
                &&& final(product).witness_traces@[head as int]
                    == old(product).witness_traces@[head as int]
            }
            Ok(Some(failure)) => {
                &&& (failure.root as int) < plan.roots@.len()
                &&& valid_prefix(graph, initial@, failure.states@)
                &&& !satisfies_at(
                    plan.nodes@,
                    plan.root_nodes@[failure.root as int].0 as int,
                    failure.states@,
                    eval_atom@,
                    failure.states@.len() - 1,
                )
                &&& forall |shorter: Seq<u32>, r: int|
                    valid_prefix(graph, initial@, shorter)
                        && shorter.len() < failure.states@.len()
                        && 0 <= r < plan.roots@.len()
                    ==> satisfies_at(
                        plan.nodes@,
                        plan.root_nodes@[r].0 as int,
                        shorter,
                        eval_atom@,
                        shorter.len() - 1,
                    )
            }
            Err(ProductError::AtomError(e)) => atom_error_witness(graph, plan, atom, e),
            Err(ProductError::ProductLimitExceeded(lim)) => lim == old(product).limit,
            Err(ProductError::InitialOutOfBounds(_)) => false,
        },
{
    let from = product.nodes[head].0;
    let bits = bits_clone(&product.nodes[head].1);
    let ghost from_tr = product.witness_traces@[head as int];
    proof {
        product.lemma_inv_meta(graph, initial@, eval_atom@);
        product.lemma_inv_node(graph, initial@, eval_atom@, head as int);
    }

    // Partition point `at`: first index in `graph.adj[from]` with `adj[at] >= from`
    // (mirrors `others.partition_point(|to| to < from)` in `past/product.rs`).
    let deg = graph.adj[from as usize].len();
    let mut at: usize = 0;
    while at < deg && graph.adj[from as usize][at] < from
        invariant
            at <= deg,
            deg == graph.adj@[from as int]@.len(),
            (from as int) < graph.num_states,
            graph.wf(),
        decreases deg - at,
    {
        at = at + 1;
    }

    // Visit `others[0..at]`, then stutter `from`, then `others[at..deg]`.
    let mut step_idx: usize = 0;
    let mut stutter_done: bool = false;
    let mut edges_covered: usize = 0;
    let mut done: bool = false;
    while !done
        invariant
            head < product.nodes@.len(),
            (from as int) < graph.num_states,
            at <= deg,
            deg == graph.adj@[from as int]@.len(),
            edges_covered <= deg,
            !done ==> step_idx <= deg,
            !done ==> stutter_done == (step_idx > at),
            !done ==> edges_covered as int == (if step_idx <= at { step_idx as int } else { step_idx as int - 1 }),
            done ==> stutter_done && edges_covered == deg,
            graph.wf(),
            plan.wf(),
            product.plan == plan,
            product.limit == old(product).limit,
            product.inv(graph, initial@, eval_atom@),
            product.closed_up_to(head as int, graph, eval_atom@),
            from == product.nodes@[head as int].0,
            bits.words@ == product.nodes@[head as int].1.words@,
            from_tr == product.witness_traces@[head as int],
            forall |k: int| 0 <= k < initial@.len() ==> (initial@[k] as int) < graph.num_states,
            forall |k: int| 0 <= k < product.nodes@.len() ==>
                (#[trigger] product.witness_traces@[k]).len() <= from_tr.len() + 1,
            stutter_done ==> exists |k: int|
                0 <= k < product.nodes@.len()
                    && (#[trigger] product.nodes@[k]).0 == from
                    && product.witness_traces@[k].len() <= from_tr.len() + 1
                    && plan.bits_match_trace(
                        &product.nodes@[k].1,
                        from_tr.push(from),
                        eval_atom@,
                        from_tr.len() as int,
                    ),
            forall |j: int| 0 <= j < edges_covered ==> {
                let to = #[trigger] graph.adj@[from as int]@[j];
                exists |k: int|
                    0 <= k < product.nodes@.len()
                        && (#[trigger] product.nodes@[k]).0 == to
                        && product.witness_traces@[k].len() <= from_tr.len() + 1
                        && plan.bits_match_trace(
                            &product.nodes@[k].1,
                            from_tr.push(to),
                            eval_atom@,
                            from_tr.len() as int,
                        )
            },
            forall |k: int| 0 <= k < initial@.len() ==>
                initial_state_discovered(
                    product.nodes@,
                    product.witness_traces@,
                    plan,
                    eval_atom@,
                    #[trigger] initial@[k],
                ),
            forall |st: u32, a: &A| atom.requires((st, a)),
            forall |st: u32, a: &A, r: Result<bool, E>|
                atom.ensures((st, a), r) ==> match r {
                    Ok(v) => v == (eval_atom@)(*a, st),
                    Err(_) => true,
                },
        decreases if done { 0int } else { (deg - step_idx) as int + 1 },
    {
        let to: u32 = if step_idx < at {
            graph.adj[from as usize][step_idx]
        } else if step_idx == at {
            from
        } else {
            graph.adj[from as usize][step_idx - 1]
        };
        proof {
            if step_idx < at {
                assert(graph.adj@[from as int]@[step_idx as int] == to);
                assert(graph.adj@[from as int]@.contains(to));
            } else if step_idx > at {
                assert(graph.adj@[from as int]@[step_idx as int - 1] == to);
                assert(graph.adj@[from as int]@.contains(to));
            }
            assert(graph.is_edge(from, to));
        }
        let ghost prev_nodes = product.nodes@;
        let ghost prev_traces = product.witness_traces@;
        match expand_step(
            product,
            head,
            from,
            &bits,
            to,
            graph,
            initial,
            plan,
            atom,
            eval_atom,
        )? {
            Some(failure) => return Ok(Some(failure)),
            None => {}
        }
        proof {
            product.lemma_inv_meta(graph, initial@, eval_atom@);
            if stutter_done {
                let k_st = choose |k: int|
                    0 <= k < prev_nodes.len()
                        && (#[trigger] prev_nodes[k]).0 == from
                        && prev_traces[k].len() <= from_tr.len() + 1
                        && plan.bits_match_trace(
                            &prev_nodes[k].1,
                            from_tr.push(from),
                            eval_atom@,
                            from_tr.len() as int,
                        );
                assert(product.nodes@[k_st] == prev_nodes[k_st]);
                assert(product.witness_traces@[k_st] == prev_traces[k_st]);
            }
            let next_edge_count: int =
                if step_idx == at { edges_covered as int } else { edges_covered as int + 1 };
            assert forall |j: int| 0 <= j < next_edge_count implies {
                let t = #[trigger] graph.adj@[from as int]@[j];
                exists |k: int|
                    0 <= k < product.nodes@.len()
                        && (#[trigger] product.nodes@[k]).0 == t
                        && product.witness_traces@[k].len() <= from_tr.len() + 1
                        && plan.bits_match_trace(
                            &product.nodes@[k].1,
                            from_tr.push(t),
                            eval_atom@,
                            from_tr.len() as int,
                        )
            } by {
                if j < edges_covered {
                    let t = graph.adj@[from as int]@[j];
                    let k = choose |k: int|
                        0 <= k < prev_nodes.len()
                            && (#[trigger] prev_nodes[k]).0 == t
                            && prev_traces[k].len() <= from_tr.len() + 1
                            && plan.bits_match_trace(
                                &prev_nodes[k].1,
                                from_tr.push(t),
                                eval_atom@,
                                from_tr.len() as int,
                            );
                    assert(product.nodes@[k] == prev_nodes[k]);
                    assert(product.witness_traces@[k] == prev_traces[k]);
                }
            }
            assert forall |k: int| 0 <= k < initial@.len() implies
                initial_state_discovered(
                    product.nodes@,
                    product.witness_traces@,
                    plan,
                    eval_atom@,
                    #[trigger] initial@[k],
                )
            by {
                let s = initial@[k];
                assert(initial_state_discovered(prev_nodes, prev_traces, plan, eval_atom@, s));
                let idx = choose |idx: int|
                    0 <= idx < prev_nodes.len()
                        && (#[trigger] prev_nodes[idx]).0 == s
                        && prev_traces[idx].len() <= 1
                        && plan.bits_match_trace(&prev_nodes[idx].1, seq![s], eval_atom@, 0);
                assert(product.nodes@[idx] == prev_nodes[idx]);
                assert(product.witness_traces@[idx] == prev_traces[idx]);
            }
        }
        if step_idx == at {
            stutter_done = true;
        } else {
            edges_covered = edges_covered + 1;
        }
        if step_idx == deg {
            done = true;
        } else {
            step_idx = step_idx + 1;
        }
    }

    proof {
        assert forall |to: u32| #[trigger] graph.is_edge(from, to) implies exists |k: int|
            0 <= k < product.nodes@.len()
                && (#[trigger] product.nodes@[k]).0 == to
                && product.witness_traces@[k].len() <= from_tr.len() + 1
                && plan.bits_match_trace(
                    &product.nodes@[k].1,
                    from_tr.push(to),
                    eval_atom@,
                    from_tr.len() as int,
                )
        by {
            if from != to {
                assert(graph.adj@[from as int]@.contains(to));
                let j = choose |j: int|
                    0 <= j < graph.adj@[from as int]@.len()
                        && graph.adj@[from as int]@[j] == to;
                assert(0 <= j < deg);
            }
        }
        product.lemma_closed_advance(head as int, graph, eval_atom@);
    }
    Ok(None)
}

/// Check all designated `always(pure_past)` roots in a single product BFS
/// (mirrors `past::product::check` in `crates/spock_engine/src/past/product.rs`).
pub fn check<A, E, F>(
    graph: &Graph,
    initial: &[u32],
    plan: &MonitorPlan<A>,
    limit: usize,
    atom: &F,
    eval_atom: Ghost<spec_fn(A, u32) -> bool>,
) -> (res: Result<Option<Failure>, ProductError<E>>)
where
    F: Fn(u32, &A) -> Result<bool, E>,
    requires
        graph.wf(),
        plan.wf(),
        forall |st: u32, a: &A| atom.requires((st, a)),
        forall |st: u32, a: &A, r: Result<bool, E>|
            atom.ensures((st, a), r) ==> match r {
                Ok(v) => v == (eval_atom@)(*a, st),
                Err(_) => true,
            },
    ensures
        (res is Err && res->Err_0 is InitialOutOfBounds) <==>
            exists |k: int| 0 <= k < initial@.len() && (initial@[k] as int) >= graph.num_states,
        match res {
            // Counterexample soundness + shortest-prefix minimality.
            Ok(Some(failure)) => {
                &&& (failure.root as int) < plan.roots@.len()
                &&& valid_prefix(graph, initial@, failure.states@)
                &&& !satisfies_at(
                    plan.nodes@,
                    plan.root_nodes@[failure.root as int].0 as int,
                    failure.states@,
                    eval_atom@,
                    failure.states@.len() - 1,
                )
                &&& forall |shorter: Seq<u32>, r: int|
                    valid_prefix(graph, initial@, shorter)
                        && shorter.len() < failure.states@.len()
                        && 0 <= r < plan.roots@.len()
                    ==> satisfies_at(
                        plan.nodes@,
                        plan.root_nodes@[r].0 as int,
                        shorter,
                        eval_atom@,
                        shorter.len() - 1,
                    )
            }
            // Safety completeness (relative to the supplied `graph` and `initial`).
            Ok(None) => {
                forall |trace: Seq<u32>, r: int|
                    valid_prefix(graph, initial@, trace)
                        && 0 <= r < plan.roots@.len()
                    ==> satisfies_at(
                        plan.nodes@,
                        plan.root_nodes@[r].0 as int,
                        trace,
                        eval_atom@,
                        trace.len() - 1,
                    )
            }
            Err(ProductError::InitialOutOfBounds(bad)) => {
                &&& (bad as int) >= graph.num_states
                &&& exists |k: int| 0 <= k < initial@.len() && initial@[k] == bad
            }
            Err(ProductError::AtomError(e)) => {
                atom_error_witness(graph, plan, atom, e)
            }
            Err(ProductError::ProductLimitExceeded(lim)) => {
                lim == limit
            }
        },
{
    // Validate initial states are inside `graph`.
    let mut i: usize = 0;
    while i < initial.len()
        invariant
            i <= initial@.len(),
            forall |k: int| 0 <= k < i ==> (initial@[k] as int) < graph.num_states,
        decreases initial@.len() - i,
    {
        let st = initial[i];
        if (st as usize) >= graph.num_states {
            assert(initial@[i as int] == st);
            return Err(ProductError::InitialOutOfBounds(st));
        }
        i = i + 1;
    }

    let mut product = Product::new(plan, limit, Ghost(graph), Ghost(initial@), eval_atom);

    // Phase 1: discover all initial product states (depth 1).
    let mut init_idx: usize = 0;
    while init_idx < initial.len()
        invariant
            init_idx <= initial@.len(),
            graph.wf(),
            plan.wf(),
            product.plan == plan,
            product.limit == limit,
            product.inv(graph, initial@, eval_atom@),
            product.closed_up_to(0, graph, eval_atom@),
            forall |k: int| 0 <= k < initial@.len() ==> (initial@[k] as int) < graph.num_states,
            forall |k: int| 0 <= k < product.nodes@.len() ==>
                (#[trigger] product.witness_traces@[k]).len() == 1,
            forall |k: int| 0 <= k < init_idx ==>
                initial_state_discovered(
                    product.nodes@,
                    product.witness_traces@,
                    plan,
                    eval_atom@,
                    #[trigger] initial@[k],
                ),
            forall |st: u32, a: &A| atom.requires((st, a)),
            forall |st: u32, a: &A, r: Result<bool, E>|
                atom.ensures((st, a), r) ==> match r {
                    Ok(v) => v == (eval_atom@)(*a, st),
                    Err(_) => true,
                },
        decreases initial@.len() - init_idx,
    {
        let state = initial[init_idx];
        let ghost tr = seq![state];
        let eval_init = |a: &A| -> (r: Result<bool, E>)
            ensures
                r is Ok ==> r->Ok_0 == (eval_atom@)(*a, state),
                r is Err ==> atom.ensures((state, a), r),
        {
            atom(state, a)
        };
        let bits = match plan.initialize::<u32, E, _>(
            &eval_init,
            Ghost(tr),
            eval_atom,
        ) {
            Ok(b) => b,
            Err(e) => {
                proof {
                    let k = choose |k: int|
                        0 <= k < plan.nodes@.len()
                            && match #[trigger] plan.nodes@[k] {
                                Node::Atom(a) => eval_init.ensures((&a,), Err(e)),
                                _ => false,
                            };
                    assert((state as int) < graph.num_states);
                    match plan.nodes@[k] {
                        Node::Atom(a) => {
                            assert(plan.nodes@[k] == Node::Atom(a));
                            assert(atom.ensures((state, &a), Err(e)));
                            assert(atom_error_witness(graph, plan, atom, e));
                        }
                        _ => {}
                    }
                }
                return Err(ProductError::AtomError(e));
            }
        };
        assert(initial@[init_idx as int] == state);
        assert(initial@.contains(state));
        assert(valid_prefix(graph, initial@, tr));
        let ghost prev_nodes = product.nodes@;
        let ghost prev_traces = product.witness_traces@;
        match product.discover::<E>(
            state,
            bits,
            None,
            Ghost(graph),
            Ghost(initial@),
            eval_atom,
            Ghost(tr),
            Ghost(0int),
        )? {
            Some(failure) => return Ok(Some(failure)),
            None => {}
        }
        proof {
            product.lemma_inv_meta(graph, initial@, eval_atom@);
            assert forall |k: int| 0 <= k < product.nodes@.len() implies
                (#[trigger] product.witness_traces@[k]).len() == 1
            by {
                if k < prev_nodes.len() {
                    assert(product.witness_traces@[k] == prev_traces[k]);
                } else {
                    assert(product.witness_traces@[k] == tr);
                }
            }
            assert forall |k: int| 0 <= k < init_idx + 1 implies
                initial_state_discovered(
                    product.nodes@,
                    product.witness_traces@,
                    plan,
                    eval_atom@,
                    #[trigger] initial@[k],
                )
            by {
                if k < init_idx {
                    let s = initial@[k];
                    assert(initial_state_discovered(prev_nodes, prev_traces, plan, eval_atom@, s));
                    let idx = choose |idx: int|
                        0 <= idx < prev_nodes.len()
                            && (#[trigger] prev_nodes[idx]).0 == s
                            && prev_traces[idx].len() <= 1
                            && plan.bits_match_trace(&prev_nodes[idx].1, seq![s], eval_atom@, 0);
                    assert(product.nodes@[idx] == prev_nodes[idx]);
                    assert(product.witness_traces@[idx] == prev_traces[idx]);
                }
            }
        }
        init_idx = init_idx + 1;
    }

    // Phase 2: FIFO product BFS over `(from, bits)` with stutter inserted in
    // state-ID order (`others[..at]`, then `from`, then `others[at..]`),
    // matching `crates/spock_engine/src/past/product.rs`.
    let mut head: usize = 0;
    while head < product.nodes.len()
        invariant
            head <= product.nodes@.len(),
            graph.wf(),
            plan.wf(),
            product.plan == plan,
            product.limit == limit,
            product.inv(graph, initial@, eval_atom@),
            product.closed_up_to(head as int, graph, eval_atom@),
            forall |k: int| 0 <= k < initial@.len() ==> (initial@[k] as int) < graph.num_states,
            forall |k: int| 0 <= k < initial@.len() ==>
                initial_state_discovered(
                    product.nodes@,
                    product.witness_traces@,
                    plan,
                    eval_atom@,
                    #[trigger] initial@[k],
                ),
            // Every discovered node has depth at most `witness_traces[head].len() + 1`
            // (or `1` when `head == product.nodes@.len()`).
            head < product.nodes@.len() ==>
                forall |k: int| 0 <= k < product.nodes@.len() ==>
                    (#[trigger] product.witness_traces@[k]).len()
                        <= product.witness_traces@[head as int].len() + 1,
            forall |st: u32, a: &A| atom.requires((st, a)),
            forall |st: u32, a: &A, r: Result<bool, E>|
                atom.ensures((st, a), r) ==> match r {
                    Ok(v) => v == (eval_atom@)(*a, st),
                    Err(_) => true,
                },
        decreases limit - head,
    {
        match expand_product_node(
            &mut product,
            head,
            graph,
            initial,
            plan,
            atom,
            eval_atom,
        )? {
            Some(failure) => return Ok(Some(failure)),
            None => {}
        }

        proof {
            product.lemma_inv_meta(graph, initial@, eval_atom@);
            if head + 1 < product.nodes@.len() {
                product.lemma_inv_depth_mono(
                    graph,
                    initial@,
                    eval_atom@,
                    head as int,
                    head as int + 1,
                );
            }
        }

        head = head + 1;
    }

    proof {
        assert forall |trace: Seq<u32>, r: int|
            valid_prefix(graph, initial@, trace)
                && 0 <= r < plan.roots@.len()
            implies satisfies_at(
                plan.nodes@,
                plan.root_nodes@[r].0 as int,
                trace,
                eval_atom@,
                trace.len() - 1,
            )
        by {
            assert forall |s: u32| initial@.contains(s) implies exists |k: int|
                0 <= k < product.nodes@.len()
                    && (#[trigger] product.nodes@[k]).0 == s
                    && plan.bits_match_trace(&product.nodes@[k].1, seq![s], eval_atom@, 0)
            by {
                let idx = choose |idx: int| 0 <= idx < initial@.len() && initial@[idx] == s;
                assert(0 <= idx < initial@.len());
            }
            lemma_complete_search_implies_safety(&product, graph, initial@, eval_atom@, trace);
        }
    }

    Ok(None)
}

} // verus!

fn main() {}
