//! Verus verification of `crates/spock_engine/src/branch.rs` (CTL branching-time
//! model checker over progressing behaviors: `Check::ranks`, `Check::unary`,
//! `Check::truth`, `Check::shortest`, `Check::avoiding`, and `Check::decide`).
//!
//! Proves (with 0 `assume` / 0 `admit` / 0 `external_body`):
//! 1. **Exact EF & AF rank fixpoints (`Check::ranks`)**:
//!    - For `all == false` (EF / bounded `EF_<=k`): `ranks[s] != NEVER` iff `s`
//!      can reach `target`, and when finite `ranks[s]` is the exact shortest
//!      distance in edges (`< num_states`, never colliding with `NEVER = u32::MAX`).
//!    - For `all == true` (AF / bounded `AF_<=k`): `ranks[s] != NEVER` iff every
//!      progressing path from `s` inevitably hits `target`, and when finite
//!      `ranks[s]` is the exact minimum universal step bound (`< num_states`).
//! 2. **Full CTL semantics soundness & completeness (`Check::unary`, `Check::truth`)**:
//!    - Every `BranchFormula` (`State`, `Not`, `And`, `Or`, `Implies`, `Paths`)
//!      and every `BranchOp` (`PossiblyNext`, `Possibly`, `PossiblyFair`,
//!      `Inevitably`, `Always`, `PotentiallyAlways`) evaluates identically to
//!      direct path/fixpoint CTL semantics at every state.
//! 3. **Infallible shortest witness extraction (`Check::shortest`)**:
//!    - Never panics (`unreached()` on the missing-step arm), terminates in
//!      `ranks[s]` steps, and returns a valid path of exact minimum length
//!      from `s` to a `target` state.
//! 4. **Infallible AF counterexample extraction (`Check::avoiding`)**:
//!    - Never panics (`unreached()` on the missing-step arm), terminates in at
//!      most `num_states` steps, avoids `target` at every state, and ends in a
//!      verified deadlock (`End::Deadlock`), lasso cycle (`End::Cycle(to)`), or
//!      exact budget exhaustion (`End::Diagnostic` with `states.len() == k + 1`).
//! 5. **Top-level decision soundness & completeness (`Check::decide`)**:
//!    - Returns `Holds`/`Witness` iff every initial state satisfies the formula,
//!      produces a shortest witness for `Possibly`/`PossiblyFair`, a shortest
//!      counterexample for `Always(k)`, and a verified avoiding path for
//!      `Inevitably(k)`.
//! 6. **End-to-end CSR-to-CTL bridge (`Graph::from_csr`, `build_ctl_graphs`)**:
//!    - Composes directly with `formal/verus/live_graph.rs`: projects
//!      `live_graph::Graph::successors_vec(s)` (excluding stutter) into
//!      `branch_ctl::Graph::adj[s]` for both `Graph::new` and `Graph::reverse`,
//!      discharging `fwd.wf()` and `rev.is_reverse_of(&fwd)` inside Verus.

mod live_graph;

use vstd::prelude::*;

verus! {

/// Sentinel for unreachable / non-inevitable states (`crates/spock_engine/src/branch.rs:137`).
pub const NEVER: u32 = u32::MAX;

/// Directed state graph with duplicate-free adjacency lists (mirrors `crate::live::Graph`).
pub struct Graph {
    pub num_states: usize,
    pub adj: Vec<Vec<u32>>,
}

/// Sequence has no duplicate elements.
pub open spec fn no_dups<T>(s: Seq<T>) -> bool {
    forall |i: int, j: int| 0 <= i < j < s.len() ==> s[i] != s[j]
}

/// Ranks along the BFS queue are monotonically non-decreasing.
pub open spec fn ranks_mono(queue: Seq<u32>, ranks: Seq<u32>) -> bool {
    forall |p1: int, p2: int| 0 <= p1 <= p2 < queue.len() ==>
        ranks[(#[trigger] queue[p1]) as int] <= ranks[(#[trigger] queue[p2]) as int]
}

/// State `u` appears somewhere in `queue`.
pub open spec fn in_queue(queue: Seq<u32>, u: int) -> bool {
    exists |p: int| 0 <= p < queue.len() && (#[trigger] queue[p]) as int == u
}

impl Graph {
    pub open spec fn wf(&self) -> bool {
        &&& self.num_states < u32::MAX as usize
        &&& self.adj@.len() == self.num_states
        &&& forall |s: int| 0 <= s < self.num_states ==> {
            &&& no_dups((#[trigger] self.adj@[s])@)
            &&& forall |j: int| 0 <= j < self.adj@[s]@.len() ==> {
                &&& (#[trigger] self.adj@[s]@[j] as int) < self.num_states
                &&& self.adj@[s]@[j] as int != s
            }
        }
    }

    pub open spec fn has_edge(&self, from: int, to: int) -> bool {
        &&& 0 <= from < self.num_states
        &&& 0 <= to < self.num_states
        &&& exists |j: int| 0 <= j < self.adj@[from]@.len() && self.adj@[from]@[j] as int == to
    }

    pub open spec fn is_reverse_of(&self, fwd: &Graph) -> bool {
        &&& self.wf()
        &&& fwd.wf()
        &&& self.num_states == fwd.num_states
        &&& forall |s: int, t: int|
            0 <= s < fwd.num_states && 0 <= t < fwd.num_states ==>
                (#[trigger] self.has_edge(t, s) <==> fwd.has_edge(s, t))
    }

    /// Project a verified CSR `live_graph::Graph` (via `successors`, excluding stutter)
    /// into the adjacency-list `Graph` consumed by `Check`.
    pub fn from_csr(csr: &live_graph::Graph) -> (g: Graph)
        requires
            csr.wf(),
            csr.num_states() < u32::MAX as int,
        ensures
            g.wf(),
            g.num_states as int == csr.num_states(),
            forall |s: int| 0 <= s < g.num_states ==> (#[trigger] g.adj@[s])@ == csr.row(s),
            forall |s: int, t: int| 0 <= s < g.num_states && 0 <= t < g.num_states ==>
                (#[trigger] g.has_edge(s, t) <==> csr.has_edge(s, t)),
    {
        let n = csr.states();
        let mut adj: Vec<Vec<u32>> = Vec::new();
        let mut s: usize = 0;
        while s < n
            invariant
                csr.wf(),
                n as int == csr.num_states(),
                n < u32::MAX as usize,
                s <= n,
                adj@.len() == s,
                forall |u: int| 0 <= u < s ==> (#[trigger] adj@[u])@ == csr.row(u),
            decreases n - s,
        {
            let row = csr.successors_vec(s as u32);
            adj.push(row);
            s = s + 1;
        }
        let g = Graph { num_states: n, adj };
        proof {
            assert forall |u: int| 0 <= u < g.num_states implies {
                &&& no_dups((#[trigger] g.adj@[u])@)
                &&& forall |j: int| 0 <= j < g.adj@[u]@.len() ==> {
                    &&& (#[trigger] g.adj@[u]@[j] as int) < g.num_states
                    &&& g.adj@[u]@[j] as int != u
                }
            } by {
                let r = csr.row(u);
                assert(g.adj@[u]@ == r);
                assert(live_graph::strictly_increasing(r));
                assert forall |i: int, j: int| 0 <= i < j < r.len() implies r[i] != r[j] by {
                    assert(r[i] < r[j]);
                }
            }
            assert forall |u: int, t: int| 0 <= u < g.num_states && 0 <= t < g.num_states implies
                (#[trigger] g.has_edge(u, t) <==> csr.has_edge(u, t))
            by {
                assert(g.adj@[u]@ == csr.row(u));
            }
        }
        g
    }
}

/// End-to-end CSR construction + transpose discharging `branch_ctl`'s `fwd.wf()`
/// and `rev.is_reverse_of(&fwd)` preconditions inside Verus.
pub fn build_ctl_graphs(states: usize, steps: &Vec<(u32, u32)>) -> (pair: (Graph, Graph))
    requires
        states < u32::MAX as usize,
        live_graph::count_non_self(steps@, steps@.len() as int) <= u32::MAX as nat,
        forall |k: int| 0 <= k < steps@.len() && steps@[k].0 != steps@[k].1 ==> {
            &&& (steps@[k].0 as int) < states
            &&& (steps@[k].1 as int) < states
        },
    ensures
        pair.0.wf(),
        pair.1.is_reverse_of(&pair.0),
        pair.0.num_states == states,
        forall |s: int, t: int| 0 <= s < states && 0 <= t < states ==>
            (#[trigger] pair.0.has_edge(s, t) <==> live_graph::step_in_prefix(steps@, steps@.len() as int, s, t)),
{
    let csr = live_graph::Graph::new(states, steps);
    let csr_rev = csr.reverse();
    let fwd = Graph::from_csr(&csr);
    let rev = Graph::from_csr(&csr_rev);
    proof {
        assert forall |s: int, t: int| 0 <= s < fwd.num_states && 0 <= t < fwd.num_states implies
            (#[trigger] rev.has_edge(t, s) <==> fwd.has_edge(s, t))
        by {
            assert(rev.has_edge(t, s) <==> csr_rev.has_edge(t, s));
            assert(csr_rev.has_edge(t, s) <==> csr.has_edge(s, t));
            assert(fwd.has_edge(s, t) <==> csr.has_edge(s, t));
        }
        assert forall |s: int, t: int| 0 <= s < states && 0 <= t < states implies
            (#[trigger] fwd.has_edge(s, t) <==> live_graph::step_in_prefix(steps@, steps@.len() as int, s, t))
        by {
            assert(fwd.has_edge(s, t) <==> csr.has_edge(s, t));
        }
    }
    (fwd, rev)
}

/// Mirror of `spock_ir::BranchOp`.
#[derive(Copy, Clone)]
pub enum BranchOp {
    PossiblyNext,
    Possibly(Option<u32>),
    PossiblyFair(Option<u32>),
    Inevitably(Option<u32>),
    Always(Option<u32>),
    PotentiallyAlways,
}

/// Mirror of `spock_ir::BranchFormula`.
pub enum BranchFormula {
    State(u32),
    Not(Box<BranchFormula>),
    And(Box<BranchFormula>, Box<BranchFormula>),
    Or(Box<BranchFormula>, Box<BranchFormula>),
    Implies(Box<BranchFormula>, Box<BranchFormula>),
    Paths(BranchOp, Box<BranchFormula>),
}

/// Mirror of `branch::End`.
pub enum End {
    Diagnostic,
    Deadlock,
    Cycle(usize),
}

/// Mirror of `branch::Failure`.
pub struct Failure {
    pub states: Vec<u32>,
    pub end: End,
}

/// Mirror of `report::WitnessKind` for branching properties.
pub enum WitnessKind {
    Reachability,
    FairReachability,
}

/// Mirror of `branch::Decision`.
pub enum Decision {
    Holds,
    Witness { kind: WitnessKind, states: Vec<u32> },
    Fails(Failure),
}

/// Spec mirror of `branch::within`.
pub open spec fn within_spec(rank: u32, bound: Option<u32>) -> bool {
    rank != NEVER && match bound {
        None => true,
        Some(k) => rank <= k,
    }
}

/// Exec mirror of `branch::within`.
pub fn within(rank: u32, bound: Option<u32>) -> (res: bool)
    ensures
        res == within_spec(rank, bound),
{
    rank != NEVER && match bound {
        None => true,
        Some(k) => rank <= k,
    }
}

/// Valid non-empty path in `g`: every state is in bounds and every consecutive
/// pair `(path[i], path[i + 1])` is an edge in `g`.
pub open spec fn valid_path(g: &Graph, path: Seq<u32>) -> bool {
    &&& path.len() >= 1
    &&& forall |i: int| 0 <= i < path.len() ==> (path[i] as int) < g.num_states
    &&& forall |i: int| 0 <= i < path.len() - 1 ==>
        g.has_edge(#[trigger] path[i] as int, path[i + 1] as int)
}

/// Unified exact step-bounded reachability semantics over `g`:
/// - `all == false` (EF): `s` can reach `target` in `<= d` steps.
/// - `all == true`  (AF): every progressing path from `s` hits `target` in `<= d` steps.
pub open spec fn reaches_in(
    g: &Graph,
    target: Seq<bool>,
    all: bool,
    s: int,
    d: nat,
) -> bool
    decreases d,
{
    if !(0 <= s < g.num_states && target.len() == g.num_states) {
        false
    } else if target[s] {
        true
    } else if d == 0 {
        false
    } else if !all {
        exists |j: int|
            0 <= j < g.adj@[s]@.len()
                && reaches_in(g, target, false, (#[trigger] g.adj@[s]@[j]) as int, (d - 1) as nat)
    } else {
        g.adj@[s]@.len() > 0
            && forall |j: int|
                0 <= j < g.adj@[s]@.len() ==>
                    reaches_in(g, target, true, (#[trigger] g.adj@[s]@[j]) as int, (d - 1) as nat)
    }
}

/// Unbounded reachability / inevitability (`exists d: nat. reaches_in(g, target, all, s, d)`).
pub open spec fn reaches_any(g: &Graph, target: Seq<bool>, all: bool, s: int) -> bool {
    exists |d: nat| reaches_in(g, target, all, s, d)
}

/// Step-bounded or unbounded reachability matching `Option<u32>`.
pub open spec fn reaches_bound(
    g: &Graph,
    target: Seq<bool>,
    all: bool,
    s: int,
    bound: Option<u32>,
) -> bool {
    match bound {
        None => reaches_any(g, target, all, s),
        Some(k) => reaches_in(g, target, all, s, k as nat),
    }
}

/// Monotonicity of `reaches_in` in the step bound `d`.
proof fn lemma_reaches_in_mono(
    g: &Graph,
    target: Seq<bool>,
    all: bool,
    s: int,
    d1: nat,
    d2: nat,
)
    requires
        d1 <= d2,
        reaches_in(g, target, all, s, d1),
    ensures
        reaches_in(g, target, all, s, d2),
    decreases d1,
{
    if !target[s] && d1 > 0 {
        if !all {
            let j = choose |j: int|
                0 <= j < g.adj@[s]@.len()
                    && reaches_in(g, target, false, (#[trigger] g.adj@[s]@[j]) as int, (d1 - 1) as nat);
            lemma_reaches_in_mono(
                g,
                target,
                false,
                g.adj@[s]@[j] as int,
                (d1 - 1) as nat,
                (d2 - 1) as nat,
            );
            assert(reaches_in(g, target, false, g.adj@[s]@[j] as int, (d2 - 1) as nat));
        } else {
            assert forall |j: int| 0 <= j < g.adj@[s]@.len() implies
                reaches_in(g, target, true, (#[trigger] g.adj@[s]@[j]) as int, (d2 - 1) as nat)
            by {
                lemma_reaches_in_mono(
                    g,
                    target,
                    true,
                    g.adj@[s]@[j] as int,
                    (d1 - 1) as nat,
                    (d2 - 1) as nat,
                );
            }
        }
    }
}

/// For `all == false`, `reaches_in` is equivalent to the existence of a valid
/// path of length `<= d + 1` ending in `target`.
proof fn lemma_path_implies_reaches_in(g: &Graph, target: Seq<bool>, path: Seq<u32>)
    requires
        g.wf(),
        target.len() == g.num_states,
        valid_path(g, path),
        target[path.last() as int],
    ensures
        reaches_in(g, target, false, path[0] as int, (path.len() - 1) as nat),
    decreases path.len(),
{
    if path.len() > 1 {
        let tail = path.subrange(1, path.len() as int);
        assert(valid_path(g, tail));
        assert(tail.last() == path.last());
        lemma_path_implies_reaches_in(g, target, tail);
        let s = path[0] as int;
        let t = path[1] as int;
        assert(g.has_edge(s, t));
        let j = choose |j: int| 0 <= j < g.adj@[s]@.len() && g.adj@[s]@[j] as int == t;
        assert(reaches_in(g, target, false, g.adj@[s]@[j] as int, (path.len() - 2) as nat));
    }
}

/// Negated target sequence `!p[s]` for `Always` and `PotentiallyAlways`.
pub open spec fn invert_seq(p: Seq<bool>) -> Seq<bool> {
    Seq::new(p.len(), |s: int| !p[s])
}

/// Target intersected with `fair_states` when `op` is `PossiblyFair` and
/// `fair_states` is present.
pub open spec fn fair_target_seq(
    target: Seq<bool>,
    fair_states: Option<Seq<bool>>,
    is_fair_op: bool,
) -> Seq<bool> {
    if is_fair_op {
        match fair_states {
            Some(fair) => Seq::new(target.len(), |s: int| target[s] && fair[s]),
            None => target,
        }
    } else {
        target
    }
}

/// Direct CTL semantics of a `BranchFormula` at state `s`.
pub open spec fn branch_satisfies(
    g: &Graph,
    fair_states: Option<Seq<bool>>,
    formula: BranchFormula,
    eval_atom: spec_fn(u32, u32) -> bool,
    s: int,
) -> bool
    decreases formula, 0nat,
{
    if !(0 <= s < g.num_states) {
        false
    } else {
        match formula {
            BranchFormula::State(f) => eval_atom(f, s as u32),
            BranchFormula::Not(p) => !branch_satisfies(g, fair_states, *p, eval_atom, s),
            BranchFormula::And(p, q) => {
                branch_satisfies(g, fair_states, *p, eval_atom, s)
                    && branch_satisfies(g, fair_states, *q, eval_atom, s)
            }
            BranchFormula::Or(p, q) => {
                branch_satisfies(g, fair_states, *p, eval_atom, s)
                    || branch_satisfies(g, fair_states, *q, eval_atom, s)
            }
            BranchFormula::Implies(p, q) => {
                !branch_satisfies(g, fair_states, *p, eval_atom, s)
                    || branch_satisfies(g, fair_states, *q, eval_atom, s)
            }
            BranchFormula::Paths(op, p) => {
                unary_satisfies(
                    g,
                    fair_states,
                    op,
                    branch_truth_seq(g, fair_states, *p, eval_atom),
                    s,
                )
            }
        }
    }
}

/// Truth-table sequence for `formula` over all states `0..g.num_states`.
pub open spec fn branch_truth_seq(
    g: &Graph,
    fair_states: Option<Seq<bool>>,
    formula: BranchFormula,
    eval_atom: spec_fn(u32, u32) -> bool,
) -> Seq<bool>
    decreases formula, 1nat,
{
    Seq::new(g.num_states as nat, |u: int|
        branch_satisfies(g, fair_states, formula, eval_atom, u)
    )
}

/// Whether atom function ID `f` occurs anywhere as a leaf in `formula`.
pub open spec fn formula_uses_atom(formula: BranchFormula, f: u32) -> bool
    decreases formula,
{
    match formula {
        BranchFormula::State(id) => id == f,
        BranchFormula::Not(p) | BranchFormula::Paths(_, p) => formula_uses_atom(*p, f),
        BranchFormula::And(p, q)
        | BranchFormula::Or(p, q)
        | BranchFormula::Implies(p, q) => {
            formula_uses_atom(*p, f) || formula_uses_atom(*q, f)
        }
    }
}

/// Full operator-specific counterexample contract for `Check::failure` and `Check::decide`.
pub open spec fn failure_valid(
    g: &Graph,
    fair_states: Option<Seq<bool>>,
    formula: BranchFormula,
    eval_atom: spec_fn(u32, u32) -> bool,
    initial: Seq<u32>,
    f: Failure,
) -> bool {
    &&& valid_path(g, f.states@)
    &&& exists |i: int| 0 <= i < initial.len()
        && initial[i] == f.states@[0]
        && !branch_satisfies(g, fair_states, formula, eval_atom, initial[i] as int)
    &&& match formula {
        BranchFormula::Paths(BranchOp::Always(k), p) => {
            let bad = invert_seq(branch_truth_seq(g, fair_states, *p, eval_atom));
            &&& f.end == End::Diagnostic
            &&& bad[f.states@.last() as int]
            &&& forall |i: int| 0 <= i < f.states@.len() - 1 ==> !bad[f.states@[i] as int]
            &&& (k is Some ==> f.states@.len() - 1 <= k.unwrap() as nat)
            &&& forall |m: int, d: nat|
                0 <= m < initial.len() && d < f.states@.len() - 1 ==>
                    !reaches_in(g, bad, false, initial[m] as int, d)
        }
        BranchFormula::Paths(BranchOp::Inevitably(k), p) => {
            let p_seq = branch_truth_seq(g, fair_states, *p, eval_atom);
            &&& forall |i: int| 0 <= i < f.states@.len() ==> !p_seq[f.states@[i] as int]
            &&& match f.end {
                End::Cycle(to) => (to as int) < f.states@.len()
                    && g.has_edge(f.states@.last() as int, f.states@[to as int] as int),
                End::Deadlock => g.adj@[f.states@.last() as int]@.len() == 0,
                End::Diagnostic => k is Some
                    && f.states@.len() == (k.unwrap() as nat) + 1,
            }
        }
        _ => {
            &&& f.end == End::Diagnostic
            &&& f.states@.len() == 1
        }
    }
}

/// Full witness contract for `Check::decide` on `Possibly(k)` and `PossiblyFair(k)`.
pub open spec fn witness_valid(
    g: &Graph,
    fair_states: Option<Seq<bool>>,
    formula: BranchFormula,
    eval_atom: spec_fn(u32, u32) -> bool,
    initial: Seq<u32>,
    kind: WitnessKind,
    states: Seq<u32>,
) -> bool {
    match formula {
        BranchFormula::Paths(op, p)
            if matches!(op, BranchOp::Possibly(_) | BranchOp::PossiblyFair(_)) =>
        {
            let k = match op {
                BranchOp::Possibly(k) | BranchOp::PossiblyFair(k) => k,
                _ => None,
            };
            let eff = fair_target_seq(
                branch_truth_seq(g, fair_states, *p, eval_atom),
                fair_states,
                matches!(op, BranchOp::PossiblyFair(_)),
            );
            &&& initial.len() > 0
            &&& kind == if matches!(op, BranchOp::PossiblyFair(_)) {
                WitnessKind::FairReachability
            } else {
                WitnessKind::Reachability
            }
            &&& valid_path(g, states)
            &&& exists |i: int| 0 <= i < initial.len() && initial[i] == states[0]
            &&& eff[states.last() as int]
            &&& forall |i: int| 0 <= i < states.len() - 1 ==> !eff[states[i] as int]
            &&& (k is Some ==> states.len() - 1 <= k.unwrap() as nat)
            &&& forall |m: int, d: nat|
                0 <= m < initial.len() && d < states.len() - 1 ==>
                    !reaches_in(g, eff, false, initial[m] as int, d)
        }
        _ => false,
    }
}

/// Direct CTL semantics of a unary path operator applied to state predicate `p`.
pub open spec fn unary_satisfies(
    g: &Graph,
    fair_states: Option<Seq<bool>>,
    op: BranchOp,
    p: Seq<bool>,
    s: int,
) -> bool {
    match op {
        BranchOp::PossiblyNext => {
            exists |j: int| 0 <= j < g.adj@[s]@.len() && p[(#[trigger] g.adj@[s]@[j]) as int]
        }
        BranchOp::Possibly(k) => reaches_bound(g, p, false, s, k),
        BranchOp::PossiblyFair(k) => {
            let eff = fair_target_seq(p, fair_states, true);
            reaches_bound(g, eff, false, s, k)
        }
        BranchOp::Inevitably(k) => reaches_bound(g, p, true, s, k),
        BranchOp::Always(k) => !reaches_bound(g, invert_seq(p), false, s, k),
        BranchOp::PotentiallyAlways => !reaches_any(g, invert_seq(p), true, s),
    }
}

/// Unfolding helper: `branch_satisfies` on `Paths(op, p)` equals `unary_satisfies` on any
/// sequence extensionally equal to the truth table of `p`.
proof fn lemma_branch_satisfies_paths(
    g: &Graph,
    fair_states: Option<Seq<bool>>,
    op: BranchOp,
    p: Box<BranchFormula>,
    eval_atom: spec_fn(u32, u32) -> bool,
    p_seq: Seq<bool>,
    s: int,
)
    requires
        g.wf(),
        0 <= s < g.num_states,
        p_seq.len() == g.num_states,
        forall |u: int| 0 <= u < g.num_states ==>
            p_seq[u] == branch_satisfies(g, fair_states, *p, eval_atom, u),
    ensures
        branch_satisfies(g, fair_states, BranchFormula::Paths(op, p), eval_atom, s)
            == unary_satisfies(g, fair_states, op, p_seq, s),
{
    assert(branch_truth_seq(g, fair_states, *p, eval_atom) =~= p_seq);
}

/// Exact postcondition characterising the output `ranks` of `Check::ranks(target, all)`.
pub open spec fn ranks_exact(
    g: &Graph,
    target: Seq<bool>,
    all: bool,
    ranks: Seq<u32>,
) -> bool {
    &&& ranks.len() == g.num_states
    &&& forall |s: int| 0 <= s < g.num_states ==> {
        &&& (ranks[s] != NEVER ==> (ranks[s] as int) < g.num_states)
        &&& (ranks[s] != NEVER ==> reaches_in(g, target, all, s, ranks[s] as nat))
        &&& (ranks[s] == 0 <==> target[s])
        &&& (forall |d: nat|
            #[trigger] reaches_in(g, target, all, s, d) ==>
                ranks[s] != NEVER && (ranks[s] as nat) <= d)
        // Step witness for `shortest` (EF):
        &&& (!all && ranks[s] != NEVER && ranks[s] > 0 ==>
            exists |j: int|
                0 <= j < g.adj@[s]@.len()
                    && ranks[(#[trigger] g.adj@[s]@[j]) as int] == ranks[s] - 1)
        // Universal closure for `avoiding` (AF):
        // if every successor has finite rank, then `s` has finite rank.
        &&& (all && !target[s] && g.adj@[s]@.len() > 0 ==>
            ((forall |j: int| 0 <= j < g.adj@[s]@.len() ==>
                    ranks[(#[trigger] g.adj@[s]@[j]) as int] != NEVER)
                ==> ranks[s] != NEVER))
    }
}

/// For `all == true`, if `s` is non-target with successors and every successor has
/// `ranks[t] <= b`, then `ranks[s] <= b + 1`.
proof fn lemma_ranks_af_step(
    g: &Graph,
    target: Seq<bool>,
    ranks: Seq<u32>,
    s: int,
    b: nat,
)
    requires
        g.wf(),
        target.len() == g.num_states,
        ranks_exact(g, target, true, ranks),
        0 <= s < g.num_states,
        !target[s],
        g.adj@[s]@.len() > 0,
        forall |j: int| 0 <= j < g.adj@[s]@.len() ==> {
            let t = (#[trigger] g.adj@[s]@[j]) as int;
            ranks[t] != NEVER && (ranks[t] as nat) <= b
        },
    ensures
        ranks[s] != NEVER && (ranks[s] as nat) <= b + 1,
{
    assert forall |j: int| 0 <= j < g.adj@[s]@.len() implies
        reaches_in(g, target, true, (#[trigger] g.adj@[s]@[j]) as int, b)
    by {
        let t = g.adj@[s]@[j] as int;
        lemma_reaches_in_mono(g, target, true, t, ranks[t] as nat, b);
    }
    assert(reaches_in(g, target, true, s, b + 1));
}

/// Corollary: `within_spec(ranks[s], bound) <==> reaches_bound(g, target, all, s, bound)`.
proof fn lemma_ranks_within_iff_reaches(
    g: &Graph,
    target: Seq<bool>,
    all: bool,
    ranks: Seq<u32>,
    s: int,
    bound: Option<u32>,
)
    requires
        g.wf(),
        target.len() == g.num_states,
        ranks_exact(g, target, all, ranks),
        0 <= s < g.num_states,
    ensures
        within_spec(ranks[s], bound) <==> reaches_bound(g, target, all, s, bound),
{
    match bound {
        None => {
            if ranks[s] != NEVER {
                assert(reaches_in(g, target, all, s, ranks[s] as nat));
            }
            if reaches_any(g, target, all, s) {
                let d = choose |d: nat| reaches_in(g, target, all, s, d);
                assert(reaches_in(g, target, all, s, d));
                assert(ranks[s] != NEVER);
            }
        }
        Some(k) => {
            if within_spec(ranks[s], Some(k)) {
                lemma_reaches_in_mono(g, target, all, s, ranks[s] as nat, k as nat);
            }
            if reaches_in(g, target, all, s, k as nat) {
                assert(ranks[s] != NEVER && ranks[s] <= k);
            }
        }
    }
}

/// Set of elements present in `q[0..limit]`.
pub open spec fn seq_prefix_set(q: Seq<u32>, limit: int) -> Set<int>
    decreases limit,
{
    if limit <= 0 {
        Set::empty()
    } else {
        seq_prefix_set(q, limit - 1).insert(q[limit - 1] as int)
    }
}

proof fn lemma_seq_prefix_set_contains(q: Seq<u32>, limit: int, x: int)
    requires
        0 <= limit <= q.len(),
    ensures
        seq_prefix_set(q, limit).contains(x) <==>
            exists |p: int| 0 <= p < limit && q[p] as int == x,
    decreases limit,
{
    if limit > 0 {
        lemma_seq_prefix_set_contains(q, limit - 1, x);
        if seq_prefix_set(q, limit).contains(x) {
            if q[limit - 1] as int == x {
                assert(0 <= limit - 1 < limit && q[limit - 1] as int == x);
            } else {
                let p = choose |p: int| 0 <= p < limit - 1 && q[p] as int == x;
                assert(0 <= p < limit && q[p] as int == x);
            }
        }
        if exists |p: int| 0 <= p < limit && q[p] as int == x {
            let p = choose |p: int| 0 <= p < limit && q[p] as int == x;
            if p < limit - 1 {
                assert(seq_prefix_set(q, limit - 1).contains(x));
            }
        }
    }
}

proof fn lemma_seq_prefix_set_prefix_eq(q1: Seq<u32>, q2: Seq<u32>, limit: int)
    requires
        0 <= limit <= q1.len(),
        limit <= q2.len(),
        forall |p: int| 0 <= p < limit ==> q1[p] == q2[p],
    ensures
        seq_prefix_set(q1, limit) =~= seq_prefix_set(q2, limit),
    decreases limit,
{
    if limit > 0 {
        lemma_seq_prefix_set_prefix_eq(q1, q2, limit - 1);
    }
}

pub open spec fn int_range_set(n: int) -> Set<int>
    decreases n,
{
    if n <= 0 {
        Set::empty()
    } else {
        int_range_set(n - 1).insert(n - 1)
    }
}

proof fn lemma_int_range_set_props(n: int)
    requires
        n >= 0,
    ensures
        int_range_set(n).len() == n as nat,
        forall |x: int| int_range_set(n).contains(x) <==> 0 <= x < n,
    decreases n,
{
    if n > 0 {
        lemma_int_range_set_props(n - 1);
    }
}

/// Count of elements in `succs[0..n]` that are NOT in `popped`.
pub open spec fn count_unpopped(succs: Seq<u32>, popped: Set<int>, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        count_unpopped(succs, popped, n - 1)
            + if popped.contains(succs[n - 1] as int) { 0nat } else { 1nat }
    }
}

proof fn lemma_count_unpopped_zero_iff(succs: Seq<u32>, popped: Set<int>, n: int)
    requires
        0 <= n <= succs.len(),
    ensures
        count_unpopped(succs, popped, n) == 0 <==>
            forall |j: int| 0 <= j < n ==> popped.contains((#[trigger] succs[j]) as int),
    decreases n,
{
    if n > 0 {
        lemma_count_unpopped_zero_iff(succs, popped, n - 1);
    }
}

proof fn lemma_count_unpopped_insert_absent(
    succs: Seq<u32>,
    popped: Set<int>,
    t: int,
    n: int,
)
    requires
        0 <= n <= succs.len(),
        forall |j: int| 0 <= j < n ==> succs[j] as int != t,
    ensures
        count_unpopped(succs, popped.insert(t), n) == count_unpopped(succs, popped, n),
    decreases n,
{
    if n > 0 {
        lemma_count_unpopped_insert_absent(succs, popped, t, n - 1);
    }
}

proof fn lemma_count_unpopped_insert_present(
    succs: Seq<u32>,
    popped: Set<int>,
    t: int,
    n: int,
)
    requires
        0 <= n <= succs.len(),
        no_dups(succs),
        !popped.contains(t),
        exists |j: int| 0 <= j < n && succs[j] as int == t,
    ensures
        count_unpopped(succs, popped, n) >= 1,
        count_unpopped(succs, popped.insert(t), n) + 1 == count_unpopped(succs, popped, n),
    decreases n,
{
    if succs[n - 1] as int == t {
        assert forall |j: int| 0 <= j < n - 1 implies succs[j] as int != t by {
            assert(succs[j] != succs[n - 1]);
        }
        lemma_count_unpopped_insert_absent(succs, popped, t, n - 1);
    } else {
        let j = choose |j: int| 0 <= j < n && succs[j] as int == t;
        assert(j < n - 1);
        lemma_count_unpopped_insert_present(succs, popped, t, n - 1);
    }
}

proof fn lemma_count_unpopped_empty(succs: Seq<u32>, n: int)
    requires
        0 <= n <= succs.len(),
    ensures
        count_unpopped(succs, Set::empty(), n) == n as nat,
    decreases n,
{
    if n > 0 {
        lemma_count_unpopped_empty(succs, n - 1);
    }
}

/// Mirror of `branch::Check`.
pub struct Check<'a> {
    pub next: &'a Graph,
    pub prev: Graph,
    pub fair_states: Option<Vec<bool>>,
}

impl<'a> Check<'a> {
    pub open spec fn wf(&self) -> bool {
        &&& self.next.wf()
        &&& self.prev.is_reverse_of(self.next)
        &&& match self.fair_states {
            None => true,
            Some(f) => f@.len() == self.next.num_states,
        }
    }

    pub open spec fn fair_seq(&self) -> Option<Seq<bool>> {
        match self.fair_states {
            None => None,
            Some(f) => Some(f@),
        }
    }

    /// Mirror of `Check::with_fair_cycles`.
    pub fn with_fair_cycles(mut self, seeds: &Vec<bool>) -> (out: Self)
        requires
            self.wf(),
            seeds@.len() == self.next.num_states,
        ensures
            out.wf(),
            out.next == self.next,
            out.fair_states is Some,
            forall |s: int| 0 <= s < self.next.num_states ==>
                (out.fair_states.unwrap()@[s] <==> reaches_any(self.next, seeds@, false, s)),
    {
        let r = self.ranks(seeds, false);
        let mut fair: Vec<bool> = Vec::new();
        let mut s: usize = 0;
        while s < r.len()
            invariant
                self.wf(),
                seeds@.len() == self.next.num_states,
                ranks_exact(self.next, seeds@, false, r@),
                s <= r@.len(),
                fair@.len() == s,
                forall |u: int| 0 <= u < s ==>
                    (fair@[u] <==> reaches_any(self.next, seeds@, false, u)),
            decreases r@.len() - s,
        {
            proof {
                lemma_ranks_within_iff_reaches(self.next, seeds@, false, r@, s as int, None);
            }
            fair.push(r[s] != NEVER);
            s = s + 1;
        }
        self.fair_states = Some(fair);
        self
    }

    /// Mirror of `Check::reach_ranks`.
    fn reach_ranks(&self, target: &Vec<bool>, is_fair_op: bool) -> (ranks: Vec<u32>)
        requires
            self.wf(),
            target@.len() == self.next.num_states,
        ensures
            ranks_exact(
                self.next,
                fair_target_seq(target@, self.fair_seq(), is_fair_op),
                false,
                ranks@,
            ),
    {
        let mut eff: Vec<bool> = Vec::new();
        let mut s: usize = 0;
        while s < target.len()
            invariant
                self.wf(),
                target@.len() == self.next.num_states,
                s <= target@.len(),
                eff@.len() == s,
                forall |u: int| 0 <= u < s ==>
                    eff@[u] == fair_target_seq(target@, self.fair_seq(), is_fair_op)[u],
            decreases target@.len() - s,
        {
            let b = if is_fair_op {
                match &self.fair_states {
                    Some(fair) => target[s] && fair[s],
                    None => target[s],
                }
            } else {
                target[s]
            };
            eff.push(b);
            s = s + 1;
        }
        proof {
            assert(eff@ =~= fair_target_seq(target@, self.fair_seq(), is_fair_op));
        }
        self.ranks(&eff, false)
    }

    /// Mirror of `Check::ranks`: backward BFS (EF when `all == false`) or
    /// layered universal admission (AF when `all == true`).
    #[verifier::rlimit(40)]
    pub fn ranks(&self, target: &Vec<bool>, all: bool) -> (ranks: Vec<u32>)
        requires
            self.wf(),
            target@.len() == self.next.num_states,
        ensures
            ranks_exact(self.next, target@, all, ranks@),
    {
        hide(reaches_in);
        hide(count_unpopped);
        hide(seq_prefix_set);
        hide(no_dups);
        hide(ranks_mono);
        hide(in_queue);
        let n = target.len();
        let mut ranks: Vec<u32> = Vec::new();
        let mut queue: Vec<u32> = Vec::new();
        let mut s: usize = 0;
        proof {
            assert(no_dups(queue@)) by { reveal(no_dups); }
        }
        while s < n
            invariant
                self.wf(),
                n == self.next.num_states,
                target@.len() == n,
                s <= n,
                ranks@.len() == s,
                queue@.len() <= s,
                no_dups(queue@),
                forall |p: int| 0 <= p < queue@.len() ==> (queue@[p] as int) < s,
                forall |u: int| 0 <= u < s ==> {
                    &&& (ranks@[u] == 0 <==> target@[u])
                    &&& (ranks@[u] == NEVER <==> !target@[u])
                    &&& (ranks@[u] != NEVER <==> in_queue(queue@, u))
                },
            decreases n - s,
        {
            if target[s] {
                let ghost old_q = queue@;
                ranks.push(0);
                queue.push(s as u32);
                proof {
                    assert(queue@[queue@.len() - 1] as int == s);
                    assert(no_dups(queue@)) by {
                        reveal(no_dups);
                    }
                    assert forall |u: int| 0 <= u <= s implies
                        (ranks@[u] != NEVER <==> in_queue(queue@, u))
                    by {
                        reveal(in_queue);
                        if u == s as int {
                            assert(queue@[queue@.len() - 1] as int == s);
                        } else if ranks@[u] != NEVER {
                            let p = choose |p: int| 0 <= p < old_q.len() && old_q[p] as int == u;
                            assert(queue@[p] == old_q[p]);
                        } else if in_queue(queue@, u) {
                            let p = choose |p: int| 0 <= p < queue@.len() && queue@[p] as int == u;
                            assert(p < old_q.len());
                            assert(old_q[p] as int == u);
                        }
                    }
                }
            } else {
                ranks.push(NEVER);
                proof {
                    assert(!in_queue(queue@, s as int)) by {
                        reveal(in_queue);
                    }
                }
            }
            s = s + 1;
        }

        let mut left: Vec<usize> = Vec::new();
        if all {
            let mut u: usize = 0;
            while u < n
                invariant
                    self.wf(),
                    n == self.next.num_states,
                    u <= n,
                    left@.len() == u,
                    forall |x: int| 0 <= x < u ==>
                        left@[x] as nat == count_unpopped(
                            self.next.adj@[x]@,
                            Set::empty(),
                            self.next.adj@[x]@.len() as int,
                        ),
                decreases n - u,
            {
                proof {
                    lemma_count_unpopped_empty(
                        self.next.adj@[u as int]@,
                        self.next.adj@[u as int]@.len() as int,
                    );
                }
                left.push(self.next.adj[u].len());
                u = u + 1;
            }
        }

        proof {
            assert(seq_prefix_set(queue@, 0) =~= Set::<int>::empty()) by {
                reveal(seq_prefix_set);
            }
            assert forall |p: int| 0 <= p < queue@.len() implies
                ranks@[queue@[p] as int] == 0
            by {
                reveal(in_queue);
                let u = queue@[p] as int;
                assert(in_queue(queue@, u));
                assert(ranks@[u] != NEVER);
                assert(ranks@[u] == 0);
            }
            assert(ranks_mono(queue@, ranks@)) by {
                reveal(ranks_mono);
            }
            assert forall |u: int| 0 <= u < n && ranks@[u] != NEVER implies
                reaches_in(self.next, target@, all, u, ranks@[u] as nat)
            by {
                reveal_with_fuel(reaches_in, 2);
                assert(target@[u]);
                assert(ranks@[u] == 0);
            }
            assert forall |u: int|
                0 <= u < n && !target@[u] && self.next.adj@[u]@.len() > 0
                implies !(forall |j: int| 0 <= j < self.next.adj@[u]@.len() ==>
                    seq_prefix_set(queue@, 0).contains((#[trigger] self.next.adj@[u]@[j]) as int))
            by {
                assert(!seq_prefix_set(queue@, 0).contains(self.next.adj@[u]@[0] as int));
            }
        }

        let mut head: usize = 0;
        while head < queue.len()
            invariant
                self.wf(),
                n == self.next.num_states,
                target@.len() == n,
                ranks@.len() == n,
                all ==> left@.len() == n,
                head <= queue@.len(),
                queue@.len() <= n,
                no_dups(queue@),
                // Every queue entry is a valid admitted state with monotone rank <= position.
                forall |p: int| 0 <= p < queue@.len() ==> {
                    let u = (#[trigger] queue@[p]) as int;
                    &&& 0 <= u < n
                    &&& ranks@[u] != NEVER
                    &&& (ranks@[u] as int) <= p
                },
                ranks_mono(queue@, ranks@),
                head < queue@.len() ==> forall |p: int| 0 <= p < queue@.len() ==>
                    ranks@[queue@[p] as int] <= ranks@[queue@[head as int] as int] + 1,
                // Exact membership between `ranks != NEVER` and `queue`.
                forall |u: int| 0 <= u < n ==> (
                    ranks@[u] != NEVER <==> in_queue(queue@, u)
                ),
                // Rank-0 iff target, and soundness of every admitted state.
                forall |u: int| 0 <= u < n ==> {
                    &&& (ranks@[u] == 0 <==> target@[u])
                    &&& (ranks@[u] != NEVER ==> reaches_in(self.next, target@, all, u, ranks@[u] as nat))
                    &&& (!all && ranks@[u] != NEVER && ranks@[u] > 0 ==>
                        exists |j: int|
                            0 <= j < self.next.adj@[u]@.len()
                                && ranks[(#[trigger] self.next.adj@[u]@[j]) as int] == ranks@[u] - 1)
                },
                // EF closure for already-popped states.
                !all ==> forall |p: int, u: int|
                    0 <= p < head && 0 <= u < n && #[trigger] self.next.has_edge(u, queue@[p] as int) ==>
                        ranks@[u] != NEVER && ranks@[u] <= ranks@[queue@[p] as int] + 1,
                // AF `left` count invariant and closure for already-popped states.
                all ==> forall |u: int| 0 <= u < n && ranks@[u] == NEVER ==>
                    left@[u] as nat == count_unpopped(
                        self.next.adj@[u]@,
                        seq_prefix_set(queue@, head as int),
                        self.next.adj@[u]@.len() as int,
                    ),
                // AF closure & rank upper bound: whenever all successors of a non-target `u`
                // are popped in `queue[0..head]`, `u` is admitted with rank <= some successor's rank + 1.
                all ==> forall |u: int|
                    0 <= u < n
                        && !target@[u]
                        && self.next.adj@[u]@.len() > 0
                        && (forall |j: int| 0 <= j < self.next.adj@[u]@.len() ==>
                            seq_prefix_set(queue@, head as int).contains(
                                (#[trigger] self.next.adj@[u]@[j]) as int
                            ))
                    ==> (ranks@[u] != NEVER && exists |j: int|
                        0 <= j < self.next.adj@[u]@.len()
                            && ranks@[u] <= ranks@[(#[trigger] self.next.adj@[u]@[j]) as int] + 1),
            decreases n - head,
        {
            let t = queue[head];
            let t_rank = ranks[t as usize];
            let ghost old_popped = seq_prefix_set(queue@, head as int);
            let ghost new_popped = old_popped.insert(t as int);
            proof {
                lemma_seq_prefix_set_contains(queue@, head as int, t as int);
                assert(!old_popped.contains(t as int)) by {
                    reveal(no_dups);
                    if old_popped.contains(t as int) {
                        let p = choose |p: int| 0 <= p < head && queue@[p] as int == t as int;
                        assert(queue@[p] != queue@[head as int]);
                    }
                }
                assert(seq_prefix_set(queue@, head as int + 1) =~= new_popped) by {
                    reveal(seq_prefix_set);
                }
            }

            let preds = &self.prev.adj[t as usize];
            let mut k: usize = 0;
            while k < preds.len()
                invariant
                    self.wf(),
                    n == self.next.num_states,
                    target@.len() == n,
                    ranks@.len() == n,
                    all ==> left@.len() == n,
                    head < queue@.len(),
                    queue@.len() <= n,
                    no_dups(queue@),
                    queue@[head as int] == t,
                    ranks@[t as int] == t_rank,
                    t_rank != NEVER,
                    (t_rank as int) <= head,
                    old_popped == seq_prefix_set(queue@, head as int),
                    !old_popped.contains(t as int),
                    new_popped == old_popped.insert(t as int),
                    preds@ == self.prev.adj@[t as int]@,
                    k <= preds@.len(),
                    forall |p: int| 0 <= p < queue@.len() ==> {
                        let u = (#[trigger] queue@[p]) as int;
                        &&& 0 <= u < n
                        &&& ranks@[u] != NEVER
                        &&& (ranks@[u] as int) <= p
                    },
                    ranks_mono(queue@, ranks@),
                    forall |p: int| 0 <= p < queue@.len() ==>
                        ranks@[queue@[p] as int] <= t_rank + 1,
                    forall |u: int| 0 <= u < n ==> (
                        ranks@[u] != NEVER <==> in_queue(queue@, u)
                    ),
                    forall |u: int| 0 <= u < n ==> {
                        &&& (ranks@[u] == 0 <==> target@[u])
                        &&& (ranks@[u] != NEVER ==> reaches_in(self.next, target@, all, u, ranks@[u] as nat))
                        &&& (!all && ranks@[u] != NEVER && ranks@[u] > 0 ==>
                            exists |j: int|
                                0 <= j < self.next.adj@[u]@.len()
                                    && ranks[(#[trigger] self.next.adj@[u]@[j]) as int] == ranks@[u] - 1)
                    },
                    !all ==> forall |p: int, u: int|
                        0 <= p < head && 0 <= u < n && #[trigger] self.next.has_edge(u, queue@[p] as int) ==>
                            ranks@[u] != NEVER && ranks@[u] <= ranks@[queue@[p] as int] + 1,
                    !all ==> forall |j: int| 0 <= j < k ==> {
                        let u = (#[trigger] preds@[j]) as int;
                        ranks@[u] != NEVER && ranks@[u] <= t_rank + 1
                    },
                    all ==> forall |u: int| 0 <= u < n && ranks@[u] == NEVER ==> (
                        if exists |j: int| 0 <= j < k && (#[trigger] preds@[j]) as int == u {
                            left@[u] as nat == count_unpopped(
                                self.next.adj@[u]@,
                                new_popped,
                                self.next.adj@[u]@.len() as int,
                            )
                        } else {
                            left@[u] as nat == count_unpopped(
                                self.next.adj@[u]@,
                                old_popped,
                                self.next.adj@[u]@.len() as int,
                            )
                        }
                    ),
                    all ==> forall |u: int|
                        0 <= u < n
                            && !target@[u]
                            && self.next.adj@[u]@.len() > 0
                            && (forall |j: int| 0 <= j < self.next.adj@[u]@.len() ==>
                                old_popped.contains((#[trigger] self.next.adj@[u]@[j]) as int))
                        ==> (ranks@[u] != NEVER && exists |j: int|
                            0 <= j < self.next.adj@[u]@.len()
                                && ranks@[u] <= ranks@[(#[trigger] self.next.adj@[u]@[j]) as int] + 1),
                    // For visited predecessors `preds[0..k]`, if all successors are in `new_popped`,
                    // they are already admitted with rank <= t_rank + 1.
                    all ==> forall |j: int| 0 <= j < k ==> {
                        let u = (#[trigger] preds@[j]) as int;
                        (forall |m: int| 0 <= m < self.next.adj@[u]@.len() ==>
                            new_popped.contains((#[trigger] self.next.adj@[u]@[m]) as int))
                        ==> (ranks@[u] != NEVER && ranks@[u] <= t_rank + 1)
                    },
                decreases preds@.len() - k,
            {
                let u = preds[k];
                let i = u as usize;
                proof {
                    assert(self.prev.has_edge(t as int, i as int)) by {
                        assert(preds@[k as int] as int == i as int);
                    }
                    assert(self.next.has_edge(i as int, t as int));
                }
                if ranks[i] == NEVER {
                    let mut admit = true;
                    if all {
                        proof {
                            assert(!(exists |j: int| 0 <= j < k && preds@[j] as int == i as int)) by {
                                reveal(no_dups);
                                if exists |j: int| 0 <= j < k && preds@[j] as int == i as int {
                                    let j = choose |j: int| 0 <= j < k && preds@[j] as int == i as int;
                                    assert(preds@[j] != preds@[k as int]);
                                }
                            }
                            lemma_count_unpopped_insert_present(
                                self.next.adj@[i as int]@,
                                old_popped,
                                t as int,
                                self.next.adj@[i as int]@.len() as int,
                            );
                        }
                        let new_left = left[i] - 1;
                        left.set(i, new_left);
                        if new_left > 0 {
                            admit = false;
                            proof {
                                lemma_count_unpopped_zero_iff(
                                    self.next.adj@[i as int]@,
                                    new_popped,
                                    self.next.adj@[i as int]@.len() as int,
                                );
                            }
                        } else {
                            proof {
                                lemma_count_unpopped_zero_iff(
                                    self.next.adj@[i as int]@,
                                    new_popped,
                                    self.next.adj@[i as int]@.len() as int,
                                );
                            }
                        }
                    }
                    if admit {
                        let new_rank = t_rank + 1;
                        proof {
                            // `queue.len() < n` because `i < n` has `ranks[i] == NEVER` and
                            // `queue` is an injection into `{0..n} \ {i}`.
                            lemma_pigeonhole_room(queue@, n as int, i as int);
                            if !all {
                                assert(reaches_in(self.next, target@, false, i as int, new_rank as nat)) by {
                                    reveal_with_fuel(reaches_in, 2);
                                    let j = choose |j: int|
                                        0 <= j < self.next.adj@[i as int]@.len()
                                            && self.next.adj@[i as int]@[j] as int == t as int;
                                    assert(reaches_in(
                                        self.next,
                                        target@,
                                        false,
                                        self.next.adj@[i as int]@[j] as int,
                                        t_rank as nat,
                                    ));
                                }
                            } else {
                                assert(reaches_in(self.next, target@, true, i as int, new_rank as nat)) by {
                                    reveal_with_fuel(reaches_in, 2);
                                    assert forall |j: int| 0 <= j < self.next.adj@[i as int]@.len() implies
                                        reaches_in(
                                            self.next,
                                            target@,
                                            true,
                                            (#[trigger] self.next.adj@[i as int]@[j]) as int,
                                            t_rank as nat,
                                        )
                                    by {
                                        reveal(ranks_mono);
                                        let v = self.next.adj@[i as int]@[j] as int;
                                        assert(new_popped.contains(v));
                                        assert(seq_prefix_set(queue@, head as int + 1) =~= new_popped) by {
                                        reveal(seq_prefix_set);
                                    }
                                        lemma_seq_prefix_set_contains(queue@, head as int + 1, v);
                                        let p = choose |p: int| 0 <= p < head + 1 && queue@[p] as int == v;
                                        assert(ranks@[v] <= t_rank);
                                        lemma_reaches_in_mono(
                                            self.next,
                                            target@,
                                            true,
                                            v,
                                            ranks@[v] as nat,
                                            t_rank as nat,
                                        );
                                    }
                                }
                            }
                        }
                        let ghost old_q = queue@;
                        let ghost old_ranks = ranks@;
                        ranks.set(i, new_rank);
                        queue.push(u);
                        proof {
                            assert(seq_prefix_set(queue@, head as int) =~= old_popped) by {
                                lemma_seq_prefix_set_prefix_eq(old_q, queue@, head as int);
                            }
                            assert(no_dups(queue@)) by {
                                reveal(no_dups);
                                assert forall |p1: int, p2: int|
                                    0 <= p1 < p2 < queue@.len() implies queue@[p1] != queue@[p2]
                                by {
                                    if p2 == old_q.len() {
                                        assert(old_ranks[old_q[p1] as int] != NEVER);
                                        assert(old_ranks[i as int] == NEVER);
                                    }
                                }
                            }
                            assert forall |p: int| 0 <= p < queue@.len() implies {
                                let w = (#[trigger] queue@[p]) as int;
                                &&& 0 <= w < n
                                &&& ranks@[w] != NEVER
                                &&& (ranks@[w] as int) <= p
                                &&& ranks@[w] <= t_rank + 1
                            } by {
                                if p == old_q.len() {
                                    assert(queue@[p] == u);
                                    assert((t_rank as int) <= head < old_q.len());
                                } else {
                                    assert(queue@[p] == old_q[p]);
                                    assert(old_q[p] as int != i as int);
                                }
                            }
                            assert(ranks_mono(queue@, ranks@)) by {
                                reveal(ranks_mono);
                                assert forall |p1: int, p2: int|
                                    0 <= p1 <= p2 < queue@.len()
                                    implies ranks@[queue@[p1] as int] <= ranks@[queue@[p2] as int]
                                by {
                                    if p2 == old_q.len() {
                                        if p1 < old_q.len() {
                                            assert(queue@[p1] == old_q[p1]);
                                            assert(old_q[p1] as int != i as int);
                                            assert(old_ranks[old_q[p1] as int] <= t_rank + 1);
                                        }
                                    } else {
                                        assert(queue@[p1] == old_q[p1]);
                                        assert(queue@[p2] == old_q[p2]);
                                        assert(old_q[p1] as int != i as int);
                                        assert(old_q[p2] as int != i as int);
                                    }
                                }
                            }
                            assert forall |w: int| 0 <= w < n implies
                                (ranks@[w] != NEVER <==> in_queue(queue@, w))
                            by {
                                reveal(in_queue);
                                if w == i as int {
                                    assert(queue@[queue@.len() - 1] as int == i as int);
                                } else if ranks@[w] != NEVER {
                                    let p = choose |p: int| 0 <= p < old_q.len() && old_q[p] as int == w;
                                    assert(queue@[p] == old_q[p]);
                                } else if in_queue(queue@, w) {
                                    let p = choose |p: int| 0 <= p < queue@.len() && queue@[p] as int == w;
                                    assert(p < old_q.len());
                                    assert(old_q[p] as int == w);
                                }
                            }
                            assert forall |w: int| 0 <= w < n && !all && ranks@[w] != NEVER && ranks@[w] > 0 implies
                                exists |j: int|
                                    0 <= j < self.next.adj@[w]@.len()
                                        && ranks@[(#[trigger] self.next.adj@[w]@[j]) as int] == ranks@[w] - 1
                            by {
                                if w == i as int {
                                    let j = choose |j: int|
                                        0 <= j < self.next.adj@[i as int]@.len()
                                            && self.next.adj@[i as int]@[j] as int == t as int;
                                    assert(t as int != i as int);
                                    assert(ranks@[self.next.adj@[i as int]@[j] as int] == t_rank);
                                } else {
                                    let j = choose |j: int|
                                        0 <= j < self.next.adj@[w]@.len()
                                            && old_ranks[(#[trigger] self.next.adj@[w]@[j]) as int] == old_ranks[w] - 1;
                                    assert(self.next.adj@[w]@[j] as int != i as int);
                                }
                            }
                            if all {
                                assert forall |w: int|
                                    0 <= w < n
                                        && !target@[w]
                                        && self.next.adj@[w]@.len() > 0
                                        && (forall |j: int| 0 <= j < self.next.adj@[w]@.len() ==>
                                            old_popped.contains((#[trigger] self.next.adj@[w]@[j]) as int))
                                    implies (ranks@[w] != NEVER && exists |j: int|
                                        0 <= j < self.next.adj@[w]@.len()
                                            && ranks@[w] <= ranks@[(#[trigger] self.next.adj@[w]@[j]) as int] + 1)
                                by {
                                    assert(old_ranks[w] != NEVER);
                                    assert(w != i as int);
                                    let j = choose |j: int|
                                        0 <= j < self.next.adj@[w]@.len()
                                            && old_ranks[w] <= old_ranks[(#[trigger] self.next.adj@[w]@[j]) as int] + 1;
                                    let v = self.next.adj@[w]@[j] as int;
                                    assert(old_popped.contains(v));
                                    lemma_seq_prefix_set_contains(old_q, head as int, v);
                                    assert(old_ranks[v] != NEVER);
                                    assert(v != i as int);
                                    assert(ranks@[w] <= ranks@[v] + 1);
                                }
                            }
                        }
                    }
                } else {
                    proof {
                        reveal(in_queue);
                        // `u` was already admitted before `t` was processed, so `ranks[u] <= t_rank + 1`.
                        let p = choose |p: int| 0 <= p < queue@.len() && queue@[p] as int == i as int;
                        assert(ranks@[i as int] <= t_rank + 1);
                    }
                }
                proof {
                    if all {
                        assert forall |w: int| 0 <= w < n && ranks@[w] == NEVER implies (
                            if exists |j: int| 0 <= j < k + 1 && (#[trigger] preds@[j]) as int == w {
                                left@[w] as nat == count_unpopped(
                                    self.next.adj@[w]@,
                                    new_popped,
                                    self.next.adj@[w]@.len() as int,
                                )
                            } else {
                                left@[w] as nat == count_unpopped(
                                    self.next.adj@[w]@,
                                    old_popped,
                                    self.next.adj@[w]@.len() as int,
                                )
                            }
                        ) by {
                            if w == i as int {
                                assert(0 <= k < k + 1 && preds@[k as int] as int == w);
                            } else {
                                assert(
                                    (exists |j: int| 0 <= j < k + 1 && (#[trigger] preds@[j]) as int == w)
                                        <==> (exists |j: int| 0 <= j < k && (#[trigger] preds@[j]) as int == w)
                                ) by {
                                    if exists |j: int| 0 <= j < k + 1 && (#[trigger] preds@[j]) as int == w {
                                        let j = choose |j: int| 0 <= j < k + 1 && preds@[j] as int == w;
                                        assert(j < k);
                                    }
                                }
                            }
                        }
                    }
                }
                k = k + 1;
            }

            proof {
                assert(seq_prefix_set(queue@, head as int + 1) =~= new_popped) by {
                    reveal(seq_prefix_set);
                }
                if head + 1 < queue.len() {
                    assert(t_rank <= ranks@[queue@[head as int + 1] as int]) by {
                        reveal(ranks_mono);
                    }
                }
                // Establish `left` and closure invariants for `head + 1` (`new_popped`).
                if all {
                    assert forall |u: int| 0 <= u < n && ranks@[u] == NEVER implies
                        left@[u] as nat == count_unpopped(
                            self.next.adj@[u]@,
                            new_popped,
                            self.next.adj@[u]@.len() as int,
                        )
                    by {
                        if !(exists |j: int| 0 <= j < preds@.len() && preds@[j] as int == u) {
                            assert(!self.prev.has_edge(t as int, u));
                            assert(!self.next.has_edge(u, t as int));
                            assert forall |m: int| 0 <= m < self.next.adj@[u]@.len() implies
                                self.next.adj@[u]@[m] as int != t as int
                            by {
                                if self.next.adj@[u]@[m] as int == t as int {
                                    assert(self.next.has_edge(u, t as int));
                                }
                            }
                            lemma_count_unpopped_insert_absent(
                                self.next.adj@[u]@,
                                old_popped,
                                t as int,
                                self.next.adj@[u]@.len() as int,
                            );
                        }
                    }
                    assert forall |u: int|
                        0 <= u < n
                            && !target@[u]
                            && self.next.adj@[u]@.len() > 0
                            && (forall |j: int| 0 <= j < self.next.adj@[u]@.len() ==>
                                new_popped.contains((#[trigger] self.next.adj@[u]@[j]) as int))
                        implies (ranks@[u] != NEVER && exists |j: int|
                            0 <= j < self.next.adj@[u]@.len()
                                && ranks@[u] <= ranks@[(#[trigger] self.next.adj@[u]@[j]) as int] + 1)
                    by {
                        if self.next.has_edge(u, t as int) {
                            assert(self.prev.has_edge(t as int, u));
                            let j = choose |j: int| 0 <= j < preds@.len() && preds@[j] as int == u;
                            assert(ranks@[u] != NEVER && ranks@[u] <= t_rank + 1);
                            let m = choose |m: int|
                                0 <= m < self.next.adj@[u]@.len() && self.next.adj@[u]@[m] as int == t as int;
                            assert(ranks@[u] <= ranks@[self.next.adj@[u]@[m] as int] + 1);
                        } else {
                            assert forall |j: int| 0 <= j < self.next.adj@[u]@.len() implies
                                old_popped.contains((#[trigger] self.next.adj@[u]@[j]) as int)
                            by {
                                let v = self.next.adj@[u]@[j] as int;
                                assert(v != t as int);
                            }
                        }
                    }
                } else {
                    assert forall |p: int, u: int|
                        0 <= p < head + 1 && 0 <= u < n && #[trigger] self.next.has_edge(u, queue@[p] as int)
                        implies ranks@[u] != NEVER && ranks@[u] <= ranks@[queue@[p] as int] + 1
                    by {
                        if p == head as int {
                            assert(self.prev.has_edge(t as int, u));
                            let j = choose |j: int| 0 <= j < preds@.len() && preds@[j] as int == u;
                            assert(ranks@[u] != NEVER && ranks@[u] <= t_rank + 1);
                        }
                    }
                }
            }
            head = head + 1;
        }

        proof {
            // At termination `head == queue.len()`, so `seq_prefix_set(queue@, head)` is
            // the exact set of admitted states (`ranks[v] != NEVER`).
            let popped = seq_prefix_set(queue@, head as int);
            assert forall |v: int| 0 <= v < n implies (popped.contains(v) <==> ranks@[v] != NEVER) by {
                lemma_seq_prefix_set_contains(queue@, head as int, v);
                if popped.contains(v) {
                    let p = choose |p: int| 0 <= p < head && queue@[p] as int == v;
                    assert(ranks@[v] != NEVER);
                }
                if ranks@[v] != NEVER {
                    reveal(in_queue);
                    let p = choose |p: int| 0 <= p < queue@.len() && queue@[p] as int == v;
                    assert(0 <= p < head && queue@[p] as int == v);
                    assert(popped.contains(v));
                }
            }
            // Bound every finite rank strictly below `n`.
            assert forall |s: int| 0 <= s < n && ranks@[s] != NEVER implies (ranks@[s] as int) < n by {
                reveal(in_queue);
                let p = choose |p: int| 0 <= p < queue@.len() && queue@[p] as int == s;
                assert((ranks@[s] as int) <= p < queue@.len() <= n);
            }
            // Prove exact minimality & completeness by induction on `d`.
            assert forall |s: int, d: nat|
                0 <= s < n && #[trigger] reaches_in(self.next, target@, all, s, d)
                implies ranks@[s] != NEVER && (ranks@[s] as nat) <= d
            by {
                lemma_ranks_complete(self.next, target@, all, ranks@, queue@, s, d);
            }
        }
        ranks
    }

    /// Mirror of `Check::unary`: evaluates a unary CTL path operator on a state-predicate table.
    pub fn unary(&self, op: BranchOp, mut p: Vec<bool>) -> (out: Vec<bool>)
        requires
            self.wf(),
            p@.len() == self.next.num_states,
        ensures
            out@.len() == self.next.num_states,
            forall |s: int| 0 <= s < self.next.num_states ==>
                out@[s] == unary_satisfies(self.next, self.fair_seq(), op, p@, s),
    {
        let n = p.len();
        let ghost orig_p = p@;
        match op {
            BranchOp::PossiblyNext => {
                let mut out: Vec<bool> = Vec::new();
                let mut s: usize = 0;
                while s < n
                    invariant
                        self.wf(),
                        n == self.next.num_states,
                        p@.len() == n,
                        p@ == orig_p,
                        s <= n,
                        out@.len() == s,
                        forall |u: int| 0 <= u < s ==>
                            out@[u] == unary_satisfies(
                                self.next,
                                self.fair_seq(),
                                BranchOp::PossiblyNext,
                                orig_p,
                                u,
                            ),
                    decreases n - s,
                {
                    let succs = &self.next.adj[s];
                    let mut found = false;
                    let mut j: usize = 0;
                    while j < succs.len()
                        invariant
                            self.wf(),
                            n == self.next.num_states,
                            p@.len() == n,
                            p@ == orig_p,
                            s < n,
                            succs@ == self.next.adj@[s as int]@,
                            j <= succs@.len(),
                            found <==> exists |m: int|
                                0 <= m < j && orig_p[(#[trigger] succs@[m]) as int],
                        decreases succs@.len() - j,
                    {
                        let t = succs[j];
                        if p[t as usize] {
                            found = true;
                            proof {
                                assert(0 <= j < j + 1 && orig_p[succs@[j as int] as int]);
                            }
                        }
                        j = j + 1;
                    }
                    out.push(found);
                    s = s + 1;
                }
                out
            }
            BranchOp::Possibly(k) | BranchOp::PossiblyFair(k) => {
                let ranks = self.reach_ranks(&p, matches!(op, BranchOp::PossiblyFair(_)));
                let mut out: Vec<bool> = Vec::new();
                let mut s: usize = 0;
                let ghost eff = fair_target_seq(
                    orig_p,
                    self.fair_seq(),
                    matches!(op, BranchOp::PossiblyFair(_)),
                );
                while s < n
                    invariant
                        self.wf(),
                        n == self.next.num_states,
                        orig_p.len() == n,
                        op == BranchOp::Possibly(k) || op == BranchOp::PossiblyFair(k),
                        eff == fair_target_seq(
                            orig_p,
                            self.fair_seq(),
                            matches!(op, BranchOp::PossiblyFair(_)),
                        ),
                        ranks_exact(self.next, eff, false, ranks@),
                        s <= n,
                        out@.len() == s,
                        forall |u: int| 0 <= u < s ==>
                            out@[u] == unary_satisfies(
                                self.next,
                                self.fair_seq(),
                                op,
                                orig_p,
                                u,
                            ),
                    decreases n - s,
                {
                    proof {
                        if op == BranchOp::Possibly(k) {
                            assert(eff =~= orig_p);
                        }
                        lemma_ranks_within_iff_reaches(self.next, eff, false, ranks@, s as int, k);
                    }
                    out.push(within(ranks[s], k));
                    s = s + 1;
                }
                out
            }
            BranchOp::Inevitably(k) => {
                let ranks = self.ranks(&p, true);
                let mut out: Vec<bool> = Vec::new();
                let mut s: usize = 0;
                while s < n
                    invariant
                        self.wf(),
                        n == self.next.num_states,
                        orig_p.len() == n,
                        op == BranchOp::Inevitably(k),
                        ranks_exact(self.next, orig_p, true, ranks@),
                        s <= n,
                        out@.len() == s,
                        forall |u: int| 0 <= u < s ==>
                            out@[u] == unary_satisfies(
                                self.next,
                                self.fair_seq(),
                                op,
                                orig_p,
                                u,
                            ),
                    decreases n - s,
                {
                    proof {
                        lemma_ranks_within_iff_reaches(self.next, orig_p, true, ranks@, s as int, k);
                    }
                    out.push(within(ranks[s], k));
                    s = s + 1;
                }
                out
            }
            BranchOp::Always(k) => {
                let mut bad: Vec<bool> = Vec::new();
                let mut i: usize = 0;
                while i < n
                    invariant
                        n == self.next.num_states,
                        p@ == orig_p,
                        orig_p.len() == n,
                        i <= n,
                        bad@.len() == i,
                        forall |u: int| 0 <= u < i ==> bad@[u] == !orig_p[u],
                    decreases n - i,
                {
                    bad.push(!p[i]);
                    i = i + 1;
                }
                proof {
                    assert(bad@ =~= invert_seq(orig_p));
                }
                let ranks = self.ranks(&bad, false);
                let mut out: Vec<bool> = Vec::new();
                let mut s: usize = 0;
                while s < n
                    invariant
                        self.wf(),
                        n == self.next.num_states,
                        orig_p.len() == n,
                        op == BranchOp::Always(k),
                        bad@ =~= invert_seq(orig_p),
                        ranks_exact(self.next, bad@, false, ranks@),
                        s <= n,
                        out@.len() == s,
                        forall |u: int| 0 <= u < s ==>
                            out@[u] == unary_satisfies(
                                self.next,
                                self.fair_seq(),
                                op,
                                orig_p,
                                u,
                            ),
                    decreases n - s,
                {
                    proof {
                        lemma_ranks_within_iff_reaches(self.next, bad@, false, ranks@, s as int, k);
                    }
                    out.push(!within(ranks[s], k));
                    s = s + 1;
                }
                out
            }
            BranchOp::PotentiallyAlways => {
                let mut bad: Vec<bool> = Vec::new();
                let mut i: usize = 0;
                while i < n
                    invariant
                        n == self.next.num_states,
                        p@ == orig_p,
                        orig_p.len() == n,
                        i <= n,
                        bad@.len() == i,
                        forall |u: int| 0 <= u < i ==> bad@[u] == !orig_p[u],
                    decreases n - i,
                {
                    bad.push(!p[i]);
                    i = i + 1;
                }
                proof {
                    assert(bad@ =~= invert_seq(orig_p));
                }
                let ranks = self.ranks(&bad, true);
                let mut out: Vec<bool> = Vec::new();
                let mut s: usize = 0;
                while s < n
                    invariant
                        self.wf(),
                        n == self.next.num_states,
                        orig_p.len() == n,
                        op == BranchOp::PotentiallyAlways,
                        bad@ =~= invert_seq(orig_p),
                        ranks_exact(self.next, bad@, true, ranks@),
                        s <= n,
                        out@.len() == s,
                        forall |u: int| 0 <= u < s ==>
                            out@[u] == unary_satisfies(
                                self.next,
                                self.fair_seq(),
                                op,
                                orig_p,
                                u,
                            ),
                    decreases n - s,
                {
                    proof {
                        lemma_ranks_within_iff_reaches(self.next, bad@, true, ranks@, s as int, None);
                    }
                    out.push(ranks[s] == NEVER);
                    s = s + 1;
                }
                out
            }
        }
    }

    /// Mirror of `Check::truth`: bottom-up CTL satisfaction table for every state `0..num_states`.
    pub fn truth<F: Fn(u32, u32) -> bool>(
        &self,
        formula: &BranchFormula,
        eval_atom: Ghost<spec_fn(u32, u32) -> bool>,
        atom: &F,
    ) -> (out: Vec<bool>)
        requires
            self.wf(),
            forall |f: u32, s: u32|
                formula_uses_atom(*formula, f) && (s as int) < self.next.num_states ==>
                    atom.requires((f, s)),
            forall |f: u32, s: u32, r: bool|
                formula_uses_atom(*formula, f) && (s as int) < self.next.num_states
                    && atom.ensures((f, s), r) ==> r == eval_atom@(f, s),
        ensures
            out@.len() == self.next.num_states,
            forall |s: int| 0 <= s < self.next.num_states ==>
                out@[s] == branch_satisfies(self.next, self.fair_seq(), *formula, eval_atom@, s),
        decreases formula,
    {
        let n = self.next.num_states;
        match formula {
            BranchFormula::State(f) => {
                let mut out: Vec<bool> = Vec::new();
                let mut s: usize = 0;
                while s < n
                    invariant
                        self.wf(),
                        n == self.next.num_states,
                        s <= n,
                        out@.len() == s,
                        forall |ss: u32| (ss as int) < self.next.num_states ==> atom.requires((*f, ss)),
                        forall |ss: u32, r: bool|
                            (ss as int) < self.next.num_states && atom.ensures((*f, ss), r) ==>
                                r == eval_atom@(*f, ss),
                        forall |u: int| 0 <= u < s ==> out@[u] == eval_atom@(*f, u as u32),
                    decreases n - s,
                {
                    let val = atom(*f, s as u32);
                    out.push(val);
                    s = s + 1;
                }
                out
            }
            BranchFormula::Not(p) => {
                let sub = self.truth(p, eval_atom, atom);
                let mut out: Vec<bool> = Vec::new();
                let mut s: usize = 0;
                while s < n
                    invariant
                        self.wf(),
                        n == self.next.num_states,
                        sub@.len() == n,
                        forall |u: int| 0 <= u < n ==>
                            sub@[u] == branch_satisfies(
                                self.next,
                                self.fair_seq(),
                                **p,
                                eval_atom@,
                                u,
                            ),
                        s <= n,
                        out@.len() == s,
                        forall |u: int| 0 <= u < s ==>
                            out@[u] == !branch_satisfies(
                                self.next,
                                self.fair_seq(),
                                **p,
                                eval_atom@,
                                u,
                            ),
                    decreases n - s,
                {
                    out.push(!sub[s]);
                    s = s + 1;
                }
                out
            }
            BranchFormula::Paths(op, p) => {
                let sub = self.truth(p, eval_atom, atom);
                let ghost p_seq = Seq::new(self.next.num_states as nat, |u: int|
                    branch_satisfies(self.next, self.fair_seq(), **p, eval_atom@, u)
                );
                proof {
                    assert(sub@ =~= p_seq);
                }
                let out = self.unary(*op, sub);
                proof {
                    assert forall |s: int| 0 <= s < self.next.num_states implies
                        out@[s] == branch_satisfies(
                            self.next,
                            self.fair_seq(),
                            *formula,
                            eval_atom@,
                            s,
                        )
                    by {
                        lemma_branch_satisfies_paths(
                            self.next,
                            self.fair_seq(),
                            *op,
                            *p,
                            eval_atom@,
                            sub@,
                            s,
                        );
                    }
                }
                out
            }
            BranchFormula::And(p, q) => {
                let lp = self.truth(p, eval_atom, atom);
                let rq = self.truth(q, eval_atom, atom);
                let mut out: Vec<bool> = Vec::new();
                let mut s: usize = 0;
                while s < n
                    invariant
                        self.wf(),
                        n == self.next.num_states,
                        lp@.len() == n,
                        rq@.len() == n,
                        forall |u: int| 0 <= u < n ==>
                            lp@[u] == branch_satisfies(self.next, self.fair_seq(), **p, eval_atom@, u),
                        forall |u: int| 0 <= u < n ==>
                            rq@[u] == branch_satisfies(self.next, self.fair_seq(), **q, eval_atom@, u),
                        s <= n,
                        out@.len() == s,
                        forall |u: int| 0 <= u < s ==>
                            out@[u] == (
                                branch_satisfies(self.next, self.fair_seq(), **p, eval_atom@, u)
                                    && branch_satisfies(self.next, self.fair_seq(), **q, eval_atom@, u)
                            ),
                    decreases n - s,
                {
                    out.push(lp[s] && rq[s]);
                    s = s + 1;
                }
                out
            }
            BranchFormula::Or(p, q) => {
                let lp = self.truth(p, eval_atom, atom);
                let rq = self.truth(q, eval_atom, atom);
                let mut out: Vec<bool> = Vec::new();
                let mut s: usize = 0;
                while s < n
                    invariant
                        self.wf(),
                        n == self.next.num_states,
                        lp@.len() == n,
                        rq@.len() == n,
                        forall |u: int| 0 <= u < n ==>
                            lp@[u] == branch_satisfies(self.next, self.fair_seq(), **p, eval_atom@, u),
                        forall |u: int| 0 <= u < n ==>
                            rq@[u] == branch_satisfies(self.next, self.fair_seq(), **q, eval_atom@, u),
                        s <= n,
                        out@.len() == s,
                        forall |u: int| 0 <= u < s ==>
                            out@[u] == (
                                branch_satisfies(self.next, self.fair_seq(), **p, eval_atom@, u)
                                    || branch_satisfies(self.next, self.fair_seq(), **q, eval_atom@, u)
                            ),
                    decreases n - s,
                {
                    out.push(lp[s] || rq[s]);
                    s = s + 1;
                }
                out
            }
            BranchFormula::Implies(p, q) => {
                let lp = self.truth(p, eval_atom, atom);
                let rq = self.truth(q, eval_atom, atom);
                let mut out: Vec<bool> = Vec::new();
                let mut s: usize = 0;
                while s < n
                    invariant
                        self.wf(),
                        n == self.next.num_states,
                        lp@.len() == n,
                        rq@.len() == n,
                        forall |u: int| 0 <= u < n ==>
                            lp@[u] == branch_satisfies(self.next, self.fair_seq(), **p, eval_atom@, u),
                        forall |u: int| 0 <= u < n ==>
                            rq@[u] == branch_satisfies(self.next, self.fair_seq(), **q, eval_atom@, u),
                        s <= n,
                        out@.len() == s,
                        forall |u: int| 0 <= u < s ==>
                            out@[u] == (
                                !branch_satisfies(self.next, self.fair_seq(), **p, eval_atom@, u)
                                    || branch_satisfies(self.next, self.fair_seq(), **q, eval_atom@, u)
                            ),
                    decreases n - s,
                {
                    out.push(!lp[s] || rq[s]);
                    s = s + 1;
                }
                out
            }
        }
    }

    /// Mirror of `Check::shortest`: follows strictly decreasing EF ranks to a target state.
    /// Proves that `.expect("a step toward a ranked target")` in `branch.rs:258` is unreachable.
    pub fn shortest(
        &self,
        start: u32,
        target: Ghost<Seq<bool>>,
        ranks: &Vec<u32>,
    ) -> (states: Vec<u32>)
        requires
            self.wf(),
            target@.len() == self.next.num_states,
            ranks@.len() == self.next.num_states,
            ranks_exact(self.next, target@, false, ranks@),
            (start as int) < self.next.num_states,
            ranks@[start as int] != NEVER,
        ensures
            valid_path(self.next, states@),
            states@[0] == start,
            states@.len() == (ranks@[start as int] as nat) + 1,
            target@[states@.last() as int],
            forall |i: int| 0 <= i < states@.len() - 1 ==> !target@[states@[i] as int],
            forall |i: int| 0 <= i < states@.len() ==>
                ranks@[states@[i] as int] as int == (ranks@[start as int] as int) - i,
    {
        hide(reaches_in);
        hide(ranks_exact);
        let mut s = start;
        let mut states: Vec<u32> = Vec::new();
        states.push(s);
        while ranks[s as usize] != 0
            invariant
                self.wf(),
                target@.len() == self.next.num_states,
                ranks@.len() == self.next.num_states,
                ranks_exact(self.next, target@, false, ranks@),
                (start as int) < self.next.num_states,
                ranks@[start as int] != NEVER,
                (s as int) < self.next.num_states,
                ranks@[s as int] != NEVER,
                valid_path(self.next, states@),
                states@[0] == start,
                states@.last() == s,
                states@.len() + (ranks@[s as int] as nat) == (ranks@[start as int] as nat) + 1,
                forall |i: int| 0 <= i < states@.len() - 1 ==> !target@[states@[i] as int],
                forall |i: int| 0 <= i < states@.len() ==>
                    ranks@[states@[i] as int] as int == (ranks@[start as int] as int) - i,
            decreases ranks@[s as int],
        {
            let target_rank = ranks[s as usize] - 1;
            let succs = &self.next.adj[s as usize];
            let mut j: usize = 0;
            let mut next_state: Option<u32> = None;
            while j < succs.len() && next_state.is_none()
                invariant
                    self.wf(),
                    target@.len() == self.next.num_states,
                    ranks@.len() == self.next.num_states,
                    ranks_exact(self.next, target@, false, ranks@),
                    (s as int) < self.next.num_states,
                    ranks@[s as int] != NEVER,
                    ranks@[s as int] > 0,
                    target_rank == ranks@[s as int] - 1,
                    succs@ == self.next.adj@[s as int]@,
                    j <= succs@.len(),
                    match next_state {
                        Some(t) => self.next.has_edge(s as int, t as int)
                            && (t as int) < self.next.num_states
                            && ranks@[t as int] == target_rank,
                        None => forall |m: int| 0 <= m < j ==>
                            ranks@[(#[trigger] succs@[m]) as int] != target_rank,
                    },
                decreases succs@.len() - j,
            {
                let t = succs[j];
                if ranks[t as usize] == target_rank {
                    next_state = Some(t);
                    proof {
                        assert(self.next.has_edge(s as int, t as int)) by {
                            assert(self.next.adj@[s as int]@[j as int] == t);
                        }
                    }
                }
                j = j + 1;
            }
            let next_s = match next_state {
                Some(t) => t,
                None => {
                    // Unreachable: `ranks_exact` guarantees a successor with rank `ranks[s] - 1`.
                    proof {
                        reveal(ranks_exact);
                        let m = choose |m: int|
                            0 <= m < self.next.adj@[s as int]@.len()
                                && ranks@[(#[trigger] self.next.adj@[s as int]@[m]) as int] == ranks@[s as int] - 1;
                        assert(succs@[m] == self.next.adj@[s as int]@[m]);
                        assert(ranks@[succs@[m] as int] != target_rank);
                    }
                    unreached()
                }
            };
            let ghost old_states = states@;
            let ghost prev_s = s;
            s = next_s;
            states.push(s);
            proof {
                reveal(ranks_exact);
                assert(!target@[prev_s as int]);
                assert(valid_path(self.next, states@)) by {
                    assert forall |i: int| 0 <= i < states@.len() - 1 implies
                        self.next.has_edge(#[trigger] states@[i] as int, states@[i + 1] as int)
                    by {
                        if i < old_states.len() - 1 {
                            assert(states@[i] == old_states[i]);
                            assert(states@[i + 1] == old_states[i + 1]);
                        }
                    }
                }
            }
        }
        proof {
            reveal(ranks_exact);
            assert(target@[s as int]);
        }
        states
    }

    /// Mirror of `Check::avoiding`: constructs a deadlock, cycle, or budget-exhausted path
    /// that avoids `target` at every state.
    /// Proves that `.expect("a step that avoids the AF goal within the remaining budget")`
    /// in `branch.rs:348` is unreachable.
    pub fn avoiding(
        &self,
        start: u32,
        target: Ghost<Seq<bool>>,
        ranks: &Vec<u32>,
        initial_budget: Option<u32>,
    ) -> (failure: Failure)
        requires
            self.wf(),
            target@.len() == self.next.num_states,
            ranks_exact(self.next, target@, true, ranks@),
            (start as int) < self.next.num_states,
            !within_spec(ranks@[start as int], initial_budget),
        ensures
            valid_path(self.next, failure.states@),
            failure.states@[0] == start,
            forall |i: int| 0 <= i < failure.states@.len() ==> !target@[failure.states@[i] as int],
            match failure.end {
                End::Cycle(to) => (to as int) < failure.states@.len()
                    && self.next.has_edge(
                        failure.states@.last() as int,
                        failure.states@[to as int] as int,
                    ),
                End::Deadlock => self.next.adj@[failure.states@.last() as int]@.len() == 0,
                End::Diagnostic => initial_budget is Some
                    && failure.states@.len() == (initial_budget.unwrap() as nat) + 1,
            },
    {
        hide(reaches_in);
        let n = self.next.num_states;
        let mut s = start;
        let mut budget = initial_budget;
        let mut states: Vec<u32> = Vec::new();
        let mut seen: Vec<Option<usize>> = Vec::new();
        let mut idx: usize = 0;
        while idx < n
            invariant
                n == self.next.num_states,
                idx <= n,
                seen@.len() == idx,
                forall |u: int| 0 <= u < idx ==> seen@[u] is None,
            decreases n - idx,
        {
            seen.push(None);
            idx = idx + 1;
        }

        let mut end = End::Deadlock;
        loop
            invariant_except_break
                states@.len() == 0 ==> s == start,
                states@.len() > 0 ==> {
                    &&& valid_path(self.next, states@)
                    &&& states@[0] == start
                    &&& self.next.has_edge(states@.last() as int, s as int)
                },
                match initial_budget {
                    Some(k0) => budget is Some
                        && (budget.unwrap() as nat) + states@.len() == k0 as nat,
                    None => budget is None,
                },
            invariant
                self.wf(),
                n == self.next.num_states,
                target@.len() == n,
                ranks_exact(self.next, target@, true, ranks@),
                (start as int) < n,
                (s as int) < n,
                !within_spec(ranks@[s as int], budget),
                seen@.len() == n,
                states@.len() <= n,
                no_dups(states@),
                forall |i: int| 0 <= i < states@.len() ==> {
                    let u = (#[trigger] states@[i]) as int;
                    &&& 0 <= u < n
                    &&& !target@[u]
                    &&& seen@[u] == Some(i as usize)
                },
                forall |u: int| 0 <= u < n ==> match #[trigger] seen@[u] {
                    Some(pos) => (pos as int) < states@.len() && states@[pos as int] as int == u,
                    None => forall |i: int| 0 <= i < states@.len() ==> states@[i] as int != u,
                },
            ensures
                valid_path(self.next, states@),
                states@.len() > 0,
                (states@.last() as int) < self.next.num_states,
                states@[0] == start,
                forall |i: int| 0 <= i < states@.len() ==> !target@[states@[i] as int],
                match end {
                    End::Cycle(to) => (to as int) < states@.len()
                        && self.next.has_edge(states@.last() as int, states@[to as int] as int),
                    End::Deadlock => self.next.adj@[states@.last() as int]@.len() == 0,
                    End::Diagnostic => initial_budget is Some
                        && states@.len() == (initial_budget.unwrap() as nat) + 1,
                },
            decreases n - states@.len(),
        {
            if let Some(to) = seen[s as usize] {
                end = End::Cycle(to);
                break;
            }
            proof {
                // `s` is not in `states@`, so by pigeonhole `states@.len() < n`.
                lemma_pigeonhole_room(states@, n as int, s as int);
                // `!within_spec(ranks@[s], budget)` implies `ranks@[s] != 0`, hence `!target@[s]`.
                assert(ranks@[s as int] != 0);
                assert(!target@[s as int]);
            }
            let pos = states.len();
            seen.set(s as usize, Some(pos));
            states.push(s);

            let succs = &self.next.adj[s as usize];
            if succs.len() == 0 {
                end = End::Deadlock;
                break;
            }
            match budget {
                Some(k) => {
                    if k == 0 {
                        end = End::Diagnostic;
                        break;
                    }
                }
                None => {}
            }
            let next_budget = match budget {
                Some(k) => Some(k - 1),
                None => None,
            };
            let mut j: usize = 0;
            let mut next_state: Option<u32> = None;
            while j < succs.len() && next_state.is_none()
                invariant
                    self.wf(),
                    n == self.next.num_states,
                    target@.len() == n,
                    ranks_exact(self.next, target@, true, ranks@),
                    (s as int) < n,
                    !target@[s as int],
                    !within_spec(ranks@[s as int], budget),
                    budget is Some ==> budget.unwrap() > 0,
                    next_budget == match budget {
                        Some(k) => Some((k - 1) as u32),
                        None => None,
                    },
                    succs@ == self.next.adj@[s as int]@,
                    succs@.len() > 0,
                    j <= succs@.len(),
                    match next_state {
                        Some(t) => self.next.has_edge(s as int, t as int)
                            && (t as int) < n
                            && !within_spec(ranks@[t as int], next_budget),
                        None => forall |m: int| 0 <= m < j ==>
                            within_spec(ranks@[(#[trigger] succs@[m]) as int], next_budget),
                    },
                decreases succs@.len() - j,
            {
                let t = succs[j];
                if !within(ranks[t as usize], next_budget) {
                    next_state = Some(t);
                    proof {
                        assert(self.next.has_edge(s as int, t as int)) by {
                            assert(self.next.adj@[s as int]@[j as int] == t);
                        }
                    }
                }
                j = j + 1;
            }
            let next_s = match next_state {
                Some(t) => t,
                None => {
                    // Unreachable: if every successor satisfied `within(ranks[t], next_budget)`,
                    // then `s` itself would satisfy `within(ranks[s], budget)`.
                    proof {
                        match budget {
                            Some(k) => {
                                lemma_ranks_af_step(
                                    self.next,
                                    target@,
                                    ranks@,
                                    s as int,
                                    (k - 1) as nat,
                                );
                                assert(within_spec(ranks@[s as int], Some(k)));
                            }
                            None => {
                                assert forall |m: int| 0 <= m < self.next.adj@[s as int]@.len() implies
                                    ranks@[(#[trigger] self.next.adj@[s as int]@[m]) as int] != NEVER
                                by {
                                    assert(succs@[m] == self.next.adj@[s as int]@[m]);
                                    assert(within_spec(ranks@[succs@[m] as int], None));
                                }
                                assert(ranks@[s as int] != NEVER);
                                assert(within_spec(ranks@[s as int], None));
                            }
                        }
                    }
                    unreached()
                }
            };
            budget = next_budget;
            s = next_s;
        };

        Failure { states, end }
    }

    /// Mirror of `Check::failure`: finds a failing initial state and constructs a counterexample.
    pub fn failure<F: Fn(u32, u32) -> bool>(
        &self,
        formula: &BranchFormula,
        initial: &Vec<u32>,
        eval_atom: Ghost<spec_fn(u32, u32) -> bool>,
        atom: &F,
    ) -> (res: Option<Failure>)
        requires
            self.wf(),
            forall |i: int| 0 <= i < initial@.len() ==> (initial@[i] as int) < self.next.num_states,
            forall |f: u32, s: u32|
                formula_uses_atom(*formula, f) && (s as int) < self.next.num_states ==>
                    atom.requires((f, s)),
            forall |f: u32, s: u32, r: bool|
                formula_uses_atom(*formula, f) && (s as int) < self.next.num_states
                    && atom.ensures((f, s), r) ==> r == eval_atom@(f, s),
        ensures
            res is None <==> forall |i: int| 0 <= i < initial@.len() ==>
                branch_satisfies(
                    self.next,
                    self.fair_seq(),
                    *formula,
                    eval_atom@,
                    initial@[i] as int,
                ),
            match res {
                None => true,
                Some(f) => failure_valid(
                    self.next,
                    self.fair_seq(),
                    *formula,
                    eval_atom@,
                    initial@,
                    f,
                ),
            },
    {
        match formula {
            BranchFormula::Paths(BranchOp::Always(k), p) => {
                let p_truth = self.truth(p, eval_atom, atom);
                let n = p_truth.len();
                let mut bad: Vec<bool> = Vec::new();
                let mut idx: usize = 0;
                while idx < n
                    invariant
                        n == self.next.num_states,
                        p_truth@.len() == n,
                        idx <= n,
                        bad@.len() == idx,
                        forall |u: int| 0 <= u < idx ==> bad@[u] == !p_truth@[u],
                    decreases n - idx,
                {
                    bad.push(!p_truth[idx]);
                    idx = idx + 1;
                }
                let ghost p_seq = Seq::new(self.next.num_states as nat, |u: int|
                    branch_satisfies(self.next, self.fair_seq(), **p, eval_atom@, u)
                );
                proof {
                    assert(p_truth@ =~= p_seq);
                    assert(bad@ =~= invert_seq(p_seq));
                }
                let ranks = self.ranks(&bad, false);
                let mut best: Option<u32> = None;
                let mut best_rank: u32 = NEVER;
                let mut i: usize = 0;
                while i < initial.len()
                    invariant
                        self.wf(),
                        *formula == BranchFormula::Paths(BranchOp::Always(*k), *p),
                        bad@.len() == self.next.num_states,
                        bad@ =~= invert_seq(p_seq),
                        p_seq == Seq::new(self.next.num_states as nat, |u: int|
                            branch_satisfies(self.next, self.fair_seq(), **p, eval_atom@, u)
                        ),
                        ranks_exact(self.next, bad@, false, ranks@),
                        forall |j: int| 0 <= j < initial@.len() ==> (initial@[j] as int) < self.next.num_states,
                        i <= initial@.len(),
                        match best {
                            None => forall |j: int| 0 <= j < i ==>
                                branch_satisfies(
                                    self.next,
                                    self.fair_seq(),
                                    *formula,
                                    eval_atom@,
                                    initial@[j] as int,
                                ) && !within_spec(ranks@[initial@[j] as int], *k),
                            Some(s) => (s as int) < self.next.num_states
                                && ranks@[s as int] == best_rank
                                && within_spec(ranks@[s as int], *k)
                                && (forall |j: int| 0 <= j < i ==> best_rank <= ranks@[initial@[j] as int])
                                && exists |j: int| 0 <= j < i && initial@[j] == s
                                    && !branch_satisfies(
                                        self.next,
                                        self.fair_seq(),
                                        *formula,
                                        eval_atom@,
                                        s as int,
                                    ),
                        },
                    decreases initial@.len() - i,
                {
                    let s = initial[i];
                    proof {
                        lemma_ranks_within_iff_reaches(self.next, bad@, false, ranks@, s as int, *k);
                        lemma_branch_satisfies_paths(
                            self.next,
                            self.fair_seq(),
                            BranchOp::Always(*k),
                            *p,
                            eval_atom@,
                            p_seq,
                            s as int,
                        );
                    }
                    if within(ranks[s as usize], *k) {
                        let r = ranks[s as usize];
                        if best.is_none() || r < best_rank {
                            best = Some(s);
                            best_rank = r;
                        }
                    }
                    i = i + 1;
                }
                match best {
                    None => None,
                    Some(s) => {
                        let states = self.shortest(s, Ghost(bad@), &ranks);
                        proof {
                            assert(p_seq =~= branch_truth_seq(self.next, self.fair_seq(), **p, eval_atom@));
                            assert(bad@ =~= invert_seq(branch_truth_seq(self.next, self.fair_seq(), **p, eval_atom@)));
                        }
                        Some(Failure { states, end: End::Diagnostic })
                    }
                }
            }
            BranchFormula::Paths(BranchOp::Inevitably(k), p) => {
                let p_truth = self.truth(p, eval_atom, atom);
                let ghost p_seq = Seq::new(self.next.num_states as nat, |u: int|
                    branch_satisfies(self.next, self.fair_seq(), **p, eval_atom@, u)
                );
                proof {
                    assert(p_truth@ =~= p_seq);
                }
                let ranks = self.ranks(&p_truth, true);
                let mut i: usize = 0;
                while i < initial.len()
                    invariant
                        self.wf(),
                        *formula == BranchFormula::Paths(BranchOp::Inevitably(*k), *p),
                        p_truth@ =~= p_seq,
                        p_seq == Seq::new(self.next.num_states as nat, |u: int|
                            branch_satisfies(self.next, self.fair_seq(), **p, eval_atom@, u)
                        ),
                        ranks_exact(self.next, p_truth@, true, ranks@),
                        forall |j: int| 0 <= j < initial@.len() ==> (initial@[j] as int) < self.next.num_states,
                        i <= initial@.len(),
                        forall |j: int| 0 <= j < i ==>
                            branch_satisfies(
                                self.next,
                                self.fair_seq(),
                                *formula,
                                eval_atom@,
                                initial@[j] as int,
                            ),
                    decreases initial@.len() - i,
                {
                    let s = initial[i];
                    proof {
                        lemma_ranks_within_iff_reaches(self.next, p_truth@, true, ranks@, s as int, *k);
                        lemma_branch_satisfies_paths(
                            self.next,
                            self.fair_seq(),
                            BranchOp::Inevitably(*k),
                            *p,
                            eval_atom@,
                            p_seq,
                            s as int,
                        );
                    }
                    if !within(ranks[s as usize], *k) {
                        return Some(self.avoiding(s, Ghost(p_truth@), &ranks, *k));
                    }
                    i = i + 1;
                }
                None
            }
            _ => {
                let truth = self.truth(formula, eval_atom, atom);
                let mut i: usize = 0;
                while i < initial.len()
                    invariant
                        self.wf(),
                        !matches!(
                            *formula,
                            BranchFormula::Paths(BranchOp::Always(_) | BranchOp::Inevitably(_), _)
                        ),
                        truth@.len() == self.next.num_states,
                        forall |u: int| 0 <= u < self.next.num_states ==>
                            truth@[u] == branch_satisfies(
                                self.next,
                                self.fair_seq(),
                                *formula,
                                eval_atom@,
                                u,
                            ),
                        forall |j: int| 0 <= j < initial@.len() ==> (initial@[j] as int) < self.next.num_states,
                        i <= initial@.len(),
                        forall |j: int| 0 <= j < i ==>
                            branch_satisfies(
                                self.next,
                                self.fair_seq(),
                                *formula,
                                eval_atom@,
                                initial@[j] as int,
                            ),
                    decreases initial@.len() - i,
                {
                    let s = initial[i];
                    if !truth[s as usize] {
                        let mut states: Vec<u32> = Vec::new();
                        states.push(s);
                        return Some(Failure { states, end: End::Diagnostic });
                    }
                    i = i + 1;
                }
                None
            }
        }
    }

    /// Mirror of `Check::decide`: top-level CTL decision procedure with soundness,
    /// completeness, shortest reachability witness, and counterexample guarantees.
    pub fn decide<F: Fn(u32, u32) -> bool>(
        &self,
        formula: &BranchFormula,
        initial: &Vec<u32>,
        eval_atom: Ghost<spec_fn(u32, u32) -> bool>,
        atom: &F,
    ) -> (decision: Decision)
        requires
            self.wf(),
            forall |i: int| 0 <= i < initial@.len() ==> (initial@[i] as int) < self.next.num_states,
            forall |f: u32, s: u32|
                formula_uses_atom(*formula, f) && (s as int) < self.next.num_states ==>
                    atom.requires((f, s)),
            forall |f: u32, s: u32, r: bool|
                formula_uses_atom(*formula, f) && (s as int) < self.next.num_states
                    && atom.ensures((f, s), r) ==> r == eval_atom@(f, s),
        ensures
            // Soundness and completeness: `Holds` or `Witness` iff every initial state satisfies `formula`.
            (!(decision is Fails) <==> forall |i: int| 0 <= i < initial@.len() ==>
                branch_satisfies(
                    self.next,
                    self.fair_seq(),
                    *formula,
                    eval_atom@,
                    initial@[i] as int,
                )),
            match decision {
                Decision::Holds => !(matches!(
                    *formula,
                    BranchFormula::Paths(BranchOp::Possibly(_) | BranchOp::PossiblyFair(_), _)
                ) && initial@.len() > 0),
                Decision::Witness { kind, states } => witness_valid(
                    self.next,
                    self.fair_seq(),
                    *formula,
                    eval_atom@,
                    initial@,
                    kind,
                    states@,
                ),
                Decision::Fails(f) => failure_valid(
                    self.next,
                    self.fair_seq(),
                    *formula,
                    eval_atom@,
                    initial@,
                    f,
                ),
            },
    {
        match formula {
            BranchFormula::Paths(op, p)
                if matches!(op, BranchOp::Possibly(_) | BranchOp::PossiblyFair(_)) =>
            {
                let k = match op {
                    BranchOp::Possibly(k) | BranchOp::PossiblyFair(k) => *k,
                    _ => unreached(),
                };
                let p_truth = self.truth(p, eval_atom, atom);
                let ghost p_seq = Seq::new(self.next.num_states as nat, |u: int|
                    branch_satisfies(self.next, self.fair_seq(), **p, eval_atom@, u)
                );
                let ghost eff = fair_target_seq(
                    p_seq,
                    self.fair_seq(),
                    matches!(op, BranchOp::PossiblyFair(_)),
                );
                proof {
                    assert(p_truth@ =~= p_seq);
                }
                let ranks = self.reach_ranks(&p_truth, matches!(op, BranchOp::PossiblyFair(_)));
                let mut i: usize = 0;
                while i < initial.len()
                    invariant
                        self.wf(),
                        *formula == BranchFormula::Paths(*op, *p),
                        eff == fair_target_seq(
                            p_seq,
                            self.fair_seq(),
                            matches!(op, BranchOp::PossiblyFair(_)),
                        ),
                        p_seq == Seq::new(self.next.num_states as nat, |u: int|
                            branch_satisfies(self.next, self.fair_seq(), **p, eval_atom@, u)
                        ),
                        ranks_exact(self.next, eff, false, ranks@),
                        matches!(op, BranchOp::Possibly(_) | BranchOp::PossiblyFair(_)),
                        k == match op {
                            BranchOp::Possibly(kk) | BranchOp::PossiblyFair(kk) => *kk,
                            _ => None,
                        },
                        forall |j: int| 0 <= j < initial@.len() ==> (initial@[j] as int) < self.next.num_states,
                        i <= initial@.len(),
                        forall |j: int| 0 <= j < i ==>
                            branch_satisfies(
                                self.next,
                                self.fair_seq(),
                                *formula,
                                eval_atom@,
                                initial@[j] as int,
                            ) && within_spec(ranks@[initial@[j] as int], k),
                    decreases initial@.len() - i,
                {
                    let s = initial[i];
                    proof {
                        if *op == BranchOp::Possibly(k) {
                            assert(eff =~= p_seq);
                        }
                        lemma_ranks_within_iff_reaches(self.next, eff, false, ranks@, s as int, k);
                        lemma_branch_satisfies_paths(
                            self.next,
                            self.fair_seq(),
                            *op,
                            *p,
                            eval_atom@,
                            p_seq,
                            s as int,
                        );
                    }
                    if !within(ranks[s as usize], k) {
                        let mut states: Vec<u32> = Vec::new();
                        states.push(s);
                        return Decision::Fails(Failure { states, end: End::Diagnostic });
                    }
                    i = i + 1;
                }
                if initial.len() == 0 {
                    return Decision::Holds;
                }
                let mut best = initial[0];
                let mut best_rank = ranks[best as usize];
                let mut j: usize = 1;
                while j < initial.len()
                    invariant
                        self.wf(),
                        ranks_exact(self.next, eff, false, ranks@),
                        forall |m: int| 0 <= m < initial@.len() ==> (initial@[m] as int) < self.next.num_states,
                        forall |m: int| 0 <= m < initial@.len() ==> within_spec(ranks@[initial@[m] as int], k),
                        1 <= j <= initial@.len(),
                        (best as int) < self.next.num_states,
                        ranks@[best as int] == best_rank,
                        within_spec(best_rank, k),
                        forall |m: int| 0 <= m < j ==> best_rank <= ranks@[initial@[m] as int],
                        exists |m: int| 0 <= m < j && initial@[m] == best,
                    decreases initial@.len() - j,
                {
                    let s = initial[j];
                    let r = ranks[s as usize];
                    if r < best_rank {
                        best = s;
                        best_rank = r;
                    }
                    j = j + 1;
                }
                let kind = if matches!(op, BranchOp::PossiblyFair(_)) {
                    WitnessKind::FairReachability
                } else {
                    WitnessKind::Reachability
                };
                let states = self.shortest(best, Ghost(eff), &ranks);
                proof {
                    assert(p_seq =~= branch_truth_seq(self.next, self.fair_seq(), **p, eval_atom@));
                    assert(eff =~= fair_target_seq(
                        branch_truth_seq(self.next, self.fair_seq(), **p, eval_atom@),
                        self.fair_seq(),
                        matches!(op, BranchOp::PossiblyFair(_)),
                    ));
                }
                Decision::Witness { kind, states }
            }
            _ => match self.failure(formula, initial, eval_atom, atom) {
                None => Decision::Holds,
                Some(failure) => Decision::Fails(failure),
            },
        }
    }
}

/// Pigeonhole helper: a duplicate-free sequence of values in `0..n` missing `missing`
/// has length strictly less than `n`.
proof fn lemma_pigeonhole_room(q: Seq<u32>, n: int, missing: int)
    requires
        0 <= missing < n,
        no_dups(q),
        forall |p: int| 0 <= p < q.len() ==> 0 <= (q[p] as int) < n && q[p] as int != missing,
    ensures
        q.len() < n,
{
    let qs = seq_prefix_set(q, q.len() as int);
    let full = int_range_set(n);
    lemma_seq_set_card(q, q.len() as int);
    lemma_int_range_set_props(n);
    assert(qs.subset_of(full.remove(missing))) by {
        assert forall |x: int| qs.contains(x) implies full.remove(missing).contains(x) by {
            lemma_seq_prefix_set_contains(q, q.len() as int, x);
            let p = choose |p: int| 0 <= p < q.len() && q[p] as int == x;
            assert(0 <= x < n && x != missing);
        }
    }
    vstd::set_lib::lemma_len_subset(qs, full.remove(missing));
    assert(qs.len() == q.len());
    assert(full.remove(missing).len() == n - 1);
}

proof fn lemma_seq_set_card(q: Seq<u32>, limit: int)
    requires
        0 <= limit <= q.len(),
        no_dups(q),
    ensures
        seq_prefix_set(q, limit).len() == limit as nat,
    decreases limit,
{
    if limit > 0 {
        lemma_seq_set_card(q, limit - 1);
        lemma_seq_prefix_set_contains(q, limit - 1, q[limit - 1] as int);
        assert(!seq_prefix_set(q, limit - 1).contains(q[limit - 1] as int)) by {
            if seq_prefix_set(q, limit - 1).contains(q[limit - 1] as int) {
                let p = choose |p: int| 0 <= p < limit - 1 && (#[trigger] q[p]) as int == q[limit - 1] as int;
                assert(q[p] != q[limit - 1]);
            }
        }
    }
}

/// Induction on `d`: closure at BFS termination implies `reaches_in(..., s, d) ==> ranks[s] <= d`.
proof fn lemma_ranks_complete(
    g: &Graph,
    target: Seq<bool>,
    all: bool,
    ranks: Seq<u32>,
    queue: Seq<u32>,
    s: int,
    d: nat,
)
    requires
        g.wf(),
        target.len() == g.num_states,
        ranks.len() == g.num_states,
        0 <= s < g.num_states,
        reaches_in(g, target, all, s, d),
        forall |u: int| 0 <= u < g.num_states ==> (ranks[u] == 0 <==> target[u]),
        forall |u: int| 0 <= u < g.num_states ==> (
            ranks[u] != NEVER <==> seq_prefix_set(queue, queue.len() as int).contains(u)
        ),
        !all ==> forall |p: int, u: int|
            0 <= p < queue.len() && 0 <= u < g.num_states && #[trigger] g.has_edge(u, queue[p] as int) ==>
                ranks[u] != NEVER && ranks[u] <= ranks[queue[p] as int] + 1,
        all ==> forall |u: int|
            0 <= u < g.num_states
                && !target[u]
                && g.adj@[u]@.len() > 0
                && (forall |j: int| 0 <= j < g.adj@[u]@.len() ==>
                    seq_prefix_set(queue, queue.len() as int).contains(
                        (#[trigger] g.adj@[u]@[j]) as int
                    ))
            ==> (ranks[u] != NEVER && exists |j: int|
                0 <= j < g.adj@[u]@.len()
                    && ranks[u] <= ranks[(#[trigger] g.adj@[u]@[j]) as int] + 1),
    ensures
        ranks[s] != NEVER && (ranks[s] as nat) <= d,
    decreases d,
{
    if target[s] {
        assert(ranks[s] == 0);
    } else if !all {
        let j = choose |j: int|
            0 <= j < g.adj@[s]@.len()
                && reaches_in(g, target, false, (#[trigger] g.adj@[s]@[j]) as int, (d - 1) as nat);
        let t = g.adj@[s]@[j] as int;
        lemma_ranks_complete(g, target, false, ranks, queue, t, (d - 1) as nat);
        assert(seq_prefix_set(queue, queue.len() as int).contains(t));
        lemma_seq_prefix_set_contains(queue, queue.len() as int, t);
        let p = choose |p: int| 0 <= p < queue.len() && (#[trigger] queue[p]) as int == t;
        assert(g.has_edge(s, queue[p] as int));
        assert(ranks[s] != NEVER && ranks[s] <= ranks[t] + 1);
    } else {
        assert forall |j: int| 0 <= j < g.adj@[s]@.len() implies {
            let v = (#[trigger] g.adj@[s]@[j]) as int;
            seq_prefix_set(queue, queue.len() as int).contains(v) && (ranks[v] as nat) <= (d - 1) as nat
        } by {
            let v = g.adj@[s]@[j] as int;
            lemma_ranks_complete(g, target, true, ranks, queue, v, (d - 1) as nat);
        }
        let j = choose |j: int|
            0 <= j < g.adj@[s]@.len()
                && ranks[s] <= ranks[(#[trigger] g.adj@[s]@[j]) as int] + 1;
        let v = g.adj@[s]@[j] as int;
        assert((ranks[v] as nat) <= (d - 1) as nat);
        assert(ranks[s] != NEVER && (ranks[s] as nat) <= d);
    }
}

fn main() {}

} // verus!
