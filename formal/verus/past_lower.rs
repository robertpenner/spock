//! Verus verification of `crates/spock_engine/src/past/lower.rs` and
//! `crates/spock_ir/src/past.rs` (`PastFormula`, `Temporal::past_safety`,
//! `Temporal::contains_past`, `lower`, and `Properties::lower`).
//!
//! Composes directly with `formal/verus/past_monitor.rs`.
//!
//! Proves (with 0 `assume` / 0 `admit` / 0 `external_body`):
//! 1. **DAG validity & prefix preservation**: `lower_formula` appends nodes in
//!    postorder, preserves all previously lowered nodes, and maintains
//!    `dag_valid` and atom-index bounds.
//! 2. **Exact AST-to-DAG semantic preservation**: for every `PastFormula`,
//!    every finite trace `trace`, and every index `i < trace.len()`, the
//!    lowered DAG node evaluates identically under `past_monitor::satisfies_at`
//!    to the direct bounded-quantifier semantics `formula_satisfies_at`.
//! 3. **`MonitorPlan::new` infallibility**: `lower_properties` always produces
//!    a valid DAG and in-bounds roots, so `MonitorPlan::new` never returns `Err`.
//! 4. **Validation & eligibility biconditional**: `lower_properties` mirrors
//!    all `Temporal` constructors (`State`, `Step`, `Branch`, `Probability`,
//!    `Not`, `Always`, `Eventually`, `Any`, `All`, `Implies`, `LeadsTo`,
//!    variadic `And`/`Or`, `Past`) and all three validation checks in
//!    `Properties::lower` (placement, depth limit, and leaf predicate
//!    signature), returning `Err` iff some property violates one of them.
//! 5. **Exact first-occurrence predicate table**: `AtomTable::intern` leaves
//!    the table unchanged on hit and appends `fn_id` on miss, so
//!    `lower_properties` produces the exact deduplicated left-to-right leaf
//!    sequence with no extraneous predicates (under separate `usize::MAX` node
//!    and `u32::MAX` leaf bounds).

mod past_monitor;

use vstd::prelude::*;
use past_monitor::{
    MonitorPlan, Node, NodeId, at_trace_index, dag_valid, node_operands_valid, satisfies_at,
};

verus! {

/// Mirror of `spock_ir::PastFormula` (`crates/spock_ir/src/past.rs`).
pub enum PastFormula {
    State(u32),
    Not(Box<PastFormula>),
    And(Box<PastFormula>, Box<PastFormula>),
    Or(Box<PastFormula>, Box<PastFormula>),
    Implies(Box<PastFormula>, Box<PastFormula>),
    Once(Box<PastFormula>),
    Historically(Box<PastFormula>),
    Since(Box<PastFormula>, Box<PastFormula>),
    Previously(Box<PastFormula>),
    WeakPreviously(Box<PastFormula>),
    PrevDistinct(Box<PastFormula>),
}

/// Mirror of `spock_ir::Temporal` for past-safety eligibility classification
/// (matches every constructor in `crates/spock_ir/src/lib.rs` and the traversal
/// in `crates/spock_ir/src/probability.rs::Temporal::subformulas`).
pub enum Temporal {
    State(u32),
    Step(u32),
    Branch,
    Probability,
    Not(Box<Temporal>),
    Always(Box<Temporal>),
    Eventually(Box<Temporal>),
    Any(Box<Temporal>),
    All(Box<Temporal>),
    Implies(Box<Temporal>, Box<Temporal>),
    LeadsTo(Box<Temporal>, Box<Temporal>),
    And(Vec<Temporal>),
    Or(Vec<Temporal>),
    Past(PastFormula),
}

impl Temporal {
    /// Spec mirror of `Temporal::past_safety` (`crates/spock_ir/src/past.rs`).
    pub open spec fn past_safety_spec(self) -> Option<PastFormula> {
        match self {
            Temporal::Always(p) => match *p {
                Temporal::Past(tree) => Some(tree),
                _ => None,
            },
            _ => None,
        }
    }

    /// Exec mirror of `Temporal::past_safety`.
    pub fn past_safety(&self) -> (res: Option<&PastFormula>)
        ensures
            match (res, self.past_safety_spec()) {
                (Some(r), Some(s)) => *r == s,
                (None, None) => true,
                _ => false,
            },
    {
        match self {
            Temporal::Always(p) => match &**p {
                Temporal::Past(tree) => Some(tree),
                _ => None,
            },
            _ => None,
        }
    }

    /// Spec mirror of `Temporal::contains_past` (`crates/spock_ir/src/past.rs`
    /// via `Temporal::subformulas` in `crates/spock_ir/src/probability.rs`).
    pub open spec fn contains_past_spec(self) -> bool
        decreases self,
    {
        match self {
            Temporal::State(_)
            | Temporal::Step(_)
            | Temporal::Branch
            | Temporal::Probability => false,
            Temporal::Past(_) => true,
            Temporal::Not(p)
            | Temporal::Always(p)
            | Temporal::Eventually(p)
            | Temporal::Any(p)
            | Temporal::All(p) => (*p).contains_past_spec(),
            Temporal::Implies(p, q) | Temporal::LeadsTo(p, q) => {
                (*p).contains_past_spec() || (*q).contains_past_spec()
            }
            Temporal::And(ps) => {
                exists |i: int| 0 <= i < ps@.len() && (#[trigger] ps@[i]).contains_past_spec()
            }
            Temporal::Or(ps) => {
                exists |i: int| 0 <= i < ps@.len() && (#[trigger] ps@[i]).contains_past_spec()
            }
        }
    }

    /// Exec mirror of `Temporal::contains_past`.
    #[verifier::loop_isolation(false)]
    pub fn contains_past(&self) -> (res: bool)
        ensures
            res == self.contains_past_spec(),
        decreases *self,
    {
        match self {
            Temporal::State(_)
            | Temporal::Step(_)
            | Temporal::Branch
            | Temporal::Probability => false,
            Temporal::Past(_) => true,
            Temporal::Not(p)
            | Temporal::Always(p)
            | Temporal::Eventually(p)
            | Temporal::Any(p)
            | Temporal::All(p) => p.contains_past(),
            Temporal::Implies(p, q) | Temporal::LeadsTo(p, q) => {
                p.contains_past() || q.contains_past()
            }
            Temporal::And(ps) => {
                let mut k: usize = 0;
                let mut found = false;
                while k < ps.len() && !found
                    invariant
                        k <= ps@.len(),
                        !found ==> forall |j: int| 0 <= j < k ==> !(#[trigger] ps@[j]).contains_past_spec(),
                        found ==> exists |j: int| 0 <= j < ps@.len() && (#[trigger] ps@[j]).contains_past_spec(),
                    decreases ps@.len() - k,
                {
                    if ps[k].contains_past() {
                        proof {
                            assert(ps@[k as int].contains_past_spec());
                        }
                        found = true;
                    }
                    k = k + 1;
                }
                found
            }
            Temporal::Or(ps) => {
                let mut k: usize = 0;
                let mut found = false;
                while k < ps.len() && !found
                    invariant
                        k <= ps@.len(),
                        !found ==> forall |j: int| 0 <= j < k ==> !(#[trigger] ps@[j]).contains_past_spec(),
                        found ==> exists |j: int| 0 <= j < ps@.len() && (#[trigger] ps@[j]).contains_past_spec(),
                    decreases ps@.len() - k,
                {
                    if ps[k].contains_past() {
                        proof {
                            assert(ps@[k as int].contains_past_spec());
                        }
                        found = true;
                    }
                    k = k + 1;
                }
                found
            }
        }
    }
}

/// Direct bounded-quantifier finite-prefix trace semantics on `PastFormula`
/// (independent of any DAG encoding or monitor latch recurrence).
pub open spec fn formula_satisfies_at<S>(
    f: PastFormula,
    trace: Seq<S>,
    eval_fn: spec_fn(u32, S) -> bool,
    i: int,
) -> bool
    decreases f, i,
{
    if !(0 <= i < trace.len()) {
        false
    } else {
        match f {
            PastFormula::State(fn_id) => eval_fn(fn_id, trace[i]),
            PastFormula::Not(a) => !formula_satisfies_at(*a, trace, eval_fn, i),
            PastFormula::And(a, b) =>
                formula_satisfies_at(*a, trace, eval_fn, i)
                    && formula_satisfies_at(*b, trace, eval_fn, i),
            PastFormula::Or(a, b) =>
                formula_satisfies_at(*a, trace, eval_fn, i)
                    || formula_satisfies_at(*b, trace, eval_fn, i),
            PastFormula::Implies(a, b) =>
                !formula_satisfies_at(*a, trace, eval_fn, i)
                    || formula_satisfies_at(*b, trace, eval_fn, i),
            PastFormula::Once(a) =>
                exists |j: int| #[trigger] at_trace_index(trace, j) && j <= i
                    && formula_satisfies_at(*a, trace, eval_fn, j),
            PastFormula::Historically(a) =>
                forall |j: int| #[trigger] at_trace_index(trace, j) && j <= i
                    ==> formula_satisfies_at(*a, trace, eval_fn, j),
            PastFormula::Since(a, b) =>
                exists |j: int| #[trigger] at_trace_index(trace, j) && j <= i
                    && formula_satisfies_at(*b, trace, eval_fn, j)
                    && (forall |k: int| #[trigger] at_trace_index(trace, k) && j < k <= i
                        ==> formula_satisfies_at(*a, trace, eval_fn, k)),
            PastFormula::Previously(a) =>
                i > 0 && formula_satisfies_at(*a, trace, eval_fn, i - 1),
            PastFormula::WeakPreviously(a) =>
                i == 0 || formula_satisfies_at(*a, trace, eval_fn, i - 1),
            PastFormula::PrevDistinct(a) =>
                exists |j: int|
                    0 <= j < i
                        && trace[j] != trace[i]
                        && (forall |m: int| j < m <= i ==> #[trigger] trace[m] == trace[i])
                        && formula_satisfies_at(*a, trace, eval_fn, j),
        }
    }
}

/// Appending nodes to a `dag_valid` node sequence does not change `satisfies_at`
/// for any previously existing node `n < old_nodes.len()`.
pub proof fn lemma_satisfies_at_extend<A, S>(
    old_nodes: Seq<Node<A>>,
    new_nodes: Seq<Node<A>>,
    n: int,
    trace: Seq<S>,
    eval_atom: spec_fn(A, S) -> bool,
    i: int,
)
    requires
        dag_valid(old_nodes),
        dag_valid(new_nodes),
        old_nodes.len() <= new_nodes.len(),
        forall |k: int| 0 <= k < old_nodes.len() ==> #[trigger] new_nodes[k] == old_nodes[k],
        0 <= n < old_nodes.len(),
        0 <= i < trace.len(),
    ensures
        satisfies_at(new_nodes, n, trace, eval_atom, i)
            == satisfies_at(old_nodes, n, trace, eval_atom, i),
    decreases n, i,
{
    assert(node_operands_valid(old_nodes, n));
    assert(new_nodes[n] == old_nodes[n]);
    match old_nodes[n] {
        Node::Atom(_) => {}
        Node::Not(a) => {
            lemma_satisfies_at_extend(old_nodes, new_nodes, a.0 as int, trace, eval_atom, i);
        }
        Node::And(a, b) | Node::Or(a, b) | Node::Implies(a, b) => {
            lemma_satisfies_at_extend(old_nodes, new_nodes, a.0 as int, trace, eval_atom, i);
            lemma_satisfies_at_extend(old_nodes, new_nodes, b.0 as int, trace, eval_atom, i);
        }
        Node::Once(a) | Node::Historically(a) => {
            assert forall |j: int| #[trigger] at_trace_index(trace, j) && j <= i implies
                satisfies_at(new_nodes, a.0 as int, trace, eval_atom, j)
                    == satisfies_at(old_nodes, a.0 as int, trace, eval_atom, j)
            by {
                lemma_satisfies_at_extend(old_nodes, new_nodes, a.0 as int, trace, eval_atom, j);
            }
        }
        Node::Since(a, b) => {
            assert forall |j: int| #[trigger] at_trace_index(trace, j) && j <= i implies
                satisfies_at(new_nodes, b.0 as int, trace, eval_atom, j)
                    == satisfies_at(old_nodes, b.0 as int, trace, eval_atom, j)
            by {
                lemma_satisfies_at_extend(old_nodes, new_nodes, b.0 as int, trace, eval_atom, j);
            }
            assert forall |k: int| #[trigger] at_trace_index(trace, k) && k <= i implies
                satisfies_at(new_nodes, a.0 as int, trace, eval_atom, k)
                    == satisfies_at(old_nodes, a.0 as int, trace, eval_atom, k)
            by {
                lemma_satisfies_at_extend(old_nodes, new_nodes, a.0 as int, trace, eval_atom, k);
            }
            if satisfies_at(new_nodes, n, trace, eval_atom, i) {
                let j = choose |j: int| #[trigger] at_trace_index(trace, j) && j <= i
                    && satisfies_at(new_nodes, b.0 as int, trace, eval_atom, j)
                    && (forall |k: int| #[trigger] at_trace_index(trace, k) && j < k <= i
                        ==> satisfies_at(new_nodes, a.0 as int, trace, eval_atom, k));
                assert(at_trace_index(trace, j) && j <= i
                    && satisfies_at(old_nodes, b.0 as int, trace, eval_atom, j)
                    && (forall |k: int| #[trigger] at_trace_index(trace, k) && j < k <= i
                        ==> satisfies_at(old_nodes, a.0 as int, trace, eval_atom, k)));
            }
            if satisfies_at(old_nodes, n, trace, eval_atom, i) {
                let j = choose |j: int| #[trigger] at_trace_index(trace, j) && j <= i
                    && satisfies_at(old_nodes, b.0 as int, trace, eval_atom, j)
                    && (forall |k: int| #[trigger] at_trace_index(trace, k) && j < k <= i
                        ==> satisfies_at(old_nodes, a.0 as int, trace, eval_atom, k));
                assert(at_trace_index(trace, j) && j <= i
                    && satisfies_at(new_nodes, b.0 as int, trace, eval_atom, j)
                    && (forall |k: int| #[trigger] at_trace_index(trace, k) && j < k <= i
                        ==> satisfies_at(new_nodes, a.0 as int, trace, eval_atom, k)));
            }
        }
        Node::Previously(a) | Node::WeakPreviously(a) => {
            if i > 0 {
                lemma_satisfies_at_extend(
                    old_nodes, new_nodes, a.0 as int, trace, eval_atom, i - 1,
                );
            }
        }
        Node::PrevDistinct(a) => {
            assert forall |j: int| 0 <= j < i implies
                satisfies_at(new_nodes, a.0 as int, trace, eval_atom, j)
                    == satisfies_at(old_nodes, a.0 as int, trace, eval_atom, j)
            by {
                lemma_satisfies_at_extend(old_nodes, new_nodes, a.0 as int, trace, eval_atom, j);
            }
            if satisfies_at(new_nodes, n, trace, eval_atom, i) {
                let j = choose |j: int|
                    0 <= j < i
                        && trace[j] != trace[i]
                        && (forall |m: int| j < m <= i ==> #[trigger] trace[m] == trace[i])
                        && satisfies_at(new_nodes, a.0 as int, trace, eval_atom, j);
                assert(0 <= j < i
                    && trace[j] != trace[i]
                    && (forall |m: int| j < m <= i ==> #[trigger] trace[m] == trace[i])
                    && satisfies_at(old_nodes, a.0 as int, trace, eval_atom, j));
            }
            if satisfies_at(old_nodes, n, trace, eval_atom, i) {
                let j = choose |j: int|
                    0 <= j < i
                        && trace[j] != trace[i]
                        && (forall |m: int| j < m <= i ==> #[trigger] trace[m] == trace[i])
                        && satisfies_at(old_nodes, a.0 as int, trace, eval_atom, j);
                assert(0 <= j < i
                    && trace[j] != trace[i]
                    && (forall |m: int| j < m <= i ==> #[trigger] trace[m] == trace[i])
                    && satisfies_at(new_nodes, a.0 as int, trace, eval_atom, j));
            }
        }
    }
}

/// Every `Node::Atom(idx)` in `nodes` refers to a valid index `< pred_count`.
pub open spec fn atoms_in_bounds(nodes: Seq<Node<u32>>, pred_count: int) -> bool {
    forall |k: int| 0 <= k < nodes.len() ==> match #[trigger] nodes[k] {
        Node::Atom(idx) => (idx as int) < pred_count,
        _ => true,
    }
}

/// `eval_atom` agrees with `eval_fn` composed through `predicates` on every
/// atom index `< predicates.len()`.
pub open spec fn eval_agrees<S>(
    predicates: Seq<u32>,
    eval_fn: spec_fn(u32, S) -> bool,
    eval_atom: spec_fn(u32, S) -> bool,
) -> bool {
    forall |idx: u32, s: S|
        (idx as int) < predicates.len()
            ==> #[trigger] eval_atom(idx, s) == eval_fn(predicates[idx as int], s)
}

/// Verified atom interning table, mirroring `atoms: FxHashMap<FnId, u32>` +
/// `past.predicates: Vec<(FnId, String)>` in `crates/spock_engine/src/past/lower.rs`.
pub struct AtomTable {
    pub predicates: Vec<u32>,
}

impl AtomTable {
    pub open spec fn inv(&self) -> bool {
        &&& self.predicates@.len() <= u32::MAX as int
        &&& forall |i: int, j: int|
            0 <= i < self.predicates@.len()
                && 0 <= j < self.predicates@.len()
                && i != j
            ==> self.predicates@[i] != self.predicates@[j]
    }

    pub fn new() -> (out: Self)
        ensures
            out.inv(),
            out.predicates@.len() == 0,
    {
        AtomTable { predicates: Vec::new() }
    }

    /// Intern `fn_id`, returning its unique predicate index.
    /// Exact sequence specification: unchanged on hit, single push on miss.
    pub fn intern(&mut self, fn_id: u32) -> (idx: u32)
        requires
            old(self).inv(),
            old(self).predicates@.len() < u32::MAX as int,
        ensures
            final(self).inv(),
            final(self).predicates@ == dedup_push_one(old(self).predicates@, fn_id),
            (idx as int) < final(self).predicates@.len(),
            final(self).predicates@[idx as int] == fn_id,
    {
        let mut i: usize = 0;
        while i < self.predicates.len()
            invariant
                i <= self.predicates@.len(),
                self.inv(),
                self.predicates@.len() < u32::MAX as int,
                forall |k: int| 0 <= k < i ==> self.predicates@[k] != fn_id,
            decreases self.predicates@.len() - i,
        {
            if self.predicates[i] == fn_id {
                proof {
                    assert(self.predicates@.contains(fn_id));
                }
                return i as u32;
            }
            i = i + 1;
        }
        proof {
            assert(!self.predicates@.contains(fn_id));
        }
        let idx = self.predicates.len() as u32;
        self.predicates.push(fn_id);
        idx
    }
}

/// Appends `fn_id` to `acc` iff it is not already present.
pub open spec fn dedup_push_one(acc: Seq<u32>, fn_id: u32) -> Seq<u32> {
    if acc.contains(fn_id) { acc } else { acc.push(fn_id) }
}

/// Folds `dedup_push_one` left-to-right over `leaves`.
pub open spec fn dedup_push_seq(acc: Seq<u32>, leaves: Seq<u32>) -> Seq<u32>
    decreases leaves.len(),
{
    if leaves.len() == 0 {
        acc
    } else {
        dedup_push_one(dedup_push_seq(acc, leaves.drop_last()), leaves.last())
    }
}

/// Left-to-right sequence of `State(fn_id)` leaves in a `PastFormula`.
pub open spec fn formula_leaves_seq(f: PastFormula) -> Seq<u32>
    decreases f,
{
    match f {
        PastFormula::State(fn_id) => seq![fn_id],
        PastFormula::Not(a)
        | PastFormula::Once(a)
        | PastFormula::Historically(a)
        | PastFormula::Previously(a)
        | PastFormula::WeakPreviously(a)
        | PastFormula::PrevDistinct(a) => formula_leaves_seq(*a),
        PastFormula::And(a, b)
        | PastFormula::Or(a, b)
        | PastFormula::Implies(a, b)
        | PastFormula::Since(a, b) => formula_leaves_seq(*a) + formula_leaves_seq(*b),
    }
}

proof fn lemma_dedup_push_seq_append(acc: Seq<u32>, s1: Seq<u32>, s2: Seq<u32>)
    ensures
        dedup_push_seq(acc, s1 + s2) == dedup_push_seq(dedup_push_seq(acc, s1), s2),
    decreases s2.len(),
{
    if s2.len() == 0 {
        assert(s1 + s2 =~= s1);
    } else {
        assert((s1 + s2).drop_last() =~= s1 + s2.drop_last());
        assert((s1 + s2).last() == s2.last());
        lemma_dedup_push_seq_append(acc, s1, s2.drop_last());
    }
}

proof fn lemma_dedup_push_seq_bounds(acc: Seq<u32>, leaves: Seq<u32>)
    ensures
        acc.len() <= dedup_push_seq(acc, leaves).len(),
        dedup_push_seq(acc, leaves).len() <= acc.len() + leaves.len(),
        forall |k: int| 0 <= k < acc.len() ==>
            #[trigger] dedup_push_seq(acc, leaves)[k] == acc[k],
    decreases leaves.len(),
{
    if leaves.len() > 0 {
        lemma_dedup_push_seq_bounds(acc, leaves.drop_last());
    }
}

/// Depth of a `PastFormula` (root at depth 1, matching `PastFormula::nodes()`).
pub open spec fn formula_depth(f: PastFormula) -> nat
    decreases f,
{
    match f {
        PastFormula::State(_) => 1,
        PastFormula::Not(a)
        | PastFormula::Once(a)
        | PastFormula::Historically(a)
        | PastFormula::Previously(a)
        | PastFormula::WeakPreviously(a)
        | PastFormula::PrevDistinct(a) => 1 + formula_depth(*a),
        PastFormula::And(a, b)
        | PastFormula::Or(a, b)
        | PastFormula::Implies(a, b)
        | PastFormula::Since(a, b) => {
            let da = formula_depth(*a);
            let db = formula_depth(*b);
            1 + if da >= db { da } else { db }
        }
    }
}

/// Exec mirror of `PastFormula::check_depth` (`crates/spock_ir/src/past.rs:43-50`),
/// parameterized by `limit` (`128` native / `32` wasm).
fn check_depth_at(tree: &PastFormula, depth: usize, limit: usize) -> (ok: bool)
    requires
        1 <= depth,
        1 <= limit < usize::MAX,
    ensures
        ok <==> (depth as nat - 1 + formula_depth(*tree) <= limit as nat),
    decreases tree,
{
    if depth > limit {
        return false;
    }
    match tree {
        PastFormula::State(_) => true,
        PastFormula::Not(a)
        | PastFormula::Once(a)
        | PastFormula::Historically(a)
        | PastFormula::Previously(a)
        | PastFormula::WeakPreviously(a)
        | PastFormula::PrevDistinct(a) => check_depth_at(&**a, depth + 1, limit),
        PastFormula::And(a, b)
        | PastFormula::Or(a, b)
        | PastFormula::Implies(a, b)
        | PastFormula::Since(a, b) => {
            check_depth_at(&**a, depth + 1, limit) && check_depth_at(&**b, depth + 1, limit)
        }
    }
}

pub fn check_depth(tree: &PastFormula, limit: usize) -> (ok: bool)
    requires
        1 <= limit < usize::MAX,
    ensures
        ok <==> formula_depth(*tree) <= limit as nat,
{
    check_depth_at(tree, 1, limit)
}

/// Spec: every `State(f)` leaf in `tree` satisfies `valid_pred(f)`.
pub open spec fn formula_predicates_valid(
    f: PastFormula,
    valid_pred: spec_fn(u32) -> bool,
) -> bool
    decreases f,
{
    match f {
        PastFormula::State(fn_id) => valid_pred(fn_id),
        PastFormula::Not(a)
        | PastFormula::Once(a)
        | PastFormula::Historically(a)
        | PastFormula::Previously(a)
        | PastFormula::WeakPreviously(a)
        | PastFormula::PrevDistinct(a) => formula_predicates_valid(*a, valid_pred),
        PastFormula::And(a, b)
        | PastFormula::Or(a, b)
        | PastFormula::Implies(a, b)
        | PastFormula::Since(a, b) => {
            formula_predicates_valid(*a, valid_pred) && formula_predicates_valid(*b, valid_pred)
        }
    }
}

/// Exec mirror of `is_state_predicate` leaf validation in `Properties::lower`.
pub fn check_predicates<F: Fn(u32) -> bool>(
    tree: &PastFormula,
    is_valid: &F,
    valid_pred: Ghost<spec_fn(u32) -> bool>,
) -> (ok: bool)
    requires
        forall |x: u32| is_valid.requires((x,)),
        forall |x: u32, r: bool| is_valid.ensures((x,), r) ==> r == valid_pred@(x),
    ensures
        ok <==> formula_predicates_valid(*tree, valid_pred@),
    decreases tree,
{
    match tree {
        PastFormula::State(fn_id) => is_valid(*fn_id),
        PastFormula::Not(a)
        | PastFormula::Once(a)
        | PastFormula::Historically(a)
        | PastFormula::Previously(a)
        | PastFormula::WeakPreviously(a)
        | PastFormula::PrevDistinct(a) => check_predicates(&**a, is_valid, valid_pred),
        PastFormula::And(a, b)
        | PastFormula::Or(a, b)
        | PastFormula::Implies(a, b)
        | PastFormula::Since(a, b) => {
            check_predicates(&**a, is_valid, valid_pred)
                && check_predicates(&**b, is_valid, valid_pred)
        }
    }
}

/// Number of AST nodes in a `PastFormula` (used to bound `nodes.len()` growth).
pub open spec fn formula_size(f: PastFormula) -> nat
    decreases f,
{
    match f {
        PastFormula::State(_) => 1,
        PastFormula::Not(a)
        | PastFormula::Once(a)
        | PastFormula::Historically(a)
        | PastFormula::Previously(a)
        | PastFormula::WeakPreviously(a)
        | PastFormula::PrevDistinct(a) => 1 + formula_size(*a),
        PastFormula::And(a, b)
        | PastFormula::Or(a, b)
        | PastFormula::Implies(a, b)
        | PastFormula::Since(a, b) => 1 + formula_size(*a) + formula_size(*b),
    }
}

/// Helper: `lower_formula` preserves the exact trace semantics of `tree` at
/// the returned root `id`, for any `eval_atom` agreeing with `eval_fn` on
/// `atoms.predicates@`.
pub open spec fn node_matches_formula<S>(
    nodes: Seq<Node<u32>>,
    id: NodeId,
    tree: PastFormula,
    predicates: Seq<u32>,
) -> bool {
    forall |trace: Seq<S>, eval_fn: spec_fn(u32, S) -> bool, eval_atom: spec_fn(u32, S) -> bool, i: int|
        #[trigger] eval_agrees(predicates, eval_fn, eval_atom) && 0 <= i < trace.len()
            ==> #[trigger] satisfies_at(nodes, id.0 as int, trace, eval_atom, i)
                == formula_satisfies_at(tree, trace, eval_fn, i)
}

/// Extending `nodes` and `predicates` preserves `node_matches_formula`.
proof fn lemma_node_matches_formula_extend<S>(
    old_nodes: Seq<Node<u32>>,
    new_nodes: Seq<Node<u32>>,
    old_preds: Seq<u32>,
    new_preds: Seq<u32>,
    id: NodeId,
    tree: PastFormula,
)
    requires
        dag_valid(old_nodes),
        dag_valid(new_nodes),
        old_nodes.len() <= new_nodes.len(),
        forall |k: int| 0 <= k < old_nodes.len() ==> #[trigger] new_nodes[k] == old_nodes[k],
        old_preds.len() <= new_preds.len(),
        forall |k: int| 0 <= k < old_preds.len() ==> #[trigger] new_preds[k] == old_preds[k],
        (id.0 as int) < old_nodes.len(),
        node_matches_formula::<S>(old_nodes, id, tree, old_preds),
    ensures
        node_matches_formula::<S>(new_nodes, id, tree, new_preds),
{
    assert forall |trace: Seq<S>, eval_fn: spec_fn(u32, S) -> bool, eval_atom: spec_fn(u32, S) -> bool, i: int|
        #[trigger] eval_agrees(new_preds, eval_fn, eval_atom) && 0 <= i < trace.len()
        implies #[trigger] satisfies_at(new_nodes, id.0 as int, trace, eval_atom, i)
            == formula_satisfies_at(tree, trace, eval_fn, i)
    by {
        assert(eval_agrees(old_preds, eval_fn, eval_atom));
        lemma_satisfies_at_extend(old_nodes, new_nodes, id.0 as int, trace, eval_atom, i);
    }
}

/// Postorder lowering of a `PastFormula` into a flat `MonitorPlan` node array,
/// mirroring `lower` in `crates/spock_engine/src/past/lower.rs`.
pub fn lower_formula<S>(
    tree: &PastFormula,
    nodes: &mut Vec<Node<u32>>,
    atoms: &mut AtomTable,
) -> (id: NodeId)
    requires
        dag_valid(old(nodes)@),
        old(atoms).inv(),
        atoms_in_bounds(old(nodes)@, old(atoms).predicates@.len() as int),
        old(nodes)@.len() + formula_size(*tree) <= usize::MAX as int,
        old(atoms).predicates@.len() + formula_leaves_seq(*tree).len() <= u32::MAX as int,
    ensures
        dag_valid(final(nodes)@),
        final(atoms).inv(),
        atoms_in_bounds(final(nodes)@, final(atoms).predicates@.len() as int),
        final(nodes)@.len() == old(nodes)@.len() + formula_size(*tree),
        forall |k: int| 0 <= k < old(nodes)@.len() ==> #[trigger] final(nodes)@[k] == old(nodes)@[k],
        final(atoms).predicates@ == dedup_push_seq(old(atoms).predicates@, formula_leaves_seq(*tree)),
        final(atoms).predicates@.len() >= old(atoms).predicates@.len(),
        final(atoms).predicates@.len() <= old(atoms).predicates@.len() + formula_leaves_seq(*tree).len(),
        forall |k: int| 0 <= k < old(atoms).predicates@.len() ==>
            #[trigger] final(atoms).predicates@[k] == old(atoms).predicates@[k],
        id.0 as int == final(nodes)@.len() - 1,
        node_matches_formula::<S>(final(nodes)@, id, *tree, final(atoms).predicates@),
    decreases tree,
{
    let ghost pre_nodes = nodes@;
    let ghost pre_preds = atoms.predicates@;
    let node: Node<u32> = match tree {
        PastFormula::State(f) => {
            let idx = atoms.intern(*f);
            proof {
                let s = formula_leaves_seq(*tree);
                assert(s =~= seq![*f]);
                assert(s.len() == 1);
                assert(s.drop_last() =~= Seq::<u32>::empty());
                assert(s.last() == *f);
                assert(dedup_push_seq(pre_preds, s.drop_last()) == pre_preds);
                assert(dedup_push_seq(pre_preds, s) == dedup_push_one(pre_preds, *f));
            }
            Node::Atom(idx)
        }
        PastFormula::Not(p) => {
            let a = lower_formula::<S>(&**p, nodes, atoms);
            Node::Not(a)
        }
        PastFormula::And(p, q) => {
            let a = lower_formula::<S>(&**p, nodes, atoms);
            let ghost mid_nodes = nodes@;
            let ghost mid_preds = atoms.predicates@;
            let b = lower_formula::<S>(&**q, nodes, atoms);
            proof {
                lemma_dedup_push_seq_append(pre_preds, formula_leaves_seq(**p), formula_leaves_seq(**q));
                lemma_node_matches_formula_extend::<S>(
                    mid_nodes, nodes@, mid_preds, atoms.predicates@, a, **p,
                );
            }
            Node::And(a, b)
        }
        PastFormula::Or(p, q) => {
            let a = lower_formula::<S>(&**p, nodes, atoms);
            let ghost mid_nodes = nodes@;
            let ghost mid_preds = atoms.predicates@;
            let b = lower_formula::<S>(&**q, nodes, atoms);
            proof {
                lemma_dedup_push_seq_append(pre_preds, formula_leaves_seq(**p), formula_leaves_seq(**q));
                lemma_node_matches_formula_extend::<S>(
                    mid_nodes, nodes@, mid_preds, atoms.predicates@, a, **p,
                );
            }
            Node::Or(a, b)
        }
        PastFormula::Implies(p, q) => {
            let a = lower_formula::<S>(&**p, nodes, atoms);
            let ghost mid_nodes = nodes@;
            let ghost mid_preds = atoms.predicates@;
            let b = lower_formula::<S>(&**q, nodes, atoms);
            proof {
                lemma_dedup_push_seq_append(pre_preds, formula_leaves_seq(**p), formula_leaves_seq(**q));
                lemma_node_matches_formula_extend::<S>(
                    mid_nodes, nodes@, mid_preds, atoms.predicates@, a, **p,
                );
            }
            Node::Implies(a, b)
        }
        PastFormula::Once(p) => {
            let a = lower_formula::<S>(&**p, nodes, atoms);
            Node::Once(a)
        }
        PastFormula::Historically(p) => {
            let a = lower_formula::<S>(&**p, nodes, atoms);
            Node::Historically(a)
        }
        PastFormula::Since(p, q) => {
            let a = lower_formula::<S>(&**p, nodes, atoms);
            let ghost mid_nodes = nodes@;
            let ghost mid_preds = atoms.predicates@;
            let b = lower_formula::<S>(&**q, nodes, atoms);
            proof {
                lemma_dedup_push_seq_append(pre_preds, formula_leaves_seq(**p), formula_leaves_seq(**q));
                lemma_node_matches_formula_extend::<S>(
                    mid_nodes, nodes@, mid_preds, atoms.predicates@, a, **p,
                );
            }
            Node::Since(a, b)
        }
        PastFormula::Previously(p) => {
            let a = lower_formula::<S>(&**p, nodes, atoms);
            Node::Previously(a)
        }
        PastFormula::WeakPreviously(p) => {
            let a = lower_formula::<S>(&**p, nodes, atoms);
            Node::WeakPreviously(a)
        }
        PastFormula::PrevDistinct(p) => {
            let a = lower_formula::<S>(&**p, nodes, atoms);
            Node::PrevDistinct(a)
        }
    };

    let ghost before_push = nodes@;
    let id = NodeId(nodes.len());
    nodes.push(node);
    proof {
        assert(dag_valid(nodes@)) by {
            assert forall |k: int| 0 <= k < nodes@.len()
                implies #[trigger] node_operands_valid(nodes@, k)
            by {
                if k < before_push.len() {
                    assert(node_operands_valid(before_push, k));
                }
            }
        }
        assert(atoms_in_bounds(nodes@, atoms.predicates@.len() as int));
        assert forall |trace: Seq<S>, eval_fn: spec_fn(u32, S) -> bool, eval_atom: spec_fn(u32, S) -> bool, i: int|
            #[trigger] eval_agrees(atoms.predicates@, eval_fn, eval_atom) && 0 <= i < trace.len()
            implies #[trigger] satisfies_at(nodes@, id.0 as int, trace, eval_atom, i)
                == formula_satisfies_at(*tree, trace, eval_fn, i)
        by {
            match *tree {
                PastFormula::State(_) => {}
                PastFormula::Not(p) => {
                    let a = match nodes@[id.0 as int] { Node::Not(a) => a, _ => arbitrary() };
                    lemma_satisfies_at_extend(before_push, nodes@, a.0 as int, trace, eval_atom, i);
                }
                PastFormula::And(p, q) => {
                    let (a, b) = match nodes@[id.0 as int] {
                        Node::And(a, b) => (a, b),
                        _ => arbitrary(),
                    };
                    lemma_satisfies_at_extend(before_push, nodes@, a.0 as int, trace, eval_atom, i);
                    lemma_satisfies_at_extend(before_push, nodes@, b.0 as int, trace, eval_atom, i);
                }
                PastFormula::Or(p, q) => {
                    let (a, b) = match nodes@[id.0 as int] {
                        Node::Or(a, b) => (a, b),
                        _ => arbitrary(),
                    };
                    lemma_satisfies_at_extend(before_push, nodes@, a.0 as int, trace, eval_atom, i);
                    lemma_satisfies_at_extend(before_push, nodes@, b.0 as int, trace, eval_atom, i);
                }
                PastFormula::Implies(p, q) => {
                    let (a, b) = match nodes@[id.0 as int] {
                        Node::Implies(a, b) => (a, b),
                        _ => arbitrary(),
                    };
                    lemma_satisfies_at_extend(before_push, nodes@, a.0 as int, trace, eval_atom, i);
                    lemma_satisfies_at_extend(before_push, nodes@, b.0 as int, trace, eval_atom, i);
                }
                PastFormula::Once(p) => {
                    let a = match nodes@[id.0 as int] { Node::Once(a) => a, _ => arbitrary() };
                    assert forall |j: int| #[trigger] at_trace_index(trace, j) && j <= i implies
                        satisfies_at(nodes@, a.0 as int, trace, eval_atom, j)
                            == formula_satisfies_at(*p, trace, eval_fn, j)
                    by {
                        lemma_satisfies_at_extend(
                            before_push, nodes@, a.0 as int, trace, eval_atom, j,
                        );
                    }
                }
                PastFormula::Historically(p) => {
                    let a = match nodes@[id.0 as int] {
                        Node::Historically(a) => a,
                        _ => arbitrary(),
                    };
                    assert forall |j: int| #[trigger] at_trace_index(trace, j) && j <= i implies
                        satisfies_at(nodes@, a.0 as int, trace, eval_atom, j)
                            == formula_satisfies_at(*p, trace, eval_fn, j)
                    by {
                        lemma_satisfies_at_extend(
                            before_push, nodes@, a.0 as int, trace, eval_atom, j,
                        );
                    }
                }
                PastFormula::Since(p, q) => {
                    let (a, b) = match nodes@[id.0 as int] {
                        Node::Since(a, b) => (a, b),
                        _ => arbitrary(),
                    };
                    assert forall |j: int| #[trigger] at_trace_index(trace, j) && j <= i implies
                        satisfies_at(nodes@, b.0 as int, trace, eval_atom, j)
                            == formula_satisfies_at(*q, trace, eval_fn, j)
                    by {
                        lemma_satisfies_at_extend(
                            before_push, nodes@, b.0 as int, trace, eval_atom, j,
                        );
                    }
                    assert forall |k: int| #[trigger] at_trace_index(trace, k) && k <= i implies
                        satisfies_at(nodes@, a.0 as int, trace, eval_atom, k)
                            == formula_satisfies_at(*p, trace, eval_fn, k)
                    by {
                        lemma_satisfies_at_extend(
                            before_push, nodes@, a.0 as int, trace, eval_atom, k,
                        );
                    }
                    if satisfies_at(nodes@, id.0 as int, trace, eval_atom, i) {
                        let j = choose |j: int| #[trigger] at_trace_index(trace, j) && j <= i
                            && satisfies_at(nodes@, b.0 as int, trace, eval_atom, j)
                            && (forall |k: int| #[trigger] at_trace_index(trace, k) && j < k <= i
                                ==> satisfies_at(nodes@, a.0 as int, trace, eval_atom, k));
                        assert(at_trace_index(trace, j) && j <= i
                            && formula_satisfies_at(*q, trace, eval_fn, j)
                            && (forall |k: int| #[trigger] at_trace_index(trace, k) && j < k <= i
                                ==> formula_satisfies_at(*p, trace, eval_fn, k)));
                    }
                    if formula_satisfies_at(*tree, trace, eval_fn, i) {
                        let j = choose |j: int| #[trigger] at_trace_index(trace, j) && j <= i
                            && formula_satisfies_at(*q, trace, eval_fn, j)
                            && (forall |k: int| #[trigger] at_trace_index(trace, k) && j < k <= i
                                ==> formula_satisfies_at(*p, trace, eval_fn, k));
                        assert(at_trace_index(trace, j) && j <= i
                            && satisfies_at(nodes@, b.0 as int, trace, eval_atom, j)
                            && (forall |k: int| #[trigger] at_trace_index(trace, k) && j < k <= i
                                ==> satisfies_at(nodes@, a.0 as int, trace, eval_atom, k)));
                    }
                }
                PastFormula::Previously(p) => {
                    let a = match nodes@[id.0 as int] {
                        Node::Previously(a) => a,
                        _ => arbitrary(),
                    };
                    if i > 0 {
                        lemma_satisfies_at_extend(
                            before_push, nodes@, a.0 as int, trace, eval_atom, i - 1,
                        );
                    }
                }
                PastFormula::WeakPreviously(p) => {
                    let a = match nodes@[id.0 as int] {
                        Node::WeakPreviously(a) => a,
                        _ => arbitrary(),
                    };
                    if i > 0 {
                        lemma_satisfies_at_extend(
                            before_push, nodes@, a.0 as int, trace, eval_atom, i - 1,
                        );
                    }
                }
                PastFormula::PrevDistinct(p) => {
                    let a = match nodes@[id.0 as int] {
                        Node::PrevDistinct(a) => a,
                        _ => arbitrary(),
                    };
                    assert forall |j: int| 0 <= j < i implies
                        satisfies_at(nodes@, a.0 as int, trace, eval_atom, j)
                            == formula_satisfies_at(*p, trace, eval_fn, j)
                    by {
                        lemma_satisfies_at_extend(
                            before_push, nodes@, a.0 as int, trace, eval_atom, j,
                        );
                    }
                    if satisfies_at(nodes@, id.0 as int, trace, eval_atom, i) {
                        let j = choose |j: int|
                            0 <= j < i
                                && trace[j] != trace[i]
                                && (forall |m: int| j < m <= i ==> #[trigger] trace[m] == trace[i])
                                && satisfies_at(nodes@, a.0 as int, trace, eval_atom, j);
                        assert(0 <= j < i
                            && trace[j] != trace[i]
                            && (forall |m: int| j < m <= i ==> #[trigger] trace[m] == trace[i])
                            && formula_satisfies_at(*p, trace, eval_fn, j));
                    }
                    if formula_satisfies_at(*tree, trace, eval_fn, i) {
                        let j = choose |j: int|
                            0 <= j < i
                                && trace[j] != trace[i]
                                && (forall |m: int| j < m <= i ==> #[trigger] trace[m] == trace[i])
                                && formula_satisfies_at(*p, trace, eval_fn, j);
                        assert(0 <= j < i
                            && trace[j] != trace[i]
                            && (forall |m: int| j < m <= i ==> #[trigger] trace[m] == trace[i])
                            && satisfies_at(nodes@, a.0 as int, trace, eval_atom, j));
                    }
                }
            }
        }
    }
    id
}

/// Errors returned by `lower_properties` (mirrors all three validation errors
/// in `Properties::lower` at `crates/spock_engine/src/past/lower.rs:24-39`).
pub enum LowerError {
    /// Property at index `usize` contains a `Past` subformula outside top-level
    /// `Always(Past(_))`.
    InvalidPastPlacement(usize),
    /// Property at index `usize` has a `PastFormula` deeper than `depth_limit`
    /// (`128` on native, `32` on wasm32).
    DepthExceeded(usize),
    /// Property at index `usize` references a `State(fn_id)` leaf that fails
    /// `is_state_predicate`.
    InvalidPredicate(usize),
}

/// Verified output of `lower_properties` (mirrors `past::lower::Properties`).
pub struct LoweredProperties {
    pub plan: Option<MonitorPlan<u32>>,
    /// Original property indices in `props`, in the same order as `plan`'s roots.
    pub prop_indices: Vec<usize>,
    /// Deduplicated predicate `FnId`s in exact first-occurrence evaluation order.
    pub predicates: Vec<u32>,
}

/// Total AST node count across all `past_safety` properties in `props[0..up_to]`.
pub open spec fn total_past_nodes(props: Seq<Temporal>, up_to: int) -> nat
    decreases up_to,
{
    if up_to <= 0 {
        0
    } else {
        total_past_nodes(props, up_to - 1) + match props[up_to - 1].past_safety_spec() {
            Some(tree) => formula_size(tree),
            None => 0,
        }
    }
}

/// Total `State(_)` leaf count across all `past_safety` properties in `props[0..up_to]`.
pub open spec fn total_past_leaves(props: Seq<Temporal>, up_to: int) -> nat
    decreases up_to,
{
    if up_to <= 0 {
        0
    } else {
        total_past_leaves(props, up_to - 1) + match props[up_to - 1].past_safety_spec() {
            Some(tree) => formula_leaves_seq(tree).len(),
            None => 0,
        }
    }
}

/// Exact first-occurrence deduplicated predicate sequence for `props[0..up_to]`.
pub open spec fn expected_predicates(props: Seq<Temporal>, up_to: int) -> Seq<u32>
    decreases up_to,
{
    if up_to <= 0 {
        Seq::empty()
    } else {
        let prev = expected_predicates(props, up_to - 1);
        match props[up_to - 1].past_safety_spec() {
            Some(tree) => dedup_push_seq(prev, formula_leaves_seq(tree)),
            None => prev,
        }
    }
}

/// Whether property `prop` violates any of `Properties::lower`'s validation checks.
pub open spec fn prop_has_error(
    prop: Temporal,
    depth_limit: nat,
    valid_pred: spec_fn(u32) -> bool,
) -> bool {
    match prop.past_safety_spec() {
        None => prop.contains_past_spec(),
        Some(tree) => {
            formula_depth(tree) > depth_limit || !formula_predicates_valid(tree, valid_pred)
        }
    }
}

/// Lower every `always(pure-past)` property in `props` into a single shared
/// `MonitorPlan<u32>`, mirroring `Properties::lower` in
/// `crates/spock_engine/src/past/lower.rs`.
pub fn lower_properties<S, F: Fn(u32) -> bool>(
    props: &Vec<Temporal>,
    depth_limit: usize,
    is_valid_pred: &F,
    valid_pred: Ghost<spec_fn(u32) -> bool>,
) -> (res: Result<LoweredProperties, LowerError>)
    requires
        1 <= depth_limit < usize::MAX,
        forall |x: u32| is_valid_pred.requires((x,)),
        forall |x: u32, r: bool| is_valid_pred.ensures((x,), r) ==> r == valid_pred@(x),
        total_past_nodes(props@, props@.len() as int) <= usize::MAX as int,
        total_past_leaves(props@, props@.len() as int) <= u32::MAX as int,
    ensures
        // Exact validation biconditional across placement, depth, and leaf predicates.
        res is Err <==> (
            exists |p: int| 0 <= p < props@.len()
                && #[trigger] prop_has_error(props@[p], depth_limit as nat, valid_pred@)
        ),
        match res {
            Ok(lowered) => {
                &&& lowered.plan.is_some() <==> (
                    exists |p: int| 0 <= p < props@.len()
                        && #[trigger] props@[p].past_safety_spec().is_some()
                )
                // Exact first-occurrence deduplicated predicate list (no extra predicates).
                &&& lowered.predicates@ == expected_predicates(props@, props@.len() as int)
                // Lowered roots preserve source property order.
                &&& forall |r1: int, r2: int|
                    0 <= r1 < r2 < lowered.prop_indices@.len()
                        ==> lowered.prop_indices@[r1] < lowered.prop_indices@[r2]
                &&& match lowered.plan {
                    None => lowered.prop_indices@.len() == 0,
                    Some(plan) => {
                        &&& plan.wf()
                        &&& plan.roots@.len() == lowered.prop_indices@.len()
                        &&& atoms_in_bounds(plan.nodes@, lowered.predicates@.len() as int)
                        &&& forall |r: int| 0 <= r < lowered.prop_indices@.len() ==> {
                            let p = #[trigger] lowered.prop_indices@[r] as int;
                            &&& 0 <= p < props@.len()
                            &&& props@[p].past_safety_spec().is_some()
                            &&& node_matches_formula::<S>(
                                plan.nodes@,
                                plan.root_nodes@[r],
                                props@[p].past_safety_spec().unwrap(),
                                lowered.predicates@,
                            )
                        }
                        // Every `past_safety` property in `props` is lowered as some root.
                        &&& forall |p: int|
                            0 <= p < props@.len()
                                && #[trigger] props@[p].past_safety_spec().is_some()
                            ==> exists |r: int|
                                0 <= r < lowered.prop_indices@.len()
                                    && lowered.prop_indices@[r] as int == p
                    }
                }
            }
            Err(LowerError::InvalidPastPlacement(p)) => {
                &&& (p as int) < props@.len()
                &&& props@[p as int].past_safety_spec().is_none()
                &&& props@[p as int].contains_past_spec()
            }
            Err(LowerError::DepthExceeded(p)) => {
                &&& (p as int) < props@.len()
                &&& props@[p as int].past_safety_spec().is_some()
                &&& formula_depth(props@[p as int].past_safety_spec().unwrap()) > depth_limit as nat
            }
            Err(LowerError::InvalidPredicate(p)) => {
                &&& (p as int) < props@.len()
                &&& props@[p as int].past_safety_spec().is_some()
                &&& formula_depth(props@[p as int].past_safety_spec().unwrap()) <= depth_limit as nat
                &&& !formula_predicates_valid(
                    props@[p as int].past_safety_spec().unwrap(),
                    valid_pred@,
                )
            }
        },
{
    let mut nodes: Vec<Node<u32>> = Vec::new();
    let mut roots: Vec<NodeId> = Vec::new();
    let mut prop_indices: Vec<usize> = Vec::new();
    let mut atoms = AtomTable::new();

    let mut i: usize = 0;
    while i < props.len()
        invariant
            i <= props@.len(),
            1 <= depth_limit < usize::MAX,
            forall |x: u32| is_valid_pred.requires((x,)),
            forall |x: u32, r: bool| is_valid_pred.ensures((x,), r) ==> r == valid_pred@(x),
            total_past_nodes(props@, props@.len() as int) <= usize::MAX as int,
            total_past_leaves(props@, props@.len() as int) <= u32::MAX as int,
            nodes@.len() == total_past_nodes(props@, i as int),
            atoms.predicates@ == expected_predicates(props@, i as int),
            atoms.predicates@.len() <= total_past_leaves(props@, i as int),
            dag_valid(nodes@),
            atoms.inv(),
            atoms_in_bounds(nodes@, atoms.predicates@.len() as int),
            roots@.len() == prop_indices@.len(),
            forall |r: int| 0 <= r < roots@.len() ==> (roots@[r].0 as int) < nodes@.len(),
            forall |r1: int, r2: int|
                0 <= r1 < r2 < prop_indices@.len()
                    ==> prop_indices@[r1] < prop_indices@[r2],
            forall |p: int| 0 <= p < i ==>
                !#[trigger] prop_has_error(props@[p], depth_limit as nat, valid_pred@),
            forall |r: int| 0 <= r < prop_indices@.len() ==> {
                let p = #[trigger] prop_indices@[r] as int;
                &&& 0 <= p < i
                &&& props@[p].past_safety_spec().is_some()
                &&& node_matches_formula::<S>(
                    nodes@,
                    roots@[r],
                    props@[p].past_safety_spec().unwrap(),
                    atoms.predicates@,
                )
            },
            forall |p: int| 0 <= p < i && #[trigger] props@[p].past_safety_spec().is_some() ==>
                exists |r: int| 0 <= r < prop_indices@.len() && prop_indices@[r] as int == p,
        decreases props@.len() - i,
    {
        proof {
            lemma_total_past_nodes_mono(props@, i as int + 1, props@.len() as int);
            lemma_total_past_leaves_mono(props@, i as int + 1, props@.len() as int);
        }
        match props[i].past_safety() {
            None => {
                if props[i].contains_past() {
                    proof {
                        assert(prop_has_error(props@[i as int], depth_limit as nat, valid_pred@));
                    }
                    return Err(LowerError::InvalidPastPlacement(i));
                }
            }
            Some(tree) => {
                if !check_depth(tree, depth_limit) {
                    proof {
                        assert(prop_has_error(props@[i as int], depth_limit as nat, valid_pred@));
                    }
                    return Err(LowerError::DepthExceeded(i));
                }
                if !check_predicates(tree, is_valid_pred, valid_pred) {
                    proof {
                        assert(prop_has_error(props@[i as int], depth_limit as nat, valid_pred@));
                    }
                    return Err(LowerError::InvalidPredicate(i));
                }
                let ghost prev_nodes = nodes@;
                let ghost prev_preds = atoms.predicates@;
                let ghost prev_roots = roots@;
                let ghost prev_indices = prop_indices@;
                let root_id = lower_formula::<S>(tree, &mut nodes, &mut atoms);
                roots.push(root_id);
                prop_indices.push(i);
                proof {
                    assert forall |r: int| 0 <= r < prop_indices@.len() implies {
                        let p = #[trigger] prop_indices@[r] as int;
                        &&& 0 <= p < i + 1
                        &&& props@[p].past_safety_spec().is_some()
                        &&& node_matches_formula::<S>(
                            nodes@,
                            roots@[r],
                            props@[p].past_safety_spec().unwrap(),
                            atoms.predicates@,
                        )
                    } by {
                        if r < prev_indices.len() {
                            let p = prev_indices[r] as int;
                            assert(prop_indices@[r] as int == p);
                            assert(roots@[r] == prev_roots[r]);
                            lemma_node_matches_formula_extend::<S>(
                                prev_nodes,
                                nodes@,
                                prev_preds,
                                atoms.predicates@,
                                prev_roots[r],
                                props@[p].past_safety_spec().unwrap(),
                            );
                        }
                    }
                    assert forall |p: int|
                        0 <= p < i + 1 && #[trigger] props@[p].past_safety_spec().is_some()
                        implies exists |r: int|
                            0 <= r < prop_indices@.len() && prop_indices@[r] as int == p
                    by {
                        if p == i as int {
                            assert(prop_indices@[prev_indices.len() as int] as int == p);
                        } else {
                            let r = choose |r: int|
                                0 <= r < prev_indices.len() && prev_indices[r] as int == p;
                            assert(prop_indices@[r] as int == p);
                        }
                    }
                }
            }
        }
        i = i + 1;
    }

    let plan = if !roots.is_empty() {
        proof {
            let p0 = prop_indices@[0] as int;
            assert(0 <= p0 < props@.len() && props@[p0].past_safety_spec().is_some());
        }
        // Because `dag_valid(nodes@)` and every `roots@[r].0 < nodes@.len()`,
        // `MonitorPlan::new` is guaranteed to return `Ok` (proven by
        // `MonitorPlan::new`'s biconditional postcondition in `past_monitor.rs`).
        match MonitorPlan::new(nodes, &roots) {
            Ok(plan) => Some(plan),
            Err(_) => unreached(),
        }
    } else {
        None
    };

    Ok(LoweredProperties {
        plan,
        prop_indices,
        predicates: atoms.predicates,
    })
}

proof fn lemma_total_past_nodes_mono(props: Seq<Temporal>, a: int, b: int)
    requires
        0 <= a <= b <= props.len(),
    ensures
        total_past_nodes(props, a) <= total_past_nodes(props, b),
    decreases b - a,
{
    if a < b {
        lemma_total_past_nodes_mono(props, a, b - 1);
    }
}

proof fn lemma_total_past_leaves_mono(props: Seq<Temporal>, a: int, b: int)
    requires
        0 <= a <= b <= props.len(),
    ensures
        total_past_leaves(props, a) <= total_past_leaves(props, b),
    decreases b - a,
{
    if a < b {
        lemma_total_past_leaves_mono(props, a, b - 1);
    }
}

fn main() {}

} // verus!
