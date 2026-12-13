# Verus Proofs for `spock_engine`

Standalone [Verus](https://github.com/verus-lang/verus) verification modules for core Rust state-machine algorithms in `spock`.

## Modules

### `past_monitor.rs`

Verifies the pure-past LTL online monitor automaton from [`crates/spock_engine/src/past.rs`](../../crates/spock_engine/src/past.rs) (`MonitorBits` and `MonitorPlan`) against direct bounded-quantifier finite-prefix trace semantics (matching [`formal/TypedTLA/TypedTLA/Past.lean`](../TypedTLA/TypedTLA/Past.lean)).

Verified properties (44 obligations, 0 errors, 0 `assume` / `admit` / `external_body`):

1. **Bit-packed storage safety & extensionality (`MonitorBits`)**
   - `MonitorBits::empty`, `get`, and `set` never panic or go out of bounds, preserve all other bit positions (non-interference), and keep unused high bits in the final `u64` word zeroed.
   - `lemma_monitor_bits_ext`: two well-formed `MonitorBits` with identical bit readings at all `0..bit_count` have identical underlying `Vec<u64>` word arrays (`a.words@ == b.words@`), enabling bitwise equality (`==`) for stutter-idempotence.

2. **Plan validation & slot bijection (`MonitorPlan::new`)**
   - Exact biconditional acceptance: `MonitorPlan::new` returns `Ok` if and only if `dag_valid(nodes@)` holds (every operand index is strictly less than its node index) and every root index is in bounds (`r < nodes.len()`). `Err(PlanError::InvalidRoot)` and `Err(PlanError::InvalidOperand)` carry concrete violating indices.
   - Every node read from the prior step (`Once`, `Historically`, `Since`, `Previously`, `WeakPreviously`, `PrevDistinct`) is retained, and assigned bit slots form a bijection between retained nodes and `0..bit_count` (in-bounds, injective, and surjective).

3. **One-step temporal recurrence soundness**
   - `lemma_once_recurrence`, `lemma_historically_recurrence`, `lemma_since_recurrence`, and `lemma_prev_distinct_recurrence` prove that the online 1-step latch recurrences match the full bounded-quantifier trace semantics on arbitrary finite traces.

4. **Online monitor soundness & error provenance (`initialize`, `advance`, `label`)**
   - `MonitorPlan::initialize` produces `MonitorBits` whose every retained slot matches `satisfies_at(..., 0)`.
   - `MonitorPlan::advance` preserves the `bits_match_trace` invariant across every step `i - 1 -> i` (for both `UserStep::Change` and `UserStep::Stutter`) and matches the trace's actual state transition (`trace[i - 1] == trace[i]` iff `UserStep::Stutter`).
   - `initialize` and `advance` return `Err(e)` only when `atom(&a)` actually returned `Err(e)` for some `Node::Atom(a)` in the plan.
   - `MonitorPlan::label` returns the exact `satisfies_at` truth value for every root formula.

5. **Bitwise stutter-idempotence (`lemma_advance_stutter_idempotent`)**
   - For any stutter-invariant DAG (no `Previously` or `WeakPreviously`), `lemma_stutter_preserves_truth` proves that repeating the current state (`trace[i] == trace[i - 1]`) preserves `satisfies_at` for all nodes, including `PrevDistinct`.
   - `lemma_advance_stutter_idempotent` lifts that to the executable `MonitorPlan::advance`: advancing with `UserStep::Stutter` leaves the packed `MonitorBits` word array bitwise identical (`next.words@ == previous.words@`).

### `past_product.rs`

Verifies the `always(pure_past)` product-automaton safety checker from [`crates/spock_engine/src/past/product.rs`](../../crates/spock_engine/src/past/product.rs) (`Graph`, `Product`, `check`, `discover`, `trace`), importing `past_monitor.rs` and composing with its verified monitor specs and recurrence lemmas.

Verified properties (36 obligations in `past_product.rs`, 80 total across both modules, 0 errors, 0 `assume` / `admit` / `external_body`):

1. **Counterexample soundness & shortest-prefix minimality**
   - Every `Ok(Some(Failure { root, states }))` returns a valid finite execution prefix `states` of `graph` starting in `initial` (including explicit stutter self-loops) whose final step falsifies `plan`'s `root` formula (`!satisfies_at(..., states.len() - 1)`).
   - **Shortest-prefix minimality**: every valid finite execution prefix `shorter` with `shorter.len() < states.len()` satisfies every root in `plan` at its final step (proved via BFS depth monotonicity in `Product::inv` and `lemma_bounded_all_roots_hold`).

2. **Safety completeness (relative to the supplied `Graph` and `initial`)**
   - Every `Ok(None)` implies that every valid finite execution prefix of any length `>= 1` in `graph` starting in `initial` (including arbitrary stuttering at every state) satisfies every root in `plan` at its final step.

3. **State-ID-ordered successor traversal**
   - `expand_product_node` inserts the stutter edge `from` at the partition point `at` in `graph.adj[from]` (`others[..at]`, then `from`, then `others[at..]`), matching the production traversal order in `crates/spock_engine/src/past/product.rs`.

4. **Parent-chain trace reconstruction (`Product::trace`)**
   - Terminates by strict decrease on parent indices and reconstructs the exact finite execution prefix witnessed by the product BFS.

5. **Exact error postconditions**
   - `Err(ProductError::InitialOutOfBounds(bad))` is returned if and only if some `initial[k] >= graph.num_states`, and `bad` is an out-of-bounds element of `initial`.
   - `Err(ProductError::AtomError(e))` is witnessed by `atom_error_witness`: `atom(st, &a)` returned `Err(e)` for some valid state `st < graph.num_states` and some `Node::Atom(a)` in `plan`.
   - `Err(ProductError::ProductLimitExceeded(lim))` implies `lim == limit`, and `Product::discover` returns it only when `nodes.len() >= limit`.

### `past_lower.rs`

Verifies AST-to-DAG lowering and property validation from [`crates/spock_engine/src/past/lower.rs`](../../crates/spock_engine/src/past/lower.rs), [`crates/spock_ir/src/past.rs`](../../crates/spock_ir/src/past.rs), and [`crates/spock_ir/src/probability.rs`](../../crates/spock_ir/src/probability.rs) (`PastFormula`, all `Temporal` constructors, `Temporal::past_safety`, `Temporal::contains_past`, `check_depth`, `check_predicates`, `AtomTable`, `lower_formula`, `lower_properties`), importing `past_monitor.rs` and composing with its verified `MonitorPlan::new` and `satisfies_at` specs.

Verified properties (28 obligations in `past_lower.rs`, 72 total across `past_lower.rs` + `past_monitor.rs`, 0 errors, 0 `assume` / `admit` / `external_body`), assuming `total_past_nodes <= usize::MAX` and `total_past_leaves <= u32::MAX`:

1. **Exact AST-to-DAG trace semantic preservation (`lower_formula`, `lower_properties`)**
   - Every lowered root node `r` evaluates via `MonitorPlan`'s `satisfies_at` to the exact same boolean value as direct recursive `formula_satisfies_at` over the source `PastFormula` AST on every finite trace and every index `0 <= i < trace.len()`.
   - Lowering multiple `always(pure-past)` properties into one shared DAG preserves all previously lowered roots' semantics (`lemma_node_matches_formula_extend`) and preserves source property ordering (`prop_indices` strictly increasing).

2. **`MonitorPlan::new` error path unreachable**
   - Postorder lowering maintains `dag_valid(nodes@)` and `root.0 < nodes@.len()`, discharging the `Err(_)` arm of `MonitorPlan::new(nodes, &roots)` with `vstd::pervasive::unreached()` (matching the `.map_err(...)?` return at `crates/spock_engine/src/past/lower.rs:51-54`).

3. **Exact validation & eligibility biconditional**
   - Models all `Temporal` constructors (`State`, `Step`, `Branch`, `Probability`, `Not`, `Always`, `Eventually`, `Any`, `All`, `Implies`, `LeadsTo`, variadic `And`/`Or`, `Past`) and all three validation checks in `Properties::lower`:
     - `Err(LowerError::InvalidPastPlacement(p))` when `props[p]` contains `Past` outside top-level `Always(Past(_))`.
     - `Err(LowerError::DepthExceeded(p))` when an `Always(Past(tree))` property exceeds `depth_limit` (`128` native / `32` wasm).
     - `Err(LowerError::InvalidPredicate(p))` when an `Always(Past(tree))` property within `depth_limit` references a leaf failing `is_valid_pred`.
   - `lower_properties` returns `Err` if and only if some property fails one of those checks; on `Ok(lowered)`, `lowered.plan.is_some()` holds if and only if at least one property matches `Always(Past(_))`, and every such property appears as a root in `lowered.plan`.

4. **Exact first-occurrence predicate deduplication (`AtomTable`)**
   - `AtomTable::intern` leaves `predicates` unchanged on hit and appends `fn_id` on miss (`dedup_push_one`).
   - `lower_properties` produces the exact first-occurrence deduplicated leaf sequence (`expected_predicates`), ensuring no extraneous predicates are ever evaluated, while keeping all `Node::Atom` indices in bounds.

### `branch_ctl.rs`

Verifies the CTL branching-time model checker from [`crates/spock_engine/src/branch.rs`](../../crates/spock_engine/src/branch.rs) (`Check::{with_fair_cycles, reach_ranks, ranks, unary, truth, shortest, avoiding, failure, decide}`) against direct recursive CTL semantics (`reaches_in`, `reaches_any`, `reaches_bound`, `unary_satisfies`, `branch_satisfies`), importing `live_graph.rs` to discharge its CSR graph preconditions inside Verus.

Verified properties (68 obligations in `branch_ctl.rs`, 134 total across `branch_ctl.rs` + `live_graph.rs`, 0 errors, 0 `assume` / `admit` / `external_body`):

1. **Exact EF & AF rank computation (`Check::ranks`, `Check::reach_ranks`)**
   - **EF mode (`all == false`)**: `ranks[s]` equals the exact minimum number of steps to reach `target` (or `NEVER = u32::MAX` iff `target` is unreachable from `s`), with finite `ranks[s] < num_states < NEVER` and overflow-free `ranks[t] + 1` proved via pigeonhole.
   - **AF mode (`all == true`)**: `ranks[s]` equals the exact minimum layered universal admission depth (or `NEVER` iff `s` can avoid `target` indefinitely via a deadlock or cycle), using `left[s]` countdown over duplicate-free transpose adjacency lists.
   - **`Check::reach_ranks`**: applies `fair_states` filtering for `PossiblyFair` (when configured) and leaves `Possibly` unfiltered.

2. **Exact CTL evaluation (`Check::unary`, `Check::truth`)**
   - `Check::unary` matches `unary_satisfies` at every state for all six unary path operators (`PossiblyNext`, `Possibly`, `PossiblyFair`, `Inevitably`, `Always`, `PotentiallyAlways`).
   - `Check::truth` matches `branch_satisfies` at every state for arbitrary nested `BranchFormula` trees (`State`, `Not`, `And`, `Or`, `Implies`, `Paths`).

3. **Unreachable `.expect(...)` & witness/counterexample guarantees (`Check::shortest`, `Check::avoiding`)**
   - `Check::shortest` discharges `.expect("a step toward a ranked target")` with `unreached()`, returns a valid path from `start` of exact length `ranks[start] + 1` ending in `target` with strictly decreasing ranks and no earlier `target` state.
   - `Check::avoiding` discharges `.expect("a step that avoids the AF goal within the remaining budget")` with `unreached()`, returns a valid `target`-free path from `start` terminating in either an `End::Cycle(to)` lasso back-edge, an `End::Deadlock` state with no successors, or an `End::Diagnostic` path of length `k + 1` exhausting step budget `k`.

4. **End-to-end decision soundness, completeness, and minimality (`Check::failure`, `Check::decide`)**
   - `Decision::Holds` / `Decision::Witness` is returned if and only if `branch_satisfies` holds at every state in `initial`.
   - For `Possibly(k)` / `PossiblyFair(k)` with non-empty `initial`, `Decision::Witness` returns a shortest valid reachability path across all initial states (within budget `k` and ending in a fair target for `PossiblyFair`).
   - For `Always(k)` failures, `Decision::Fails` returns a shortest bad-state prefix across all initial states; for `Inevitably(k)` failures, it returns a valid avoiding path (`Cycle`, `Deadlock`, or budget-exhausted `Diagnostic`); for all other failures, it returns a failing initial state.

5. **Verified CSR-to-CTL bridge (`Graph::from_csr`, `build_ctl_graphs`)**
   - Composes directly with `live_graph.rs`: projects `live_graph::Graph::successors_vec(s)` (excluding stutter) into `branch_ctl::Graph::adj[s]` for both `live_graph::Graph::new` and `live_graph::Graph::reverse`, proving `fwd.wf()`, `rev.is_reverse_of(&fwd)`, and exact edge equivalence with the input non-self `steps` whenever `states < u32::MAX`.

### `live_graph.rs`

Verifies the compressed-sparse-row (CSR) transition graph from [`crates/spock_engine/src/live.rs`](../../crates/spock_engine/src/live.rs) (`Graph::new`, `Graph::successors_vec`, `Graph::reverse`, `Graph::steps`, `Graph::step`), composed directly into `branch_ctl.rs`.

Verified properties (66 obligations, 0 errors, 0 `assume` / `admit` / `external_body`):

1. **CSR construction, sorting, and in-place compaction (`Graph::new`)**
   - Counting-sort bucketing by source (skipping self-edges `s == t` before indexing, so endpoint range bounds are required only for non-self edges), per-bucket insertion sort (`sort_slice`), and in-place deduplication (`dedup_sorted_into`) produce a valid CSR (`Graph::wf()`, for `states <= u32::MAX` and `states < usize::MAX`) with strictly increasing, irreflexive, in-range rows.
   - Exact edge relation: `g.has_edge(s, t)` holds if and only if `(s, t)` with `s != t` occurs in `steps`.

2. **CSR transpose (`Graph::reverse`)**
   - Counting-sort transpose (mirroring production `for s in 0..n as u32`) preserves strict row ordering and irreflexivity without re-sorting, and satisfies `rev.has_edge(t, s) <==> self.has_edge(s, t)` for all `0 <= s, t < states`.

3. **Sorted stutter insertion (`Graph::steps`, `Graph::step`)**
   - `Graph::partition_point_row` computes the unique split index where `row[..at] < s < row[at..]`, so `Graph::steps(s)` returns a strictly increasing sequence containing `self.row(s) ∪ {s}` and `Graph::step(s, k)` indexes that exact sequence.

### Proof Boundary (What Remains Outside Verus)

- `past_product.rs` proves soundness, minimality, and completeness **relative to the supplied `Graph` and `initial` slice**. That the supplied graph is complete (no state/depth budget truncation, no POR, no COI dead-field projection), that state IDs preserve whole-state identity, and that `check_model` enforces model eligibility are outside the Verus proof (see `FINDINGS.md` §4).
- `branch_ctl.rs` composes with `live_graph.rs` (`build_ctl_graphs`) to discharge `fwd.wf()` and `rev.is_reverse_of(&fwd)` from raw `(states, steps)` when `states < u32::MAX`, non-self endpoints are `< states`, and non-self pre-dedup count is `<= u32::MAX` (enforced in production by `crates/spock_engine/src/search.rs:1653-1656`). Valid `initial` IDs, an `atom` callback defined on the function IDs occurring in `formula` (`formula_uses_atom`), and the supplied `fair_states` mask (Tarjan SCC in `live.rs`) remain outside `branch_ctl.rs`.
- These files are standalone Verus models that mirror `crates/spock_engine/src/past.rs`, `crates/spock_engine/src/past/lower.rs`, `crates/spock_engine/src/past/product.rs`, `crates/spock_engine/src/branch.rs`, and `crates/spock_engine/src/live.rs` rather than compiling the production crate directly; correspondence between the Rust crate and the Verus models is maintained by inspection (in particular, `live_graph.rs` models Rust's `slice::sort_unstable` with insertion sort `sort_slice`, `slice::partition_point` with binary search `partition_point_row`, and `Graph::successors` / `Graph::steps` borrows and iterators with eager `Vec` copies).

### `FINDINGS.md`

Running log of potential bugs, unchecked preconditions, and specification or test gaps surfaced during verification.

## Running Verification

```bash
# Verify past_monitor.rs standalone (44 verified, 0 errors)
verus --triggers-mode silent formal/verus/past_monitor.rs

# Verify past_lower.rs + past_monitor.rs end-to-end (72 verified, 0 errors)
verus --triggers-mode silent --rlimit 20 formal/verus/past_lower.rs

# Verify past_product.rs + past_monitor.rs end-to-end (80 verified, 0 errors)
verus --triggers-mode silent --rlimit 20 formal/verus/past_product.rs

# Verify live_graph.rs standalone (66 verified, 0 errors)
verus --triggers-mode silent --rlimit 20 formal/verus/live_graph.rs

# Verify branch_ctl.rs + live_graph.rs end-to-end (134 verified, 0 errors)
verus --triggers-mode silent --rlimit 20 formal/verus/branch_ctl.rs
```
