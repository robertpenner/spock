# Verus Verification Findings Log

Running log of potential bugs, unchecked preconditions, and specification or test gaps surfaced while formally verifying `spock_engine` modules with Verus.

Severity scale:
- **Bug**: Confirmed incorrect behavior on valid input.
- **Latent / Contract Risk**: Sound under current callers, but relies on an unchecked invariant or implicit caller contract that would fail silently or panic if a future caller violates it.
- **Spec / Test Gap**: Implementation is correct, but tests or documentation understate or misstate the actual contract.

---

## `crates/spock_engine/src/past.rs` (`formal/verus/past_monitor.rs`)

### 1. `MonitorPlan::label` does not validate `MonitorBits` length (Latent / Contract Risk — Resolved)
- **Location**: `crates/spock_engine/src/past.rs:146-148`, `crates/spock_engine/src/past.rs:70-72`
- **Observation**: `MonitorPlan::advance` checks `assert_eq!(previous.0.len(), self.bit_count.div_ceil(64))` (`past.rs:140`), ensuring `previous` matches the plan's bitset width. `MonitorPlan::label` had no corresponding check and indexed directly into `self.0[index / 64]` via `MonitorBits::get`.
- **Consequence**: Passing a `MonitorBits` created by a different `MonitorPlan` with fewer words panicked with an out-of-bounds slice index; passing one with the same or more words silently read the wrong slot.
- **Surfaced by**: Proving index safety in `MonitorPlan::label` required `bits.words@.len() == word_count(self.bit_count)` as an explicit precondition.
- **Resolution**: Added `assert_eq!(bits.0.len(), self.bit_count.div_ceil(64));` to `MonitorPlan::label` in `crates/spock_engine/src/past.rs` (matching `advance`) and a `#[should_panic]` regression test (`label_rejects_mismatched_monitor_bits`) in `crates/spock_engine/src/past/tests.rs`.

### 2. Bitwise stutter-idempotence test excludes `PrevDistinct` (Spec / Test Gap — Resolved)
- **Location**: `crates/spock_engine/src/past/tests.rs:107-116`
- **Observation**: `bitwise_idempotence_for_the_proved_monitor_fragment` calls `formulas(2, false, false)`, excluding both raw previous (`Previously` / `WeakPreviously`) and `PrevDistinct`.
- **Consequence**: The test suite did not cover `PrevDistinct` under whole-state bitwise stutter-idempotence, even though `MonitorPlan::advance` is bitwise stutter-idempotent for the entire fragment without `Previously` or `WeakPreviously`, including `PrevDistinct` (proved in `formal/verus/past_monitor.rs` via `lemma_advance_stutter_idempotent`). Two distinct properties are easy to conflate here:
  - A `PrevDistinct` node's own truth value is always unchanged on a `UserStep::Stutter` step (it retains `previous[i]`), regardless of whether its operand contains `Previously` or `WeakPreviously`.
  - Whole-packed-state (`MonitorBits`) bitwise stutter-idempotence holds when the entire plan DAG excludes `Previously` and `WeakPreviously`; if any `Previously` or `WeakPreviously` node appears anywhere in the plan (inside `PrevDistinct`'s operand or as a separate subformula), that node's retained bit can change on a stutter step even though `PrevDistinct`'s own bit stays fixed.
- **Resolution**: Added `bitwise_idempotence_including_prev_distinct` in `crates/spock_engine/src/past/tests.rs` exercising `formulas(2, false, true)` across all prefixes through length 4.

---

## `crates/spock_engine/src/past/product.rs` (`formal/verus/past_product.rs`)

### 3. `partition_point` assumes `Graph::successors` is sorted and has no self-edges (Latent / Contract Risk)
- **Location**: `crates/spock_engine/src/past/product.rs:63-66`
- **Observation**: To iterate successors in deterministic state-ID order with the implicit stutter edge `*from` inserted in sorted position, `check` computes:
  ```rust
  let others = graph.successors(*from);
  let at = others.partition_point(|to| to < from);
  for to in others[..at].iter().copied().chain([*from]).chain(others[at..].iter().copied()) {
  ```
- **Consequence**: `slice::partition_point` performs binary search and requires `others` to be partitioned by `to < from`. If a `Graph` ever had unsorted adjacency lists, `partition_point` would still visit every element of `others` (so soundness/completeness would hold), but deterministic exploration order would break. If a `Graph` ever included a self-edge `(*from, *from)` in `others`, `*from` would be visited twice (redundant work, though deduplicated by `seen`).
- **Verification of current callers**: Checked `crates/spock_engine/src/live.rs:67-96`: `Graph::new` explicitly strips `s == t`, calls `sort_unstable()`, and deduplicates each state's slice. No bug today, but `Graph::successors` relies on `Graph::new` upholding this invariant with no debug assertion at the consumer site.
- **Surfaced by**: Modeling `Graph` in `formal/verus/past_product.rs` required explicitly stating what `Graph::wf()` guarantees about `adj`.

### 4. `past::product::check` relies on callers to prevent partial-graph, POR, and COI reductions (Latent / Contract Risk)
- **Location**: `crates/spock_engine/src/past/product.rs:41-55`, `crates/spock_engine/src/search.rs:1173`, `crates/spock_engine/src/search.rs:1294`, `crates/spock_engine/src/por.rs:45-53`, `crates/spock_ir/src/coi.rs:63-68`
- **Observation**: `check_model` refuses `symmetry`, `view`, `constraints`, `step_constraints`, and `fairness` because those alter the reachable graph or merge distinct user states. Soundness and completeness of `past::product::check` also depend on three additional conditions that `check_model` cannot see from `&Model` alone:
  1. The base graph was not truncated by a state or depth budget.
  2. Partial-order reduction (POR) did not omit interleavings.
  3. Cone-of-Influence (COI) dead-field projection did not merge two unequal user states (which would turn a `UserStep::Change` into a `UserStep::Stutter` for `PrevDistinct`).
- **Verification of current callers**: Checked all three in the current codebase:
  1. `search.rs:1294` only runs `search.temporal(...)` when `outcome == Outcome::Ok` (budget-stopped searches do not produce `Outcome::Ok`).
  2. `por.rs:47` disables POR whenever `!m.properties.is_empty()`.
  3. `coi.rs:67` disables COI whenever any property is not `temporal_is_state_only` (which excludes `Past`).
- **Consequence**: No bug today, but all three invariants are enforced in separate crates/modules (`spock_ir::coi`, `spock_engine::por`, `spock_engine::search`) rather than near `past::product::check`. If a future optimization enables POR or COI for `Past` properties without guarding `PrevDistinct` / interleaving sensitivity, `past::product::check` would silently accept the reduced graph and could miss violations or misclassify `Change` as `Stutter`.
- **Surfaced by**: `formal/verus/past_product.rs` proves soundness, minimality, and completeness *relative to the supplied `Graph` and `initial` slice* (`valid_prefix(graph, initial@, trace)`). That the supplied `graph` is the complete user-state transition graph, that state IDs preserve whole-state identity (so `from == to` matches `UserStep::Stutter`), and that `check_model` rejects unsupported model features are outside the Verus proof and rely on the caller-side invariants audited above.

### 5. `MonitorBits` structural equality depends on canonical zeroed padding bits (Verified Invariant)
- **Location**: `crates/spock_engine/src/past.rs:66-76`, `crates/spock_engine/src/past.rs:156`, `crates/spock_engine/src/past/product.rs:97-100`
- **Observation**: `Product::seen` deduplicates `(u32, MonitorBits)` using Rust's derived `PartialEq`/`Eq`/`Hash` on `Box<[u64]>`, comparing full 64-bit words rather than only the `bit_count` active bits.
- **Verification**: Proved in `formal/verus/past_monitor.rs` (`MonitorBits::wf` / `lemma_bits_match_trace_congr` in `past_product.rs`) that `MonitorPlan::observe` always zero-initializes all words and only sets indices `< bit_count`, so trailing padding bits in the last `u64` are always 0 and word equality is equivalent to active-bit equality. Worth preserving if `MonitorBits` is ever mutated in place or pooled across steps.

---

## `crates/spock_engine/src/past/lower.rs` (`formal/verus/past_lower.rs`)

### 6. Unchecked `usize as u32` cast when interning atom indices (Latent / Contract Risk)
- **Location**: `crates/spock_engine/src/past/lower.rs:42`
- **Observation**: `lower` assigns each newly interned `FnId` the index `past.predicates.len() as u32` with no bounds check.
- **Consequence**: Safe in practice because `spock_ir::FnId` is itself backed by `u32` and `HashMap::entry` deduplicates predicates, so `predicates.len()` cannot exceed `2^32` (and at `2^32 - 1` the final index is `u32::MAX`). Still, safety depends on `FnId`'s global cardinality rather than a local check.
- **Surfaced by**: Proving `AtomTable::intern` in `formal/verus/past_lower.rs` required bounding `total_past_leaves(props@, props@.len()) <= u32::MAX` (separately from `total_past_nodes(props@, props@.len()) <= usize::MAX`), which guarantees `predicates.len() < u32::MAX` before every insertion.

### 7. `MonitorPlan::new` error path in `Properties::lower` is unreachable (Verified Invariant)
- **Location**: `crates/spock_engine/src/past/lower.rs:51-54`
- **Observation**: `Properties::lower` constructs the plan with `MonitorPlan::new(nodes, &roots).map_err(|err| Error::new(format!("invalid past monitor plan: {err:?}")).at(program.model.span))?`.
- **Verification**: Proved unreachable in `formal/verus/past_lower.rs` (`lower_properties` discharges the `Err(_)` branch with `unreached()`): for modeled lowering outputs satisfying the node/leaf capacity preconditions, postorder lowering preserves `dag_valid(nodes@)` and every pushed root satisfies `root.0 < nodes@.len()`, which matches the exact `Ok` biconditional proved for `MonitorPlan::new` in `past_monitor.rs`.

---

## `crates/spock_engine/src/branch.rs` (`formal/verus/branch_ctl.rs`)

### 8. `Check::ranks` universal (`AF`) countdown and `NEVER` sentinel assumptions (Latent / Contract Risk)
- **Location**: `crates/spock_engine/src/branch.rs:137-138`, `crates/spock_engine/src/branch.rs:169-203`, `crates/spock_engine/src/live.rs:73-89`, `crates/spock_engine/src/live.rs:130-136`
- **Observation**:
  1. When `all == true` (`AF` / `Inevitably`), `ranks` initializes `left[s] = self.next.successors(s).len()` (counting outgoing edges) and decrements `left[i] -= 1` once per edge in `self.prev.successors(t)` as each `t` is popped. Because `Graph::reverse` (`live.rs:130-136`) copies every edge with matching multiplicity, duplicate edges in both `next` and `prev` stay balanced; the actual countdown risk is mismatched edge multiplicities between `next` and `prev` (e.g., deduplicated `next` paired with non-deduplicated `prev` or vice versa).
  2. `ranks` computes `ranks[i] = ranks[t as usize] + 1` and uses `NEVER = u32::MAX` as the unranked sentinel. A chain of `u32::MAX` states has maximum finite rank `u32::MAX - 1 < NEVER`, so aliasing `NEVER` or wrapping requires `u32::MAX + 1` states (impossible with `u32` state IDs `0..u32::MAX`, though `ranks` takes a `usize`-indexed slice).
- **Verification of current callers**: `Graph::new` (`crates/spock_engine/src/live.rs:73-89`) strips self-edges, sorts, and deduplicates adjacency lists, and `Graph::reverse` (`live.rs:130-136`) preserves edge multiplicity.
- **Surfaced by**: Proving `ranks_exact` in `formal/verus/branch_ctl.rs` uses the sufficient preconditions `Graph::wf()` (irreflexive, duplicate-free adjacency, and `num_states < u32::MAX`) and `is_reverse_of`, from which pigeonhole (`ranks[u] <= queue_pos < num_states < NEVER`) proves both overflow freedom and `ranks[i] != NEVER`.

### 9. `Check::decide` and `Check::failure` index `ranks` / `truth` with `initial` state IDs without bounds checks (Latent / Contract Risk)
- **Location**: `crates/spock_engine/src/branch.rs:277`, `crates/spock_engine/src/branch.rs:281`, `crates/spock_engine/src/branch.rs:314-315`, `crates/spock_engine/src/branch.rs:320`, `crates/spock_engine/src/branch.rs:325`
- **Observation**: Unlike `past::product::check` (which explicitly checks `initial` bounds and returns an error), `Check::decide` and `Check::failure` index `ranks[s as usize]` and `truth[s as usize]` directly for every `s` in `initial`.
- **Consequence**: Passing an out-of-bounds state ID in `initial` panics with an index-out-of-bounds error. Safe under current callers (`search.rs` constructs `initial` from IDs interned into the same `Graph`).
- **Surfaced by**: Proving `Check::decide` and `Check::failure` in `formal/verus/branch_ctl.rs` required `forall |i| initial@[i] < self.next.num_states` as an explicit precondition.

### 10. `.expect(...)` panics in `Check::shortest` and `Check::avoiding` are unreachable (Verified Invariant)
- **Location**: `crates/spock_engine/src/branch.rs:262`, `crates/spock_engine/src/branch.rs:350`
- **Observation**:
  - `Check::shortest` unwraps `.expect("a step toward a ranked target")` when descending from `ranks[s]` to `ranks[s] - 1`.
  - `Check::avoiding` unwraps `.expect("a step that avoids the AF goal within the remaining budget")` when stepping from a state with `!within(ranks[s], budget)` to a successor with `!within(ranks[t], next_budget)`.
- **Verification**: Both `.expect(...)` branches are proved unreachable (`unreached()`) in `formal/verus/branch_ctl.rs`:
  - `ranks_exact` guarantees that every state `s` with `0 < ranks[s] < NEVER` in EF mode has at least one successor `t` with `ranks[t] == ranks[s] - 1`.
  - `ranks_exact` in AF mode guarantees that if every successor of a non-deadlock state `s` satisfied `within(ranks[t], next_budget)`, then `ranks[s]` would satisfy `within(ranks[s], budget)`, contradicting the loop invariant.

---

## `crates/spock_engine/src/live.rs` (`formal/verus/live_graph.rs`)

### 11. `Graph::new` and `Graph::reverse` assume non-self endpoint bounds, pre-dedup non-self edge count `<= u32::MAX`, and `states <= u32::MAX` (Latent / Contract Risk)
- **Location**: `crates/spock_engine/src/live.rs:74-109` (`Graph::new`), `crates/spock_engine/src/live.rs:121-140` (`Graph::reverse`, specifically `for s in 0..n as u32` at line 132), guarded by caller `crates/spock_engine/src/search.rs:1653-1656`
- **Observation**:
  1. `Graph::new(states, steps)` skips self-edges (`if s != t` at `live.rs:76` and `live.rs:86`), so out-of-range self-edges such as `Graph::new(1, &[(9, 9)])` are discarded without panicking. For non-self edges (`s != t`), `Graph::new` indexes `start[s as usize + 1] += 1` directly and never checks `t < states`. An out-of-range non-self `s` panics immediately in `Graph::new`, while an out-of-range non-self `t` survives `Graph::new` and later panics in `Graph::reverse` when indexing `start[t as usize + 1]`.
  2. `Graph::new` stores bucket counts and prefix sums in `Vec<u32>` (`start[s as usize + 1] += 1`, `start[s + 1] += start[s]`) **before** deduplication. Even when the final deduplicated CSR fits in `u32`, a duplicate-heavy `steps` slice with more than `u32::MAX` non-self entries overflows `u32` (panicking in debug builds or silently wrapping in release builds).
  3. `Graph::reverse` iterates `for s in 0..n as u32` (`live.rs:132`). On 64-bit targets, `n == u32::MAX` does not truncate (`0..u32::MAX` visits every state), whereas `n == 2^32` (`u32::MAX as usize + 1`) truncates `n as u32` to `0`, skipping the scatter loop entirely and leaving `succ` zero-filled (fabricating bogus edges such as `0 -> 0` for `1 -> 0`). Downstream CTL (`branch_ctl.rs`) separately requires the stricter `n < u32::MAX` so finite BFS ranks never collide with `NEVER = u32::MAX`.
- **Consequence**: Safe under the production search pipeline because `crates/spock_engine/src/search.rs:1653-1656` guards `ids.len() >= u32::MAX as usize || self.steps.len() >= u32::MAX as usize` (preventing both the `2^32` truncation in `Graph::reverse` and CTL's `NEVER` collision) and interns all state IDs `< states`. Any direct caller passing untrusted, `>= 2^32`-state, or duplicate-heavy edge lists relies on these unchecked preconditions.
- **Surfaced by**: Proving `Graph::new` and `Graph::reverse` in `formal/verus/live_graph.rs` required `states <= u32::MAX`, `states < usize::MAX`, `forall |k| steps[k].0 != steps[k].1 ==> steps[k].0 < states && steps[k].1 < states`, and `count_non_self(steps@, steps@.len()) <= u32::MAX`; bridging into `formal/verus/branch_ctl.rs` adds `states < u32::MAX`.

### 12. `Graph::new` + `Graph::reverse` discharge `branch_ctl.rs`'s `Graph::wf()` and `is_reverse_of` boundary inside Verus (Verified Invariant)
- **Location**: `crates/spock_engine/src/live.rs:56-173`, `formal/verus/live_graph.rs`, `formal/verus/branch_ctl.rs` (`Graph::from_csr`, `build_ctl_graphs`)
- **Verification**:
  - `formal/verus/live_graph.rs` (`66 verified, 0 errors` standalone) proves that:
    - `Graph::new` produces a valid CSR (`start[0] == 0`, monotone `start`, `start[states] == succ.len()`) whose every row is strictly increasing (sorted, duplicate-free), irreflexive (`t != s`), and in-range (`t < states`), and whose edge relation equals the exact set of distinct non-self pairs in `steps`.
    - `Graph::reverse` (mirroring `for s in 0..n as u32`) produces a valid CSR whose rows are strictly increasing and irreflexive without re-sorting, and satisfies `rev.has_edge(t, s) <==> self.has_edge(s, t)`.
    - `Graph::steps` (`partition_point(|&to| to < s)`) inserts the stutter self-loop `s` in exact sorted order, yielding a strictly increasing sequence containing `self.row(s)` union `{s}` and matching `Graph::step` (`partition_point` index lookup).
  - `formal/verus/branch_ctl.rs` imports `live_graph.rs` (`134 verified, 0 errors` end-to-end) and verifies `Graph::from_csr` (projecting `live_graph::Graph::successors_vec(s)`, excluding stutter) and `build_ctl_graphs` (calling `live_graph::Graph::new`, `csr.reverse()`, and `Graph::from_csr` on both), discharging `fwd.wf()`, `rev.is_reverse_of(&fwd)`, and exact edge correspondence with `steps` inside Verus whenever `states < u32::MAX`.



