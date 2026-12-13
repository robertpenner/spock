# AFK Run — Layer 1 numeric characterization tests (#1 parent, #2–#5)

**Status:** active

**Branch:** `1-layer1-numeric-characterization` (in `/workspaces/spock`, `robertpenner/spock`)

**Pull request:** `robertpenner/spock#6` (https://github.com/robertpenner/spock/pull/6, draft)

**Started:** 2026-12-13 04:01:45 UTC

**Goal:** Land runnable, passing Layer 1 characterization and baseline tests across `spock-trace`, `spock_types`, `spock_ir`, `spock_report`, and `spock_smt` in `robertpenner/spock` to expose known floating-point and rational defects for Maxim without changing production behavior.

**Execution:** sequential.

**Verified integration head:** `b8fab14` (Slices 1–3 `#2`, `#3`, `#4` integrated and verified).

### Slice progress

| Issue | Slice | Status | Blocked by / reason | Integration commit | Verification |
| --- | --- | --- | --- | --- | --- |
| #2 | JS trace sanitizer drops & signed-zero mismatch | integrated/verified | | `40d2b6d` | `npm run typecheck` (exit 0); `npm test` in `plugins/npm/spock-trace` (20 passed, 0 failed) |
| #3 | Trace JSON signed-zero rejection & f16/f8 double rounding | integrated/verified | | `efd59bc` | `cargo test -p spock_ir -p spock_report -p spock_types --lib` (26 passed, 0 failed); full `--no-fail-fast` (149 passed, 2 pre-existing `specs/ddmin.spock` failures in `spock_types/tests/lower.rs`) |
| #4 | SMT `ToInt` refusal, `Rational` overflow divergence & Maxim binary64 baselines | integrated/verified | | `b8fab14` | `cargo test -p spock_smt --test hof_float_text_soundness` (14 passed, 0 failed on Z3 4.8.12; cvc5 not installed) |
| #5 | SMT `parse_float` decoding gaps & missing width validation | ready | | | |

### Verification evidence

- Baseline (`a2afcc2`):
  - `plugins/npm/spock-trace`: `npm test` — 18 passed, 0 failed.
  - `crates/spock_smt`: `cargo test -p spock_smt --test hof_float_text_soundness` — 10 passed, 0 failed.
- Slice 1 (`#2`, `40d2b6d`):
  - `plugins/npm/spock-trace`: `npm run typecheck` — exit 0.
  - `plugins/npm/spock-trace`: `npm test` — 20 passed, 0 failed (adds 2 characterization tests covering `sanitizeState` omission, strict `TraceBuilder` unsafe-integer `RangeError` for `1e20`/`Number.MAX_VALUE`, `observeEmitter` false pass on `{ x: 1e20 }` against `1.0`, and `-0` vs `-0.0` divergence exit code 14).
  - Operational note: test 16 (`daemon: true`) spawns `/workspaces/spock/target/release/spock daemon serve`; stopping it via `spock daemon stop` after test runs prevents stale-socket hangs on subsequent runs.
- Slice 2 (`#3`, `efd59bc`):
  - `cargo test -p spock_ir -p spock_report -p spock_types --lib` — 26 passed, 0 failed (16 `spock_ir`, 6 `spock_report`, 4 `spock_types`).
  - `cargo test --no-fail-fast -p spock_ir -p spock_report -p spock_types` — 149 passed, 2 pre-existing failures in `crates/spock_types/tests/lower.rs` (`every_spec_line_fits_in_100_columns` on `specs/ddmin.spock:47`, `every_model_of_every_spec_lowers` on `specs/ddmin.spock:577` from upstream commit `7adc6f6`).
  - Note: `cargo-clippy` is not installed in the container toolchain.
- Slice 3 (`#4`, `b8fab14`):
  - `cargo test -p spock_smt --test hof_float_text_soundness` — 14 passed, 0 failed (10.64s, Z3 4.8.12; `cvc5` not installed so `solvers()` ran Z3).

### Recovery

Not resumed (fresh run).

### Publication at stop or handoff

**Published head:** pending.

**Unverified checkpoint:** none.

**Remaining local work:** active run in progress.

### Final series review

**Base/head:** pending.

**Contracts:** `robertpenner/spock#1`, `#2`, `#3`, `#4`, `#5`.

**Evidence:** pending.

**Findings:** pending until reviewed.

**Remaining blockers:** pending.

**Completed:** pending.

**Duration:** pending.

**Final verification:** pending.

**Result:** pending.

**Pre-existing unrelated failure(s):** `crates/spock_types/tests/lower.rs` (`every_spec_line_fits_in_100_columns` at `specs/ddmin.spock:47` and `every_model_of_every_spec_lowers` at `specs/ddmin.spock:577`, introduced in upstream `7adc6f6`).
