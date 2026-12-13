# Fork Instructions (`robertpenner/spock`)

This checkout is the `robertpenner/spock` fork of `leostera/spock`. Read [`FORK.md`](../FORK.md) before making commits, creating branches, or opening pull requests.

## Mandatory overrides to upstream `AGENTS.md`

Upstream's [`AGENTS.md`](../AGENTS.md) tells agents to commit directly to `main` with no feature branches and push `origin main`. **Never do that in this fork:**

- `main` is a clean fast-forward mirror of `upstream/main` (`leostera/spock`). Never commit, merge, or push fork changes to `main`.
- `dev` is the default branch of `robertpenner/spock`. Branch fork work from `dev` and open pull requests targeting `dev`.
- Pull requests on `robertpenner/spock` use **Squash and merge** only.
- Do not edit upstream's `AGENTS.md` for fork workflow rules; keep fork instructions in `FORK.md`, `.github/copilot-instructions.md`, and `CLAUDE.md` so `git rebase main` stays conflict-free.
- Exclude fork-only paths (`FORK.md`, `.github/copilot-instructions.md`, `CLAUDE.md`, `AFK_RUNS/`) from any PR prepared for `leostera/spock`.
- Track fork enhancements pending upstream adoption in pinned issue `robertpenner/spock#8`.
