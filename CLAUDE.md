# Fork Instructions (`robertpenner/spock`)

This repository is the `robertpenner/spock` fork of `leostera/spock`. Follow [`FORK.md`](./FORK.md) for branch, sync, and pull-request rules.

In particular, **override upstream [`AGENTS.md`](./AGENTS.md)'s "direct to `main`" rule**:

- Keep `main` clean as a fast-forward mirror of `upstream/main` (`leostera/spock`). Never commit or push fork work to `main`.
- Branch fork work from `dev` (the default branch) and open PRs targeting `dev` (squash-and-merge only).
- Put fork workflow changes in `FORK.md` (not `AGENTS.md`) so rebasing `dev` onto `main` stays conflict-free.
- Exclude `FORK.md`, `.github/copilot-instructions.md`, `CLAUDE.md`, and `AFK_RUNS/` when extracting PRs for `leostera/spock`.
- Track enhancements awaiting upstream adoption in pinned issue `robertpenner/spock#8`.
