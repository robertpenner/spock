# Fork Workflow (`robertpenner/spock`)

This repository is a fork of [`leostera/spock`](https://github.com/leostera/spock). It keeps `main` as a clean upstream mirror and maintains fork enhancements on `dev` until upstream adopts them.

Active fork enhancements and their upstream-PR status are tracked in pinned issue [#8](https://github.com/robertpenner/spock/issues/8).

## Override of upstream `AGENTS.md`

Upstream's [`AGENTS.md`](./AGENTS.md) instructs contributors and agents to commit directly to `main` with no feature branches and push `origin main`. **Do not follow that rule in this fork.**

- Never commit, merge, or push fork changes to `main`.
- Always branch fork work from `dev` and open pull requests targeting `dev`.
- Keep fork workflow documentation out of upstream's `AGENTS.md` (update `FORK.md` instead) so rebasing `dev` onto `main` never conflicts with upstream edits to `AGENTS.md`.

## Branch topology and merge policy

| Branch | Role | Policy |
| --- | --- | --- |
| `main` | Clean upstream mirror of `leostera/spock:main` | Fast-forward only from `upstream/main`. Never commit or merge fork work here. |
| `dev` | Fork default branch (`robertpenner/spock`) | Linear patch queue of fork enhancements on top of `main`. Updated via squash-merged PRs and rebased onto `main` on upstream syncs. |
| Topic branches | Short-lived feature, fix, or docs branches | Branched from `dev` for fork PRs, or from `main` when preparing a clean PR for `leostera/spock`. |

Repository settings on `robertpenner/spock`:

- Default branch: `dev` (new PRs default to `dev`, and `Closes #N` auto-closes fork issues on merge).
- Merge method: **Squash and merge** only (merge commits and rebase merges are disabled). Each landed PR becomes one linear commit on `dev`.

## Fork-only paths

These paths belong only to this fork and must be omitted from any PR opened against `leostera/spock`:

- `FORK.md`
- `.github/copilot-instructions.md`
- `CLAUDE.md`
- `AFK_RUNS/`

## Syncing `main` and rebasing `dev` onto upstream

Run syncs between PR batches when possible, so open PRs targeting `dev` do not need to be rebased mid-review.

One-time local setup:

```bash
git remote add upstream https://github.com/leostera/spock.git
git config rerere.enabled true
```

Sync `main` to `upstream/main` and replay `dev` on top of it:

```bash
# 1. Fast-forward main to upstream/main
git fetch upstream main
git branch -f main upstream/main
git push origin main

# 2. Rebase dev onto main and update origin/dev safely
git switch dev
git rebase main
git push --force-with-lease origin dev
```

Once `leostera/spock` merges an upstreamed patch, `git rebase main` drops matching commits automatically (when patch-ids match) and leaves only unmerged enhancements in `git log --oneline main..dev`.

If an open feature branch or worktree was branched from an older `dev` commit (`<old-dev-sha>`), move it onto the rebased `dev` with:

```bash
git rebase --onto dev <old-dev-sha> <feature-branch>
```

> **Codespaces credential note:** If running inside a Codespace whose default credential helper is scoped to a different repository (for example `robertpenner/penner`), pass `-c credential.helper= -c 'credential.helper=!gh auth git-credential'` to `git push`.

## Extracting a clean PR for `leostera/spock`

Because PRs squash-merge into `dev`, a single `dev` commit can include fork-only files such as `AFK_RUNS/`. Strip fork-only paths when opening a PR against `leostera/spock:main`:

```bash
git switch -c upstream/<slug> main
git cherry-pick -n <dev-sha>
git reset HEAD -- FORK.md .github/copilot-instructions.md CLAUDE.md AFK_RUNS 2>/dev/null || true
rm -rf FORK.md .github/copilot-instructions.md CLAUDE.md AFK_RUNS
git diff --cached --stat
git commit
```

Record the upstream PR link in [#8](https://github.com/robertpenner/spock/issues/8). After upstream merges it and the next rebase drops the commit from `dev`, move its entry to the adopted section of `#8`.
