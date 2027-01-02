# Repository workflow — pinned contributor directives

> Pinned contributor workflow — applies to every change in this
> repository. Keep this pin and the matching pins at the top of
> `AGENTS.md` and `CONTRIBUTING.md` in sync. This file records the
> public, scrubbed wording only.

## Issue self-claiming and routing

- Work is tracked with standardized, neutral GitHub labels only:
  `priority:p0` / `priority:p1` / `priority:p2`,
  `complexity:core` / `complexity:high` / `complexity:medium` /
  `complexity:low`, `target:*`, `status:ready`, and
  `status:in-progress`.
- Two tiers, kept explicit:
  - Stronger/primary reviewers own `complexity:core` and
    `complexity:high` issues. They proactively split oversized
    `complexity:core` / `complexity:high` issues into clean,
    independently verifiable `complexity:medium` /
    `complexity:low` sub-issues, and hold full authority to inspect
    any open pull request or in-progress issue, preempt or take
    over a stalled `status:in-progress` issue or pull request, or
    terminate stalled or low-quality work at any time, always
    preserving all session logs.
  - Local/smaller contributors self-claim `status:ready`
    `complexity:low` and `complexity:medium` issues by priority
    (`p0` > `p1` > `p2`) — scoped proofs, helper lemmas, split
    subtasks, upstream integrations and wiring, CI and tests,
    documentation and architecture decisions, and hygiene.
- Anti-starvation fallback: if no `complexity:low` /
  `complexity:medium` issue is ready, claim a clearly scoped
  sub-slice of a `complexity:high` issue (file or link the
  sub-slice cleanly). Always skip `complexity:core` issues under
  this fallback.
- Proactively split oversized `complexity:high` / `complexity:core`
  issues into clean, independently verifiable
  `complexity:medium` / `complexity:low` sub-issues so no
  contributor ever starves.
- Mark a claimed issue `status:in-progress` before starting it and
  return it to `status:ready` if you yield it.
- Yield cleanly and move to the next `status:ready` item; never
  overwrite or fight a branch or pull request already updated by
  a reviewer or a higher-priority fix — sync `main` cleanly and
  take the next item instead.

## Pull requests

- One worktree only: use the single checkout of this repository.
  Never create a second clone, a copied tree, or a private source
  copy.
- Never push directly to `main`. All changes go through pull
  requests with independent review and green CI. Never merge your
  own pull request.
- Keep pull requests small and buildable, with imperative commit
  subjects. Run the affected checks before opening the pull
  request and wait for all CI jobs to pass on the latest revision.
- Commit changes as they land. Do not revert merged commits.

## Verification

- No proof shortcuts: no `sorry`, `admit`, `axiom`, `opaque`,
  `native_decide`, or `bv_decide`, no vacuous proofs, and no
  extra `sha256sum` download gates.
- Use `LAKE_JOBS=1 LEAN_NUM_THREADS=1` for Lean builds.
- Run `verification/check.sh`, `cargo test --workspace`, and
  `cargo clippy --workspace --all-targets -- -D warnings` before
  opening a pull request; run the full test scripts named in
  `CONTRIBUTING.md` for the surface you touched.

## Daily audit

- Publish a daily engineering audit under
  `docs/reviews/YYYY-MM-DD/audit.md` (UTC date), summarizing the
  verification state and open work. Keep the audit strictly
  factual: no internal paths, hostnames, personal names, or
  e-mail addresses.

## Confidentiality

- Public files — code, documentation, issues, pull requests, and
  commits — must not mention internal tooling, internal paths or
  hosts, or personal names or e-mail addresses. Describe tooling
  only by what it produces (for example, "developed with local
  models").
