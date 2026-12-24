#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
SCANNER=${1:-$ROOT/scripts/branches.sh}
# holds <name> <command>...: the outcome named, once the command finds it; the first that fails ends the test, red
holds() { local name=$1; shift; "$@" >/dev/null && echo "✓ $name" || { echo "✗ $name"; exit 1; }; }
mkdir -p "$ROOT/data/branch-review"
RUN=$(mktemp -d "$ROOT/data/branch-review/run.XXXXXX")
git init -q --bare "$RUN/origin.git"
git init -q -b main "$RUN/main"
git -C "$RUN/main" remote add origin "$RUN/origin.git"
printf 'baseline\n' > "$RUN/main/example.txt"
git -C "$RUN/main" add example.txt
git -C "$RUN/main" commit -qm 'test: baseline example'
git -C "$RUN/main" push -q -u origin main
git -C "$RUN/main" worktree add -q -b fresh "$RUN/fresh worker" main
printf 'uncommitted example\n' > "$RUN/fresh worker/example.wax"
git -C "$RUN/main" worktree add -q --detach "$RUN/detached worker" main
printf 'uncommitted proof\n' > "$RUN/detached worker/proof.lean"
git -C "$RUN/main" worktree add -q -b local-only "$RUN/local worker" main
printf 'committed example\n' > "$RUN/local worker/kept.wax"
git -C "$RUN/local worker" add kept.wax
git -C "$RUN/local worker" commit -qm 'test: preserve a local example'
git -C "$RUN/main" worktree add -q --detach "$RUN/detached commit" main
printf 'committed proof\n' > "$RUN/detached commit/kept.lean"
git -C "$RUN/detached commit" add kept.lean
git -C "$RUN/detached commit" commit -qm 'test: preserve a detached proof'
(cd "$RUN/main" && bash "$SCANNER") > "$RUN/report.txt"
holds "a branch with uncommitted source is listed for review" grep -F "REVIEW fresh  $RUN/fresh worker: uncommitted source" "$RUN/report.txt"
holds "its untracked file is named" grep -F '?? example.wax' "$RUN/report.txt"
holds "a detached worktree with uncommitted source is listed for review" grep -F "REVIEW detached  $RUN/detached worker: uncommitted source" "$RUN/report.txt"
holds "the detached worktree's untracked file is named" grep -F '?? proof.lean' "$RUN/report.txt"
holds "a branch with commits not on main is listed for review" grep -F 'REVIEW local-only  +1: commits not on main' "$RUN/report.txt"
holds "a detached commit not on main is listed" grep -F "  +1  $RUN/detached commit: commits not on main" "$RUN/report.txt"
holds "the branch's uncommitted file is kept" test -f "$RUN/fresh worker/example.wax"
holds "the detached worktree's uncommitted file is kept" test -f "$RUN/detached worker/proof.lean"
holds "the local branch is kept" git -C "$RUN/main" show-ref --verify --quiet refs/heads/local-only
printf 'fixtures retained in %s\n' "$RUN"
