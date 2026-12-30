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
# cloud runs on origin: ran <name> <days ago> [<commit>] reports that commit tested, the main one where none is given
baseline=$(git -C "$RUN/main" rev-parse main) later=$(git -C "$RUN/main" rev-parse local-only)
pushed() { git -C "$RUN/main" push -q origin "$1:refs/heads/$2"; }
ran() {
	local blob tree
	blob=$(printf '# Cloud landing suite\n\n- Branch: %s, %.7s, "test: a run"; first parent 0123456\n' "$1" "${3:-$baseline}" | git -C "$RUN/main" hash-object -w --stdin)
	tree=$(printf '100644 blob %s\treport.md\n' "$blob" | git -C "$RUN/main" mktree)
	pushed "$(GIT_COMMITTER_DATE="$(($(date +%s) - $2 * 86400)) +0000" git -C "$RUN/main" commit-tree "$tree" -m 'test: a report')" "cloud-results/$1"
}
for name in "done" moved running; do pushed "$baseline" "land-cloud-$name"; pushed "$baseline" "cloud-claim/land-cloud-$name"; done
pushed "$later" land-cloud-moved
ran land-cloud-done 0
ran land-cloud-moved 0
ran land-cloud-landed 3
ran land-cloud-local-only-2 3
(cd "$RUN/main" && bash "$SCANNER") > "$RUN/listed.txt"
on_origin() { git -C "$RUN/origin.git" show-ref --verify --quiet "refs/heads/$1"; }
gone() { ! on_origin "$1"; }
holds "a finished cloud run's branch is listed" grep -Fx "  land-cloud-done" "$RUN/listed.txt"
holds "and stays without --remove" on_origin land-cloud-done
(cd "$RUN/main" && bash "$SCANNER" --remove) > "$RUN/removed.txt"
holds "with --remove a reported run's branch goes" gone land-cloud-done
holds "its claim too" gone cloud-claim/land-cloud-done
holds "its new report stays" on_origin cloud-results/land-cloud-done
holds "a branch pushed on since its report stays" on_origin land-cloud-moved
holds "a run without a report stays" on_origin land-cloud-running
holds "so does its claim" on_origin cloud-claim/land-cloud-running
holds "a report of 3 days goes" gone cloud-results/land-cloud-landed
holds "and is kept as a tag" git -C "$RUN/origin.git" show refs/tags/archive/cloud-results/land-cloud-landed:report.md
holds "a report that stays gets no tag" test "$(git -C "$RUN/origin.git" tag | grep -c cloud-results)" = 1
holds "but stays while its branch waits to land" on_origin cloud-results/land-cloud-local-only-2
# a branch of a day, local and on origin, is archived once and listed with its tag
printf 'forgotten example\n' > "$RUN/main/forgotten.wax"
git -C "$RUN/main" switch -q -c forgotten
git -C "$RUN/main" add forgotten.wax
GIT_COMMITTER_DATE="$(($(date +%s) - 86400)) +0000" git -C "$RUN/main" commit -qm 'test: a forgotten example'
git -C "$RUN/main" push -q origin forgotten
git -C "$RUN/main" switch -q main
(cd "$RUN/main" && bash "$SCANNER" --remove) > "$RUN/archived.txt"
holds "a branch unmerged for a day goes" gone forgotten
holds "its commit is kept as a tag" git -C "$RUN/origin.git" show refs/tags/archive/forgotten:forgotten.wax
holds "one tag for its local and its remote copy" test "$(git -C "$RUN/origin.git" tag | grep -c forgotten)" = 1
holds "the list at the end names it once, with its tag" test "$(sed -n '/^archived with commits/,$p' "$RUN/archived.txt" | grep -c '^  forgotten  +1  archive/forgotten  ')" = 1
# a working base stays however old, and is listed once nobody has committed to it for days
base_made() {
	local tip
	tip=$(GIT_COMMITTER_DATE="$(($(date +%s) - $2 * 86400)) +0000" git -C "$RUN/main" commit-tree "forgotten^{tree}" -p main -m "test: $1")
	git -C "$RUN/main" branch "$1" "$tip"
	pushed "$1" "$1"
}
git -C "$RUN/main" branch forgotten "$(git -C "$RUN/origin.git" rev-parse archive/forgotten)"
base_made wip-resting 4
base_made wip-moving 1
(cd "$RUN/main" && bash "$SCANNER" --remove) > "$RUN/bases.txt"
holds "a working base of days stays on origin" on_origin wip-resting
holds "and locally" git -C "$RUN/main" show-ref --verify --quiet refs/heads/wip-resting
holds "it is listed for review" grep -Fx "  origin/wip-resting  +1  4 days" "$RUN/bases.txt"
holds "one of yesterday is not" test "$(sed -n '/^working bases/,/^finished/p' "$RUN/bases.txt" | grep -c wip-moving)" = 0
holds "and stays too" on_origin wip-moving
printf 'fixtures retained in %s\n' "$RUN"
