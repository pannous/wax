#!/usr/bin/env bash
# the drafts of the checker theorem kept on a branch of their own, the working branch untouched
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
BRANCH=wip-checker-theorem
export GIT_INDEX_FILE="$PWD/probes/language/drafts.index"
git read-tree HEAD
git add -f probes/language/cases/reach/*.lean probes/language/cases/knot/*.lean probes/language/blocks_next/knot/*.lean probes/language/blocks_next/*.sh probes/language/blocks_next/*.py probes/language/blocks_after/knot/*.lean probes/language/blocks_after/*.sh probes/language/blocks_after/*.py probes/language/blocks.wax probes/language/export_blocks.sh probes/language/exporter.wax probes/language/short.py probes/language/cycles.py probes/language/cases/*.sh probes/language/cases/*.py probes/language/bridge_brief.md probes/language/keep_drafts.sh
tree=$(git write-tree)
commit=$(git commit-tree "$tree" -p HEAD -m "chore: drafts of the checker theorem")
git push --force-with-lease origin "$commit:refs/heads/$BRANCH" 2>&1 | tail -4
