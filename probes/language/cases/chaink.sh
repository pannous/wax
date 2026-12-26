#!/usr/bin/env bash
# recompiles a draft module and all it stands on that is older than its sources, in order: chain.sh <module>
cd "$(dirname "$0")/checker"
declare -A seen
visit() {
	[[ ${seen[$1]} || ! -f $1.lean ]] && return
	seen[$1]=1
	local need stale=
	for need in $(sed -n 's/^import \([a-z_0-9]*\)$/\1/p' "$1.lean"); do
		visit "$need"
		[[ $need.olean -nt $1.olean ]] && stale=1
	done
	[[ $stale || ! -f $1.olean || $1.lean -nt $1.olean ]] || return
	echo "-- $1"
	LEAN_PATH=/Volumes/Worktrees/language-proof/data/lean/wasmpi/.lake/build/lib/lean:. lean -R . -o "$1.olean" "$1.lean" 2>&1 | cut -c1-300 | grep -v linter | grep -A20 'error\|rests' | head -40
}
visit "$1"
