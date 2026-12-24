#!/usr/bin/env bash
# scripts/compiler-growth.sh [<tree>] [<base>] [<tip>]: the three-uses rule (AGENTS.md Layers), checked on a change against
# <base> (origin/main) up to <tip> (HEAD). A change that widens the language, a new rewrite rule anywhere (sugar/, extensions/, the types
# module, a library file) or a new file in wax/core, wax/kernel, wax/sugar or wax/extensions, passes only when the
# change's commit messages say why with one line:
#   uses: <a>, <b>, <c>      three different libraries (or programs) that use the mechanism, the asking one included
#   spec: wiki/<page>.md     a form of the language that wiki page specifies (sugar for the language itself)
# Exit 1 names each new rule or file and the missing line; rules and files already on <base> never block.
# scripts/compiler-growth.sh --measures [<since>] [<tree>]: the plan's sizes (notes/coc-plan.md 5.3), never a gate: the
# compiler's lines by the plan's count against its ballpark, the census's and the self-compile's ceilings with every raise
# of them since <since> (default: 2026-11-27), the files the plan deletes that are still there, and the uses of each bridge
# between typing's types and the kernel's (notes/audit/s7-finish-plan.md L1: they only go down)
set -uo pipefail
GUARDED_FILES=(wax/core wax/kernel wax/sugar wax/extensions)
RULE_SOURCES=(wax lib)
REQUIRED_USES=3

BALLPARK_LINES=17000
PLAN_PARTS=(wax/core wax/kernel wax/types wax/sugar wax/compiler.wax wax/nodes.wax)
# ceiling name, the file holding it, its line's start
CEILINGS=("census size nodes:test/wax/ratchet_census.sh:SIZE_NODES=" "self-compile instructions:test/wax/test_self.sh:SELF_COMPILE_INSTRUCTIONS=")
# files the plan deletes (notes/coc-plan.md, audit R5): each needs a step that removes it
PLANNED_DELETIONS=(wax/core/analyze/letters.wax wax/core/analyze/fits.wax wax/core/analyze/conditions.wax wax/core/analyze/matching.wax)
DEFAULT_SINCE="2026-11-27"
# the bridges the one elaborator deletes (notes/audit/s7-finish-plan.md L1)
BRIDGES=(kernel_type value_headed kernel_headed kernel_value entered_type kernel_settled)
# the only files that name the fact of the term a node holds, as code: the rules file and the stage defining it
# (notes/audit/s7-finish-plan.md K3)
TERM_HOMES=(wax/core/analyze/terms.wax wax/core/stage.wax)

if [ "${1:-}" = "--help" ]; then sed -n '2,/^set /p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 0; fi
if [ "${1:-}" = "--measures" ]; then
	since=${2:-$DEFAULT_SINCE}
	cd "${3:-.}" || exit 2
	lines=$(git -c core.quotepath=off ls-files "${PLAN_PARTS[@]}" | grep '\.wax$' | xargs cat | wc -l | tr -d ' ')
	echo "compiler: $lines lines by the plan's count, ballpark $BALLPARK_LINES ($((lines - BALLPARK_LINES)) over)"
	for ceiling in "${CEILINGS[@]}"; do
		IFS=: read -r name file start <<<"$ceiling"
		echo "$name: $(grep -m1 "^$start" "$file" | sed "s/^$start//") now; raises since $since (commit, old -> new):"
		# each commit that changed the ceiling, oldest first, kept where the new value is higher than the old
		git log --since="$since" --reverse --first-parent --diff-merges=first-parent --no-patch --format=%h -G"^$start" -- "$file" | while read -r commit; do
			now=$(git show "$commit:$file" | sed -n "s/^$start//p" | head -1)
			before=$(git show "$commit^:$file" 2>/dev/null | sed -n "s/^$start//p" | head -1)
			[ -n "$before" ] && [ "$now" -gt "$before" ] && echo "  $commit $before -> $now"
		done
	done
	for file in "${PLANNED_DELETIONS[@]}"; do [ -f "$file" ] && echo "planned deletion without a step: $file stays ($(wc -l <"$file" | tr -d ' ') lines)"; done
	# a bridge's uses: the lines naming it, its definition's not counted
	for bridge in "${BRIDGES[@]}"; do echo "bridge $bridge: $(git grep -hw "$bridge" -- wax | grep -vc "^$bridge(") uses"; done
	exit 0
fi

tree=${1:-.}
base=${2:-origin/main}
tip=${3:-HEAD}
cd "$tree" || exit 2
range="$base...$tip"

# a rule is new when its head (the pattern before =>) is added and no removed rule had that head: a rewritten
# template, a moved or reworded rule is no growth. A rule is a declaration, `rule <pattern> => <template>` at the line's
# start; a variable named rule, `rule = Rule(…)`, is none
new_rules=$(git diff --unified=0 "$range" -- "${RULE_SOURCES[@]}" | awk '
	/^\+\+\+ / { file = substr($0, 7); next }
	/^[+-]rule[[:space:]]+[^=:[:space:]].*=>/ {
		sign = substr($0, 1, 1); line = substr($0, 2)
		head = line; sub(/[[:space:]]*=>.*/, "", head)
		if (sign == "-") removed[head] = 1; else { added[head] = file ": " line; order[++count] = head }
	}
	END { for (i = 1; i <= count; i++) if (!(order[i] in removed)) print added[order[i]] }')
new_files=$(git diff --name-only --diff-filter=A "$range" -- "${GUARDED_FILES[@]}")
# a split or a move is no growth: a new file counts only when it holds a code line no file of the change gave up
# (comments, blank lines and `use` lines are a split's own)
fresh_in_new=$(git diff --unified=0 "$range" -- "${GUARDED_FILES[@]}" | awk -v new_files="$(tr '\n' ' ' <<<"$new_files")" '
	BEGIN { split(new_files, names, " "); for (i in names) is_new["b/" names[i]] = 1 }
	/^--- / { next }
	/^\+\+\+ / { file = substr($0, 5); next }
	/^-/ { removed[substr($0, 2)]++; next }
	/^\+/ { if (file in is_new) added[++count] = substr($0, 2) }
	END {
		for (i = 1; i <= count; i++) {
			line = added[i]; if (removed[line] > 0) { removed[line]--; continue }
			code = line; sub(/^[[:space:]]+/, "", code)
			if (code != "" && code !~ /^#/ && code !~ /^use /) fresh++
		}
		print fresh + 0
	}')
[ "$fresh_in_new" -eq 0 ] && new_files=""
# only the kernel's rule functions make a judgement (notes/theory.md "Rules every file keeps"), so a Checked found is one
# the rules concluded
# only_in <pattern> <what> <file>...: fails naming each code line outside these files that matches the pattern
only_in() {
	local pattern=$1 what=$2; shift 2
	local found
	found=$(git grep -n -E "$pattern" "$tip" -- 'wax/*.wax' "${@/#/:!}" | grep -v -E '^[^:]+:[^:]+:[0-9]+:[[:space:]]*#')
	[ -z "$found" ] || { echo "FAIL only $* $what:"; echo "$found"; exit 1; }
}
only_in '(^|[^A-Za-z_])Checked\(' "make a judgement, the kernel's rule functions" wax/kernel/typing.wax
only_in '(\(|, )TERM[,)]' "name TERM, the term a node holds" "${TERM_HOMES[@]}"
[ -z "$new_rules$new_files" ] && exit 0

messages=$(git log --format=%B "$base..$tip")
spec=$(grep -m1 -E '^spec: wiki/[^ ]+\.md' <<<"$messages" | sed 's/^spec: //')
uses=$(grep -m1 -E '^uses: ' <<<"$messages" | sed 's/^uses: //' | tr ',' '\n' | sed 's/^ *//; s/ *$//' | grep -v '^$' | sort -u)
used_by=$(grep -c . <<<"$uses")

# the wiki is its own clone in the main checkout only (a worktree has none): pages are looked up there
wiki_home=$(dirname "$(git rev-parse --path-format=absolute --git-common-dir)")
[ -n "$spec" ] && [ ! -d "$wiki_home/wiki" ] && { echo "FAIL no wiki clone at $wiki_home/wiki to check '$spec' against"; exit 1; }
[ -n "$spec" ] && [ -f "$wiki_home/$spec" ] && exit 0
[ "$used_by" -ge "$REQUIRED_USES" ] && exit 0

echo "FAIL this change widens the language without saying who needs it (AGENTS.md Layers, the three-uses rule):"
[ -n "$new_rules" ] && sed 's/^/  new rule  /' <<<"$new_rules"
[ -n "$new_files" ] && sed 's/^/  new file  /' <<<"$new_files"
[ -n "$spec" ] && echo "  spec: $spec is no page of $wiki_home/wiki (its own clone, pannous/wax.wiki)"
[ -n "$uses" ] && echo "  uses: names $used_by, $REQUIRED_USES needed"
echo "  add to a commit message 'uses: <a>, <b>, <c>' ($REQUIRED_USES different libraries using it, the asking one included)"
echo "  or 'spec: wiki/<page>.md' (a language form that page specifies); else write it as plain wax in the library"
exit 1
