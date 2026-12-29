#!/usr/bin/env bash
# the wiki's library page as scripts/library-page.sh writes it, for a small library and a page of the test's own
tree=$(cd "$(dirname "$0")/../.." && pwd -P)
source "$tree/test/native/checks.sh"

mkdir -p "$tree/data/library-page" || exit 1
scratch=$(mktemp -d "$tree/data/library-page/check.XXXXXX") || exit 1
trap 'rm -rf "$scratch"' EXIT
mkdir "$scratch/lib"
printf '# The module lined:\n#   its second line\nword := 1\n# a comment of the word\n' >"$scratch/lib/lined.wax"
printf '/* The module blocked:\n   its second line. */\nword := 1\n/* a comment of the word */\n' >"$scratch/lib/blocked.wax"
printf '# The laws of blocked\n' >"$scratch/lib/blocked.laws.wax"
printf '# The proofs of blocked\n' >"$scratch/lib/blocked.proof.wax"
page="$scratch/page.md"
written() { bash "$tree/scripts/library-page.sh" --lib "$scratch/lib" --page "$page" 2>&1; }

printf 'By hand.  \n' >"$page"
expected=$(printf '%s\n' 'By hand.  ' '' '<!-- generated below by scripts/library-page.sh -->  ' '' '## Module headers  ' '' \
	'### blocked  ' '' 'The module blocked:  ' 'its second line.  ' '' \
	'### lined  ' '' 'The module lined:  ' '  its second line  ')
written
check 'the page holds the header of each module, in either comment form, and no laws or proofs' "$(cat "$page")" "$expected"
written
check 'the page written again stays the same' "$(cat "$page")" "$expected"
exit "$failures"
