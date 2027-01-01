#!/usr/bin/env bash
# what a second kernel computes on counts by itself is what wax's own definitions of the words give, proven by Lean of the
# definitions as wax writes them, for every two counts
source "$(dirname "$0")/compile.sh"
command -v lean >/dev/null || { skipped "the count words are Lean's own" "no lean on PATH"; exit $failures; }
wax=$(tools_built) || exit 1
cd "$stage" || exit 1
echo 'law halved(n: nat): n + 7 / 2 == 3 + n' >counts.laws.wax
"$wax" verify --lean counts.lean counts.laws.wax >/dev/null 2>&1
# the words on counts stand first, before what is proved of them
{
	sed '/^theorem «·at_most_same»/,$d' counts.lean
	echo "end Wax"
	cat "$tree/wax/proofs/language/laws/counts_agree.lean"
	for word in add subtract multiply power divide remainder equals at_most; do echo "#print axioms Wax.${word}_is"; done
} >agree.lean
said=$(lean agree.lean 2>&1)
check "each of the eight words is the function of Lean's a second kernel computes" \
	"$(grep -cE "^'Wax\.[a-z_]+_is' (does not depend on any axioms|depends on axioms: \[propext(, Quot.sound)?\])$" <<<"$said") $(grep -ciE "error|sorry" <<<"$said")" "8 0"
exit $((failures > 0))
