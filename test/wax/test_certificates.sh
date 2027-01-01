#!/usr/bin/env bash
# wax verify's proof certificates (wax/prove/certificates.wax): a proof certified once is taken in a later
# run without its search, and the verdicts stay the ones a search gives.
# Run it with bash test/wax/test_certificates.sh; its modules run on the native wax on PATH
# seconds: 7200
source "$(dirname "$0")/compile.sh"
wax=$(tools_built) || exit 1
seed=$(dirname "$wax")/wax-seed
folder="$data/certificates.$$"
mkdir -p "$folder"
# the program most checks below verify: of ints, as a nat's result asks for a long search that it is at least 0
cat >"$folder/let_result.wax" <<'EOF'
g(n: int): int := n * 2
p(n: int): int := {
	m = n + 1
	m * g(m)
}
law r: p(2) == 18 := refl
EOF
cat >"$folder/nat_result.wax" <<'EOF'
g(n: nat): nat := n * 2
p(n: nat): nat := {
	m = n + 1
	m * g(m)
}
law r: p(2) == 18 := refl
EOF
verified() { "$wax" "$seed/verify.wasm" --seed "$seed" "$@" "$folder/nat_result.wax" 2>&1 | head -1; }
check "wax verify proves a law" "$(verified)" "r: Proved"
# wax verify uses the certificates beside the program and writes the ones of the proofs it found there (wiki/cli.md)
own="$folder/let_result.certs"
proved() { "$wax" verify "$@" "$folder/let_result.wax" 2>/dev/null | head -1; }
check "wax verify writes the certificates of the proofs it found beside the program" "$(proved) $(test -s "$own" && echo written)" "r: Proved written"
check "a law proved with the certificates of an earlier run is proved" "$(proved)" "r: Proved"
check "wax verify --again trusts no certificate and writes them afresh" "$(printf 'no certificates' >"$own"; echo $("$wax" verify --again "$folder/let_result.wax" 2>&1 | grep -c 'let_result.certs holds') $(proved) $("$wax" verify "$folder/let_result.wax" 2>&1 | grep -c 'let_result.certs holds'))" "0 r: Proved 0"
# a later run takes every certificate an earlier one wrote and says so by saying nothing; a changed definition is proved or
# refused anew, also where a law rests on it through a law of an earlier run
printf 'grown(n: int) as int := n + 1\nlaw grows(n: int): grown(n) > n\n' >"$folder/later.wax"
later() { "$wax" verify "$folder/later.wax" 2>&1 | grep -v '^rests on'; }
check "a second wax verify of a law found by searching turns no certificate down" "$(later; later)" "grows: Proved
grows: Proved"
printf 'law again(n: int): grown(n) > n := by grows\n' >>"$folder/later.wax"
check "a law by a law of an earlier run turns no certificate down in the next" "$(later; later)" "grows: Proved
again: Proved
grows: Proved
again: Proved"
# a file read before another moves no certificate, nor does the program's folder
mkdir -p "$folder/placed"
printf 'step := 1\n' >"$folder/placed/steps.wax"
printf 'class Shelf { books: int }\nfilled(shelf: Shelf, n: int): Shelf := Shelf(shelf.books + n)\n' >"$folder/placed/shelves.wax"
printf 'use steps\nuse shelves\nlaw counted(shelf: Shelf, n: int): filled(shelf, n).books == n + shelf.books\n' >"$folder/placed/count.wax"
counted() { "$wax" verify "$folder/$1/count.wax" 2>&1 | grep -v '^rests on'; }
check "a law of a module's class is certified" "$(counted placed)" "counted: Proved"
printf 'one := 1\n' >"$folder/placed/ones.wax"
printf 'use ones\nstep := one\n' >"$folder/placed/steps.wax"
check "one more file read turns no certificate down" "$(counted placed)" "counted: Proved"
mv "$folder/placed" "$folder/moved"
check "a program in another folder keeps its certificates" "$(counted moved)" "counted: Proved"
cp "$tree/samples/proofs/√2_irrational.wax" "$tree/samples/proofs/helpers.wax" "$folder/"
cited_axioms() { "$wax" verify "$folder/√2_irrational.wax" 2>&1 | grep -cE '^certificates:|^√2 ∉ ℚ: Proved'; }
check "a proof by a module's axioms turns no certificate down in the next run" "$(cited_axioms; cited_axioms)" "1
1"
printf 'grown(n: int) as int := n - 5\nlaw grows(n: int): grown(n) > n\nlaw again(n: int): grown(n) > n := by grows\n' >"$folder/later.wax"
check "a changed definition gets the changed program's verdicts" "$(later | grep -v '^certificates:')" "grows: FAILED, counterexample n = 0
again: FAILED, counterexample n = 0
again: refused by unproved law: grows is not proved, so it proves nothing"
# a law is proved by the certificate of that very law, not by one of a law like it in all but a number
printf 'law same(m: int): m + 5 == 5 + m\n' >"$folder/number.wax"
numbered() { "$wax" verify "$folder/number.wax" 2>/dev/null | head -1; }
first=$(numbered)
printf 'law same(m: int): m + 5 == 1073741829 + m\n' >"$folder/number.wax"
check "a false law is not proved by the certificate of a true one that had another number" "$first, then $(numbered)" "same: Proved, then same: FAILED, counterexample m = 0"
# a wax without its certificate file, or with one wax's key did not sign, says so in a line and proves by searching
cloned "$(dirname "$wax")" "$folder/bin" && rm -f "$folder/bin/wax-seed/types/types.certs"*
cloned_verified() { "$folder/bin/wax" verify "$folder/let_result.wax"; }
check "a missing certificate file is said in a line, the law proved by searching" "$(cloned_verified 2>&1 >/dev/null | grep -c 'types.certs is missing') $(cloned_verified 2>/dev/null | head -1)" "1 r: Proved"
cp "$own" "$folder/bin/wax-seed/types/types.certs"
check "a certificate file wax's key did not sign is refused by name" "$(cloned_verified 2>&1 >/dev/null | grep -o 'types.certs is not signed by the key')" "types.certs is not signed by the key"
check "the types module's certificates leave every verdict as it is without them" "$("$wax" verify "$folder/let_result.wax" 2>/dev/null)" "$(cloned_verified 2>/dev/null)"
# wax verify of a file of the library leaves the certificates signed with it as they are, whichever way the file is named
cloned "$(dirname "$wax")" "$folder/library"
library_certificates() { (cd "$folder/library/wax-seed" && find lib -name 'file.certs*' | LC_ALL=C sort | xargs cksum); }
library_kept() {
	local before; before=$(library_certificates)
	(cd "$folder/library/wax-seed" && ../wax verify "$1" >/dev/null 2>&1)
	test "$(library_certificates)" = "$before" && echo kept
}
check "wax verify of a library file leaves wax's own certificates as they are" "$(library_kept lib/file.wax) $(library_kept "$folder/library/wax-seed/lib/file.wax")" "kept kept"
# a law its search leaves open stays open with the certificates of that search: a certificate never upgrades a verdict
cat >"$folder/open_law.wax" <<'EOF'
law added_alike(a: i64, b: i64): a + b == b + a
law turned(a: int, b: int): a + b == b + a
law used(a: int, b: int): b + a == a + b := by turned
axioms of added_alike
axioms of used
EOF
verdicts() { "$wax" verify "$@" "$folder/open_law.wax" 2>/dev/null; }
cold=$(verdicts --again)
check "certified runs say what runs without certificates say, the axioms too" "$(verdicts)" "$cold"
# a program's name is any text: its certificates are named after it, whatever letters it has
cp "$folder/let_result.wax" "$folder/größe_√2.wax"
check "the certificates of a program named with letters beyond ASCII bear its name" "$("$wax" verify "$folder/größe_√2.wax" 2>/dev/null | head -1) $(test -s "$folder/größe_√2.certs" && echo written)" "r: Proved written"
# a certificate rests on what its laws rest on: a proof by an assumed value names it, searched or taken from its certificate
cat >"$folder/assumed_value.wax" <<'EOF'
class Has { proof: Equal(int, 1, 2) }
given: Has := unproven
theorem one_two: Equal(int, 1, 2) := given.proof
law later(a: int): a + 2 == a + 1 := by one_two
EOF
later() { "$wax" verify "$folder/assumed_value.wax" 2>/dev/null | grep '^later:'; }
check "a law proved by an assumed value rests on it, with its certificate too" "$(later; later)" "later: Proved, rests on given
later: Proved, rests on given"
# --all checks the laws of the modules the program uses too, each module's certificates beside it
cat >"$folder/helper.wax" <<'EOF'
law swapped(a: int, b: int): a * b == b * a
twice(n: int) as int := n * 2
EOF
printf 'use "helper.wax"\nlaw own(n: int): twice(n) == n + n\n' >"$folder/app.wax"
check "wax verify --all checks the laws of the modules the program uses" "$("$wax" verify --all "$folder/app.wax" 2>/dev/null | grep '^helper.swapped:') $(test -s "$folder/helper.certs" && echo written)" "helper.swapped: Proved written"
# a plain build reads and writes no certificates; wax build --certificates proves what it builds and writes them
mkdir -p "$folder/plain" "$folder/proving"
cp "$folder/let_result.wax" "$folder/plain/"; cp "$folder/let_result.wax" "$folder/proving/"
(cd "$folder/plain" && "$wax" build --wasm let_result.wax >/dev/null 2>&1)
(cd "$folder/proving" && "$wax" build --wasm --certificates let_result.wax >/dev/null 2>&1)
check "only wax build --certificates writes certificates" "$(ls "$folder/plain" "$folder/proving" | grep -c '\.certs$') $(test -s "$folder/proving/let_result.certs" && echo proving)" "1 proving"
check "every law program has the verdicts of a search whether it reads the certificates its own first run wrote" "$(bash "$(dirname "$0")/../../scripts/certify.sh" --check --wax "$wax" >/dev/null 2>&1; echo $?)" "0"
# a run that ends at a limit gives no verdict, so the check stays red and names the limit, though both runs end alike
mkdir -p "$folder/limited" && ln -s "$seed" "$folder/limited/wax-seed"
printf '#!/bin/bash\nexec "%s" --heap-mb 16 "$@"\n' "$wax" >"$folder/limited/wax" && chmod +x "$folder/limited/wax"
limited=$(bash "$(dirname "$0")/../../scripts/certify.sh" --check --wax "$folder/limited/wax" "$folder/let_result.wax" 2>/dev/null; echo "exit $?")
check "the certificate check gives no verdict on a program whose runs end at a limit" "$(grep -c 'no verdict .*let_result.wax' <<<"$limited") $(grep -c 'search: .*--heap-mb' <<<"$limited") $(tail -1 <<<"$limited")" "1 1 exit 1"
# certificates an earlier run left beside a program or a module it uses are named and not read: both runs search as if
# the folder had none
mkdir -p "$folder/leftover/seen" && ln -s "$seed" "$folder/leftover/seen/wax-seed"
printf 'twice(n: int) as int := n * 2\nlaw doubled(n: int): twice(n) == n + n\n' >"$folder/leftover/module.wax"
printf 'use "module.wax"\nlaw again(n: int): twice(n) == n + n := by doubled\n' >"$folder/leftover/user.wax"
printf 'no certificates' | tee "$folder/leftover/module.certs" >"$folder/leftover/user.certs"
printf '#!/bin/bash\n"%s" "$@" 2>&1 | tee -a "%s"\n' "$wax" "$folder/leftover/seen/said" >"$folder/leftover/seen/wax" && chmod +x "$folder/leftover/seen/wax"
check "the certificate check names the certificates left beside a program and reads none" "$(bash "$(dirname "$0")/../../scripts/certify.sh" --check --wax "$folder/leftover/seen/wax" "$folder/leftover/user.wax" 2>&1 | sed "s,$folder/,,g") $(grep -c 'again: Proved' "$folder/leftover/seen/said") $(grep -c 'cannot read' "$folder/leftover/seen/said")" "left over, not read: leftover: module.certs user.certs
same  leftover/user.wax 2 0"
# the declarations kept beside the types module's certificates are signed with them: kept ones the key did not sign
# turn the whole set off, said in a line, and the law is proved by searching
kept="$folder/bin/wax-seed/types/types.certs.declarations"
rm -f "$folder/bin/wax-seed/types/types.certs"* && cp "$seed/types/types.certs" "$seed/types/types.certs.sig" "$folder/bin/wax-seed/types/" && printf 'not kept by wax' >"$kept"
check "kept declarations the key did not sign turn their certificates off in a line, the law proved by searching" "$(cloned_verified 2>&1 >/dev/null | grep -c 'not signed by the key') $(cloned_verified 2>/dev/null | head -1)" "1 r: Proved"
# a run that brings verify's warm state in (verify.warm beside the seed, written by the run before) says what the run
# that wrote it said, a refusal's types as written too
cloned "$(dirname "$wax")" "$folder/warm" && rm -f "$folder/warm/wax-seed/verify.warm"
printf 'g(n: nat): nat := n * 2\nlaw doubled(n: nat): g(n) == n + n := by auto\n' >"$folder/refused.wax"
warm_verified() { "$folder/warm/wax" verify --again "$folder/refused.wax" 2>/dev/null; }
check "a run with verify's warm state says what the run without it said" "$(cold=$(warm_verified); test -s "$folder/warm/wax-seed/verify.warm" && test "$(warm_verified)" = "$cold" && echo same)" "same"
# a run of a program with laws says it is not certified, each run, and runs on; once wax verify certifies it, nothing (wiki/proof.md)
printf 'law two: 1 + 1 == 2\nprint 3\n' >"$folder/certified.wax"
certified_ran() { "$wax" --no-window --mute "$folder/certified.wax" 2>&1; }
check "a program with laws is not certified until wax verify certifies it" "$(certified_ran | grep -c 'certified.wax is not certified: wax verify') $(certified_ran | grep -c 'is not certified') $(certified_ran | tail -1) $("$wax" verify "$folder/certified.wax" >/dev/null 2>&1; certified_ran)" "1 1 3 3"
# a run in a terminal checks the program's own laws beside it and says the false ones (wiki/law.md)
printf 'double(n: nat): nat := n + n\ntheorem double_three: double(3) == 16 := refl\nlaw positive(n: nat): double(n) > 0\nlaw grows(n: nat): double(n) >= n\nlaw three: 1 + 2 = 4\nprint double(3)\n' >"$folder/false_laws.wax"
in_terminal() { if [ "$(uname)" = Darwin ]; then script -q /dev/null "$@"; else script -qec "$(printf '%q ' "$@")" /dev/null; fi </dev/null | tr -d '\r\004\010' | sed 's/^\^D//'; return "${PIPESTATUS[0]}"; }
check "a run in a terminal says the program's false laws" "$(in_terminal "$wax" --no-window --mute "$folder/false_laws.wax" | grep -v '^checking the laws of')" "6
double_three: FAILED, double(3) is 6, not 16
positive: FAILED, counterexample n = 0
three: FAILED, 1 + 2 is 3, not 4"
printf 'law three: 1 + 2 = 4\nexit(3)\n' >"$folder/false_exit.wax"
check "the exit status of a run whose laws are false is the program's" "$(in_terminal "$wax" --no-window --mute "$folder/false_exit.wax" >/dev/null; echo $?)" "3"
printf 'theorem two: 1 + 1 == 3 := refl\nprint 5\n' >"$folder/false_theorem.wax"
check "a run in a terminal says a false theorem where the program states nothing else" "$(in_terminal "$wax" --no-window --mute "$folder/false_theorem.wax" | grep -v '^checking the laws of')" "5
two: FAILED, 1 + 1 is 2, not 3"
printf 'law two: 2 + 2 == 4\nlaw grows(x: float): x * x >= 0.0\nprint 3\n' >"$folder/true_laws.wax"
check "a run in a terminal says nothing of laws that are not false" "$(in_terminal "$wax" --no-window --mute "$folder/true_laws.wax" | grep -v '^checking the laws of')" "3"
# a law is checked under each of its words (wiki/keyword.md)
words_checked() { for word in law theorem lemma corollary conjecture claim; do printf '%s two: 1 + 1 == 2 := refl\nprint 3\n' "$word" >"$folder/worded.wax"; "$wax" --no-window --mute "$folder/worded.wax" 2>&1 | grep -q 'is not certified' && echo "$word"; done | xargs; }
check "a run notes a law written with any of its words" "$(words_checked)" "law theorem lemma corollary conjecture claim"
# wax verify --stage-costs says what each stage of its compile cost, as a compile's --stage-costs does, or that the host
# has no instructions clock to count them
check "wax verify --stage-costs says each stage's cost" "$("$wax" "$seed/verify.wasm" --seed "$seed" --stage-costs "$folder/let_result.wax" 2>&1 >/dev/null | grep -cE '^type and typed rules: [0-9]|^stage costs: unavailable')" "1"
# wax verify without a program, or with an option it has not, says how it is called and exits 2 (wiki/cli.md)
refused_verify() { "$wax" verify "$@" 2>&1 >/dev/null | grep -c '^wax: .*it is wax verify '; echo "exit ${PIPESTATUS[0]}"; }
check "wax verify without a program says how it is called" "$(refused_verify)" "1
exit 2"
check "wax verify refuses an option it has not" "$(refused_verify --nope "$folder/let_result.wax")" "1
exit 2"
# a certificate names its kernel by the kernel's sources, so another build of the same kernel takes it: here a verify
# whose warm state was written while the kernel had one more comment line
other="$folder/other"
cloned "$tree/wax" "$other" && echo "# a comment" >>"$other/kernel/forms.wax" && cp "$compiler" "$other/wax.wasm"
"$wax" "$other/wax.wasm" --sources warm "$other/warm.packed" >/dev/null 2>&1 && "$wax" "$compiler" "$other/prove/verify.wax" "$folder/other.wasm" >/dev/null 2>&1
signed() {
	local said
	said=$("$wax" "$1" --seed "$seed" --certificates --certify "$folder/built.certs" "$folder/let_result.wax" 2>&1)
	echo "$(head -1 <<<"$said") $(grep -c '[1-9][0-9]* kernel changed' <<<"$said")"
}
check "a certificate one build signed is taken by another build of the same kernel" "$(signed "$seed/verify.wasm"), $(signed "$folder/other.wasm")" "r: Proved 0, r: Proved 0"
# a class's own text replaces the one its class is given, so what calls it, the class's show, keeps its certificate
printf 'class person {name: text}\ntext(p: person) := "P " + p.name\n' >"$folder/own_text.wax"
own_text_changed() { "$wax" "$seed/verify.wasm" --seed "$seed" --certificates --certify "$folder/own_text.certs" "$folder/own_text.wax" 2>&1 | grep -c '[1-9][0-9]* type changed'; }
check "a class's own text keeps the certificates of what calls it" "$(own_text_changed; own_text_changed; own_text_changed)" "0
0
0"
# the first verify in a fresh build folder, before anything is compiled there: its tools come with the library module they link
fresh="$folder/fresh" && mkdir -p "$fresh" && cloned "$(dirname "$(dirname "$wax")")/wax-seed" "$fresh/wax-seed" && cloned "$(dirname "$wax")" "$fresh/bin"
(cd "$fresh/bin/wax-seed" && rm -f "${WAX_TOOLS[@]%%:*}" $WAX_LIBRARY_LINKED)
check "the first wax verify in a fresh build folder proves a law" "$(wax_tools_beside "$fresh/bin/wax" 2>&1 && "$fresh/bin/wax" verify --again "$folder/let_result.wax" 2>&1 | grep -E '^r: |no module' | head -1)" "r: Proved"
# a second run takes the library as the first one kept it, and runs the laws over it as the first did
printf 'given(x: any): any := x\nlaw off(n: int): given(n) == n + 1\nlaw same(n: int): given(n) == n\n' >"$folder/run_laws.wax"
laws_run() { "$wax" verify "$folder/run_laws.wax" 2>&1 | sed -nE 's/^(the laws did not run|(off|same): [A-Za-z]+).*/\1/p'; }
check "a second wax verify of a file runs its laws as the first" "$(laws_run; laws_run)" "off: FAILED
same: Tested
off: FAILED
same: Tested"
rm -rf "$folder"
exit $((failures > 0))
