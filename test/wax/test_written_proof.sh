#!/usr/bin/env bash
# `wax proof fees.laws.wax`: laws checked by the written proof beside them, in which nothing is believed, and no line of
# the program run; each attack of somebody who lies is carried out as they would
source "$(dirname "$0")/compile.sh"
wax=$(tools_built) || exit 1
cd "$stage" || exit 1
# what wax proof says of a laws file and how it ends
said() { "$wax" proof "$@" 2>&1; echo "exit $?"; }
ended() { said "$@" | tail -1; }

cat >fees.wax <<'E'
fee(n: int) as int := n + n
write("ran.txt", "the program ran")
E
cat >fees.laws.wax <<'E'
use fees
law doubled(n: int): fee(n) == 2 * n
law ordered(a: int, b: int): fee(a) + b == b + fee(a)
E
honest=$(said fees.laws.wax)
check "a missing proof is found, written and checked" "$(grep -c ': Proved$' <<<"$honest") $(tail -1 <<<"$honest")" "2 exit 0"
check "the written proof is there" "$(test -s fees.proof && echo yes)" "yes"
check "the proof there is checked" "$(said fees.laws.wax | sed 's/; .*//' | tr '\n' ' ')" "doubled: Proved ordered: Proved second kernel: proven: doubled, ordered, resting on [] exit 0 "
# without the second kernel, or with another program in its place, nothing is taken for proven
cp -Rc "$(dirname "$wax")" alone 2>/dev/null || cp -R "$(dirname "$wax")" alone
for host in alone/wax-seed/second/host-*; do printf '#!/bin/sh\necho "proven: doubled"\n' >"$host"; done
check "another program in the second kernel's place is not asked" "$(alone/wax proof fees.laws.wax 2>&1 | grep -c "the second kernel does not take the laws for proven: .* not the file wax names"; alone/wax proof fees.laws.wax >/dev/null 2>&1; echo "exit $?")" "1
exit 1"
check "no line of the program runs" "$(test -e ran.txt && echo ran || echo no)" "no"

# the proofs of two laws changed for each other, and a theorem given as an axiom
cp fees.proof honest.proof
cat >forge.wax <<E
use "$tree/wax/core/stage.wax"
use "$tree/wax/extensions/packed.wax"
whole = items_of(unpack(read("honest.proof")))
held = items_of(whole#2).map(items_of)
forged(file: text, release: Node, entries: list<Node>) := write(file, pack(data_list([release, data_list(entries)])))
last = held.last
other = held#(#held - 1)
forged("swapped.proof", whole#1, held.take(#held - 2).map(data_list) + [data_list(other.take(4) + [last#5]), data_list(last.take(4) + [other#5])])
forged("axiom.proof", whole#1, held.map(entry => data_list(entry.take(2) + [Text("axiom")] + entry.drop(3))))
forged("older.proof", Text("Wax 0.0.9, wax.wasm of 0123456789"), held.map(data_list))
E
"$wax" forge.wax
check "the forged proofs are made" "$(test -s swapped.proof && test -s axiom.proof && echo yes)" "yes"
cp swapped.proof fees.proof
check "a proof of another law proves nothing" "$(ended fees.laws.wax)" "exit 1"
cp axiom.proof fees.proof
check "an axiom in the proof file is refused" "$(ended fees.laws.wax)" "exit 1"
cp older.proof fees.proof
check "a proof of another release is refused, naming both" "$(said fees.laws.wax | grep -cE 'fees.proof says it was written by "Wax 0\.0\.9, wax\.wasm of 0123456789", and this is Wax [0-9.]+, wax\.wasm ') $(ended fees.laws.wax)" "1 exit 1"
echo "no proof" >fees.proof
check "a file that is no proof is refused" "$(ended fees.laws.wax)" "exit 1"
check "a wrong proof is never searched for again" "$(cat fees.proof)" "no proof"
check "--again writes a new one" "$(ended --again fees.laws.wax)" "exit 0"
# the proof of the old source
echo 'fee(n: int) as int := n + n + 1' >fees.wax
check "a proof of another source is refused" "$(ended fees.laws.wax)" "exit 1"

# a proof that leans on what the provers define on the way, such as the course of an enum
printf '%s\n' 'short(units: int) as int := if units < 0 then 0 - units else 0' >short.wax
printf '%s\n' 'use logic' 'use short' 'theorem not_short(units: int, h: Equal(int, short(units), 0)): 0 <= units := by auto' >short.laws.wax
check "a proof over the provers' own definitions is written and checked" "$(ended short.laws.wax) $(ended short.laws.wax)" "exit 0 exit 0"

# a certificate that vouches for a false law, forged from an honest one
printf '%s\n' 'law wrong(n: int): n + n == 3 * n' >false.laws.wax
printf '%s\n' 'law wrong(n: int): n + n == 2 * n' >true.laws.wax
"$wax" verify true.laws.wax >/dev/null 2>&1
cp true.laws.certs false.laws.certs 2>/dev/null
check "a certificate beside the laws is not read" "$(ended false.laws.wax)" "exit 1"
check "no proof is written of a false law" "$(test -e false.proof && echo yes || echo no)" "no"
# wax's own certificates only help to find a proof: without them the same laws are proved
cp -Rc "$(dirname "$wax")" bare_wax 2>/dev/null || cp -R "$(dirname "$wax")" bare_wax
mkdir gone
find bare_wax/ -name '*.certs*' -exec mv -f {} gone/ ';'
uncertified() { bare_wax/wax proof --again "$1" 2>&1 | grep -oE '^[a-z]+: [A-Za-z]+' | tr '\n' ' '; }
check "without wax's own certificates a true law is proved and a false one is not" "$(uncertified true.laws.wax)$(uncertified false.laws.wax)" "wrong: Proved wrong: refused "

# the sender's own axiom, and a module built by the sender
printf '%s\n' 'axiom rare(n: int): n * n != 15241578750190521' 'theorem fine(n: int): n * n != 15241578750190521 by rare' >trusted.wax
printf '%s\n' 'use trusted' 'law never(n: int): n * n != 15241578750190521 by fine' >never.laws.wax
check "a law on the sender's axiom is refused, naming it" "$(said never.laws.wax | grep -c 'never: refused: it rests on rare')" "1"
check "it is never first said to be proved" "$(said never.laws.wax | grep -c 'never: Proved')" "0"
check "the reader may accept an axiom by name" "$(ended --accept rare never.laws.wax)" "exit 0"
check "the second kernel says what a law assumes" "$(said --accept rare never.laws.wax | grep -c "^second kernel: proven: never assuming rare")" "1"
"$wax" build --wasm trusted.wax >/dev/null 2>&1
printf '%s\n' 'use "trusted.wasm"' 'law never(n: int): n * n != 15241578750190521 by fine' >built.laws.wax
check "a compiled module is refused" "$(said built.laws.wax | grep -c 'is a compiled module')" "1"

# the sender's rules and operators: the law is read by its own file's
steered() {
	printf '%s\n' "$1" 'fee(n: int) as int := n * n * n' >steer.wax
	printf '%s\n' 'use steer' 'law small(n: int): fee(n) <= 5' >steer.laws.wax
	ended steer.laws.wax
}
check "a rule of the program does not change a law about it" "$(steered 'rule fee($n) <= $b => 0 <= $b')" "exit 1"
check "nor a rule on the law's own operator" "$(steered 'rule $a <= 5 => $a - $a <= 5')" "exit 1"
check "nor an operator of the program" "$(steered 'operator <=(a: int, b: int) := yes')" "exit 1"

# what the tool may read: the current folder and wax's own, nothing a name or a link leads out to
mkdir -p reader && cd reader || exit 1
echo 'fee(n: int) as int := n + n' >../outside.wax
ln -s ../outside.wax linked.wax
printf '%s\n' 'law doubled(n: int): fee(n) == 2 * n' >plain.txt
read_of() { { echo "$1"; cat plain.txt; } >reads.laws.wax; said reads.laws.wax; }
check "a use of a file outside the folder is refused" "$(read_of 'use "../outside.wax"' | tail -1)" "exit 1"
check "nor is one read by its path from the root" "$(read_of "use \"$stage/outside.wax\"" | tail -1)" "exit 1"
check "nor one a link in the folder leads to" "$(read_of 'use linked' | tail -1)" "exit 1"
cp ../outside.wax inside.wax
check "the same file in the folder is read" "$(read_of 'use inside' | tail -1)" "exit 0"
check "laws outside the folder are refused" "$(said ../fees.laws.wax | head -1)" "wax proof: ../fees.laws.wax is not in the current folder, and wax proof reads no other"

# the limits, counted: one verdict on every machine, a line and no trace of a crash
check "a check past its steps is refused with their number" "$(said --steps 1000000 reads.laws.wax)" "wax: reads.laws.wax is not checked: it takes more than 1000000 steps (--steps <n> allows more)
exit 1"
deep=$(printf '%*s' 60000 '' | sed 's/ /-(/g')n$(printf '%*s' 60000 '' | tr ' ' ')')
echo "fee(n: int) as int := $deep" >inside.wax
check "a program nested too deep to follow is refused in a line" "$(said reads.laws.wax)" "wax: reads.laws.wax is not checked: it takes calls nested deeper than any machine is asked to follow
exit 1"
cd ..
# the steps of a check are those of its laws, the sources they use and the proof, whatever else lies in the folder
mkdir -p bare/rules crowded/rules
printf '%s\n' 'fee(n: int) as int := n + n' | tee bare/rules/fees.wax >crowded/rules/fees.wax
printf '%s\n' 'use rules.fees' 'law doubled(n: int): fee(n) == 2 * n' | tee bare/fees.laws.wax >crowded/fees.laws.wax
for other in $(seq 200); do mkdir "crowded/folder$other"; echo "other$other := $other" | tee "crowded/other$other.wax" >"crowded/rules/other$other.wax"; done
checked_in() { (cd "$1" && ended --steps "$2" fees.laws.wax); }
checked_in bare 64000000000 >/dev/null
cp bare/fees.proof crowded/
low=0 high=64000000000
while [ $((high - low)) -gt 1000 ]; do
	middle=$(((low + high) / 2))
	if [ "$(checked_in bare $middle)" == "exit 0" ]; then high=$middle; else low=$middle; fi
done
check "other files in the folder take no steps" "$(checked_in crowded $high) $(checked_in crowded $low)" "exit 0 exit 1"

# a text is its bytes to both kernels, in a class too
printf '%s\n' 'class Rule { name: text; fee: int }' 'plural(t: text) as text := t + "s"' 'law joined(): plural("kitten") == "kittens"' \
	'law held(r: Rule): Equal(text, plural(r.name), r.name + "s")' 'law apart(): "naïve" != "naive"' >texts.laws.wax
check "laws of texts pass both kernels" "$(said texts.laws.wax | tail -2 | sed 's/; .*//')" "second kernel: proven: joined, held, apart, resting on []
exit 0"

# a law over functions says which it holds of
printf '%s\n' 'class Rule { name: text; fee: (int) -> int }' 'law one(f: (int) -> int, n: int): f(n) == f(n)' \
	'law two(f: (int) -> int, g: (int) -> int, n: int): f(n) + g(n) == g(n) + f(n)' 'law held(r: Rule, n: int): r.fee(n) + 0 == r.fee(n)' \
	'law plain(xs: list<int>): #xs == #xs' >functions.laws.wax
check "a law over functions is said of those that only compute" "$(said functions.laws.wax | grep -v "^second kernel: proven" | tail -5)" "one: Proved, for every f that only computes
two: Proved, for every f and g that only compute
held: Proved, for every r that only computes
plain: Proved
exit 0"

check "no file is said" "$(ended) $("$wax" proof 2>&1 | grep -c 'wax proof')" "exit 2 1"
check "a missing file is said" "$(said gone.laws.wax | head -1)" "wax proof: gone.laws.wax is missing"
exit $((failures > 0))
