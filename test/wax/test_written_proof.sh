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
check "the proof there is checked" "$(said fees.laws.wax | tr '\n' ' ')" "doubled: Proved ordered: Proved exit 0 "
check "no line of the program runs" "$(test -e ran.txt && echo ran || echo no)" "no"

# the proofs of two laws changed for each other, and a theorem given as an axiom
cp fees.proof honest.proof
cat >forge.wax <<E
use "$tree/wax/core/stage.wax"
use "$tree/wax/extensions/packed.wax"
held = items_of(unpack(read("honest.proof"))).map(items_of)
last = held.last
other = held#(#held - 1)
write("swapped.proof", pack(data_list(held.take(#held - 2).map(data_list) + [data_list(other.take(4) + [last#5]), data_list(last.take(4) + [other#5])])))
write("axiom.proof", pack(data_list(held.map(entry => data_list(entry.take(2) + [Text("axiom")] + entry.drop(3))))))
E
"$wax" forge.wax
check "the forged proofs are made" "$(test -s swapped.proof && test -s axiom.proof && echo yes)" "yes"
cp swapped.proof fees.proof
check "a proof of another law proves nothing" "$(ended fees.laws.wax)" "exit 1"
cp axiom.proof fees.proof
check "an axiom in the proof file is refused" "$(ended fees.laws.wax)" "exit 1"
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

# the sender's own axiom, and a module built by the sender
printf '%s\n' 'axiom rare(n: int): n * n != 15241578750190521' 'theorem fine(n: int): n * n != 15241578750190521 by rare' >trusted.wax
printf '%s\n' 'use trusted' 'law never(n: int): n * n != 15241578750190521 by fine' >never.laws.wax
check "a law on the sender's axiom is refused, naming it" "$(said never.laws.wax | grep -c 'never: refused: it rests on rare')" "1"
check "it is never first said to be proved" "$(said never.laws.wax | grep -c 'never: Proved')" "0"
check "the reader may accept an axiom by name" "$(ended --accept rare never.laws.wax)" "exit 0"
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

check "no file is said" "$(ended) $("$wax" proof 2>&1 | grep -c 'wax proof')" "exit 2 1"
check "a missing file is said" "$(said gone.laws.wax | head -1)" "wax proof: gone.laws.wax is missing"
exit $((failures > 0))
