#!/usr/bin/env bash
# packaging/check.sh [<wax>]: an installed wax, by default the one on the PATH, does what a user does first: it runs a
# program and a sample, answers in the console, checks a law, formats a file and builds an executable that runs without
# it. A check line each, status 1 when one fails. Its work goes in a folder of its own, taken away at the end
set -uo pipefail
wax=${1:-$(command -v wax)} || { echo "check: no wax on the PATH" >&2; exit 2; }
root=$(cd "$(dirname "$0")/.." && pwd -P)
# samples whose output samples/expected holds
SAMPLES=(objects/json_parser objects/dijkstra text/levenshtein loops/game_of_life)
failed=0
work=$(mktemp -d) && trap 'rm -rf "$work"' EXIT && cd "$work" || exit 2
# check <what> <got> <expected>
check() { if [ "$2" = "$3" ]; then echo "✓ $1"; else echo "✗ $1: got '${2:0:600}', expected '$3'"; failed=1; fi; }
# an object of its own class, a list, a map and texts: garbage collected values
cat >people.wax <<'WAX'
class Person { name: text; age: int }
people = [Person("Ada", 36), Person("Alan", 41)]
ages = { "Ada": 36, "Alan": 41 }
for person in people { print "${person.name} is ${ages[person.name]}" }
print people.map(person => person.age).sum
WAX
PEOPLE=$'Ada is 36\nAlan is 41\n77'
printf 'double(n) := n + n\nlaw double(n) == 2 * n\n' >law.wax
printf 'print   1+1\n' >layout.wax

check "wax version names the version" "$("$wax" version 2>&1 | head -1 | grep -c '^🕯 Wax [0-9]')" 1
check "wax version names its compiler's commit and time" "$("$wax" version 2>&1 | grep -cE '^wax.wasm of [0-9a-f]{10} · built [0-9]{4}-[0-9]{2}-[0-9]{2} [0-9]{2}:[0-9]{2}$')" 1
check "wax runs code" "$("$wax" '1+1' 2>&1)" 2
check "wax runs a program" "$("$wax" people.wax 2>&1)" "$PEOPLE"
for sample in "${SAMPLES[@]}"; do
	check "wax runs samples/$sample.wax" "$("$wax" --no-window "$root/samples/$sample.wax" 2>&1)" "$(cat "$root/samples/expected/$sample.txt")"
done
check "the console shows a line's value" "$(printf '20 + 22\n' | "$wax" 2>&1)" 42
# (on a terminal the console starts with the version; script gives it one, as macOS and Linux each call it)
if command -v script >/dev/null; then
	[ "$(uname -s)" = Darwin ] && terminal=(script -q /dev/null "$wax") || terminal=(script -qec "$wax" /dev/null)
	check "wax opens the console on a terminal" "$( (sleep 2; printf '20 + 22\n'; sleep 5; printf '\004') | "${terminal[@]}" 2>&1 | grep -o -e 'Wax [0-9][0-9.]*' -e '42' | sort -u | wc -l | tr -d ' ')" 2
fi
check "wax verify proves a law" "$("$wax" verify law.wax 2>&1 | grep -c Proved)" 1
printf 'law doubled(n: int): n + n == 2 * n\n' >doubled.laws.wax
check "wax proof proves a law by both kernels" "$("$wax" proof doubled.laws.wax 2>&1 | grep -c '^second kernel: proven: doubled')" 1
check "wax format writes the layout" "$("$wax" format layout.wax >/dev/null 2>&1; cat layout.wax)" "print 1 + 1"
said=$("$wax" build people.wax 2>&1); check "wax build builds" "$? $said" "0 "
check "the executable runs on its own" "$(env -i ./people 2>&1)" "$PEOPLE"
exit $failed
