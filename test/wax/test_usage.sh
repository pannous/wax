#!/usr/bin/env bash
# `wax usage <word> [file|folder]` and `wax rename <word> <new> [file|folder]` (wiki/cli.md "Uses and renames"): every
# definition and use of a word as the compiler binds it, overloads and same-named locals apart; a rename rewrites exactly
# those places. Run it with bash test/wax/test_usage.sh
source "$(dirname "$0")/compile.sh"
[ -n "${wax:-}" ] && command -v wasm2c >/dev/null || { echo "⊘ no wasm2c: skipped"; exit 0; }
# the tree's native wax compile.sh built once for the compiler under test, its tools beside it (tools_built)
native_wax=$(tools_built) || exit 1
project="$stage/project"
mkdir -p "$project"
cat >"$project/a.wax" <<'WAX'
# area is a word: area(x) in a comment stays
area(r: int): int := r * r
area(w: text): int := #w
total(): int := {
	area = 3
	area + 1
}
héllo := area(4) + area("ab") # area
print(total() + héllo)
WAX
cat >"$project/b.wax" <<'WAX'
use "a.wax"
print(area(5))
WAX
run_in_project() { (cd "$project" && "$native_wax" "$@" 2>&1; echo "exit $?"); }
check "usage tells the overloads and the local apart, a group each" "$(run_in_project usage area a.wax)" "a.wax:2:1: definition
a.wax:8:10: use

a.wax:3:1: definition
a.wax:8:20: use

a.wax:5:2: definition
a.wax:6:2: use
exit 0"
check "usage of a name used in another file lists it there, the folder by default" "$(run_in_project usage area)" "a.wax:2:1: definition
a.wax:8:10: use
b.wax:2:7: use

a.wax:3:1: definition
a.wax:8:20: use

a.wax:5:2: definition
a.wax:6:2: use
exit 0"
check "usage --at keeps the group written at that place" "$(run_in_project usage --at a.wax:8:21 area a.wax)" "a.wax:3:1: definition
a.wax:8:20: use
exit 0"
check "a word written nowhere is said and fails" "$(run_in_project usage nowhere a.wax)" "nowhere is not written in a.wax
exit 1"
cp "$project/a.wax" "$project/original.wax"
check "rename --at rewrites one overload and its uses, the comments and layout kept" "$(run_in_project rename --at a.wax:3:1 area size a.wax; sed -n '1p;3p;8p' "$project/a.wax")" "exit 0
# area is a word: area(x) in a comment stays
size(w: text): int := #w
héllo := area(4) + size(\"ab\") # area"
check "rename of a local leaves the functions of its name" "$(cp "$project/original.wax" "$project/a.wax"; run_in_project rename --at a.wax:6:2 area whole a.wax; sed -n '2,3p;5,6p' "$project/a.wax")" "exit 0
area(r: int): int := r * r
area(w: text): int := #w
	whole = 3
	whole + 1"
check "rename needs the word and the new word" "$(run_in_project rename area)" "wax: it is wax rename [--at <file:line:col>] <word> <new> [<file|folder>]
exit 2"
check "usage refuses an option it has not" "$(run_in_project usage --nope area a.wax)" "wax: --nope is no option of this command; it is wax usage [--at <file:line:col>] <word> [<file|folder>]
exit 2"
check "usage without arguments says how it is called" "$(run_in_project usage)" "wax: it is wax usage [--at <file:line:col>] <word> [<file|folder>]
exit 2"
check "usage and rename are in the help" "$("$native_wax" help | grep -c -e '^  wax usage ' -e '^  wax rename ')" "2"
# `wax apply [check] <rules.wax> [<file|folder>]` and `wax fix [check] [<file|folder>]` (wiki/cli.md "Formatting"): a rule
# file's rules alone written in place, comments and layout kept; wax fix, format's canonical words and dotted uses, then
# the layout
cat >"$project/c.wax" <<'WAX'
import math   # a comment stays
x = 2 × 3
print(twice  x)
WAX
cat >"$project/preferred.wax" <<'WAX'
canonical words
rule twice $x => $x + $x
WAX
check "apply check lists each line a rule file would change and fails" "$(run_in_project apply check preferred.wax c.wax)" "c.wax:1: fix: use math   # a comment stays
c.wax:2: fix: x = 2 * 3
c.wax:3: fix: print(x + x)
exit 1"
check "apply writes a rule file's rules alone, the comments and layout kept" "$(run_in_project apply preferred.wax c.wax; cat "$project/c.wax")" "exit 0
use math   # a comment stays
x = 2 * 3
print(x + x)"
check "apply check of a file its rules changed finds nothing" "$(run_in_project apply check preferred.wax c.wax)" "exit 0"
check "fix and apply are in the help" "$("$native_wax" help | grep -c -e '^  wax fix ' -e '^  wax apply ' -e '^  wax format rules ')" "5"
mkdir -p "$project/shapes/round"
echo 'area(r: int): int := 3 * r * r' >"$project/shapes/round/circle.wax"
printf 'use "../shapes/round/circle.wax"   # the circle\nprint(area(2))\n' >"$project/shapes/uses_circle.wax"
printf 'canonical uses\n' >"$project/uses.wax"
check "apply of canonical uses names a module used by its path by its dotted name from the top folder, the comment kept" "$(run_in_project apply uses.wax shapes/uses_circle.wax; head -1 "$project/shapes/uses_circle.wax")" "exit 0
use shapes.round.circle   # the circle"
printf 'x  =  2 × 3\n' >"$project/plain.wax"
check "fix without rules writes the canonical words, then the layout" "$(run_in_project fix plain.wax; cat "$project/plain.wax")" "exit 0
x = 2 * 3"
check "a command followed by --help shows its own usage and runs nothing" "$(run_in_project rename --help | grep -c -e '^  wax rename \[--at <file:line:col>\] <word> <new> ' -e '^exit 0$')" "2"
cp "$tree/style.wax" "$project/style.wax"
printf 'f(a: list<int?>): list<text> := []   # kept\n' >"$project/styled.wax"
check "apply of the tree's example style.wax writes list types in brackets, the comment kept" "$(run_in_project apply style.wax styled.wax; cat "$project/styled.wax")" "exit 0
f(a: [int?]): [text] := []   # kept"
printf 'f(a: list<int>): int := 1\n' >"$project/listed.wax"
check "apply without a place writes nothing, lists the changes and says how to write them" "$(cd "$project" && "$native_wax" apply style.wax 2>&1 | grep -c -e '^listed.wax:1: fix: f(a: \[int\]): int := 1$' -e 'name the place: wax apply style.wax \.$'; head -1 "$project/listed.wax")" "2
f(a: list<int>): int := 1"
printf 'f(a: list<int>): int := 1\n' >"$project/aliased.wax"
check "fix rules is apply, said with a got-it note" "$(run_in_project fix rules style.wax aliased.wax; cat "$project/aliased.wax")" "got it: wax fix rules is wax apply
exit 0
f(a: [int]): int := 1"
printf 'x = 2\nif x > 1 { print x }   # small\n' >"$project/flat.wax"
check "apply of style.wax flattens a one-statement if block, the comment kept" "$(run_in_project apply style.wax flat.wax; cat "$project/flat.wax")" "exit 0
x = 2
if x > 1: print x   # small"
printf 'f(a: list<int>):int:=1 // one\n' >"$project/laid.wax"
check "format rules applies the rule file, then lays the whole file out" "$(run_in_project format rules style.wax laid.wax; cat "$project/laid.wax")" "exit 0
f(a: [int]) as int := 1 # one"
printf 'x  =  1 // one\n' >"$project/slashed.wax"
check "fix turns a // comment into a # comment, as the layout does" "$(run_in_project fix slashed.wax; cat "$project/slashed.wax")" "exit 0
x = 1 # one"
mkdir -p "$project/wax/kernel" "$project/wax/core"
echo 'one(): int := 1' >"$project/wax/kernel/units.wax"
printf 'use "../kernel/units.wax"\nprint(one())\n' >"$project/wax/core/counts.wax"
check "apply of canonical uses inside a wax folder names a module of it without wax first" "$(run_in_project apply uses.wax wax/core/counts.wax; head -1 "$project/wax/core/counts.wax")" "exit 0
use kernel.units"
mkdir -p "$project/mixed"
printf 'use "gone.wax"\n' >"$project/mixed/a_refused.wax"
printf 'use "../shapes/round/circle.wax"\nprint(area(1))\n' >"$project/mixed/b_kept.wax"
check "apply says why the compiler refuses a file, still fixes the others and fails" "$(run_in_project apply uses.wax mixed | grep -c -e '^mixed/a_refused.wax line 1:1: cannot read mixed/gone.wax: use "gone.wax"$' -e '^exit 1$'; head -1 "$project/mixed/b_kept.wax")" "2
use shapes.round.circle"
# a rule asking a type fires where the file is typed: the int's site changes, the float's stays
printf 'rule $x: int * 2 => $x + $x\n' >"$project/typed.wax"
printf 'n = 3\nx = 1.5\nprint(n * 2)   # an int\nprint(x * 2)\n' >"$project/doubled.wax"
check "apply of a typed rule changes a site by its type and leaves a site of another type alone" "$(run_in_project apply typed.wax doubled.wax; cat "$project/doubled.wax")" "exit 0
n = 3
x = 1.5
print(n + n)   # an int
print(x * 2)"
# a typed rule's site inside a definition is that site alone, the definition around it kept
printf 'twice(n: int) as int := n * 2\n' >"$project/body.wax"
check "apply of a typed rule replaces its site inside a definition, not the definition" "$(run_in_project apply typed.wax body.wax; cat "$project/body.wax")" "exit 0
twice(n: int) as int := n + n"
# a typed rule's site written as other code the compiler reads it as, `s == ø` as missing(s), is replaced whole
printf 'rule missing($x: text?) => not $x\n' >"$project/truthy.wax"
printf 'f(s: text?, n: int?) as bool := s == ø or n == ø   # both\n' >"$project/tested.wax"
check "apply of a typed rule replaces the whole site the compiler read it from, a site of another type kept" "$(run_in_project apply truthy.wax tested.wax; cat "$project/tested.wax")" "exit 0
f(s: text?, n: int?) as bool := not s or n == ø   # both"
printf 'x=1+2\n' >"$project/ended.wax"
check "fix writes the canonical layout ending in one line end, no blank line added" "$(run_in_project fix ended.wax; cat "$project/ended.wax"; echo '|')" "exit 0
x = 1 + 2
|"
printf 'class Box { size: int }\nxs = [1, 2]\nprint(xs.length + Box(3).size)\n' >"$project/worded.wax"
check "fix writes a plain word's canonical word where the compiler reads it so, a field of that name kept" "$(run_in_project fix worded.wax; cat "$project/worded.wax")" "exit 0
class Box { size: int }
xs = [1, 2]
print(xs.count + Box(3).size)"
