#!/usr/bin/env bash
# a wax program of no GC value builds to a native executable, which prints what the program prints
# (wax/extensions/native/build.sh, card wax-command-options). Run it with bash test/wax/test_native.sh; its
# modules run on the native wax on PATH. Needs wasm2c and a C compiler
source "$(dirname "$0")/compile.sh"
command -v wasm2c >/dev/null || { echo "⊘ no wasm2c: skipped"; exit 0; }
native_ran() {
	printf '%s\n' "$2" >"$stage/$1.wax"
	"$tree/wax/extensions/native/build.sh" "$compiler" "$stage/$1.wax" "$stage/$1" 2>&1 && "$stage/$1" 2>&1
}
check "a native hello" "$(native_ran hello 'greeting(): int := prim data_address("Hello\n")
set_word(at: int, word: int) := prim i32.store(at, word)
set_word(0, greeting())
set_word(4, 6)
written = fd_write(1, 0, 1, 8)
set_word(8, written)')" "Hello"
# a C function the program imports, its pointer an address in the program's memory
check "a native program calls C" "$(native_ran strlen 'strlen(s: int32): int := prim foreign("c", "strlen", s)
name(): int32 := prim data_address("wax")
exit(strlen(name()))' >/dev/null; echo $?)" "3"
# a statement's value that is dropped is no value: an if or a match as a statement boxes nothing, so no GC type
check "a native program with an if and a match as statements" "$(native_ran dropped 'c = yes
if c { 5 }
match 3 { 3 => 1; _ => ø }
exit(7)' >/dev/null; echo $?)" "7"
check "a native program with an if as a while body's last statement" "$(native_ran dropped_loop 'k = 0
n = 0
while n < 5 {
	n = n + 1
	if n > 2 { k = k + 1 }
}
exit(k)' >/dev/null; echo $?)" "3"
# two instances compare field by field (wiki/equality.md)
check "a native program compares two instances" "$(native_ran instances 'class Point { x: int; name: text; next: Point? }
print Point(1, "a", ø) == Point(1, "a", ø)
print Point(1, "a", ø) == Point(1, "b", ø)
print Point(1, "a", Point(2, "b", ø)) == Point(1, "a", Point(2, "b", ø))
print Point(1, "a", Point(2, "b", ø)) == Point(1, "a", Point(3, "b", ø))')" $'yes\nno\nyes\nno'
# the run's end, the program's `finished()`, which `on exit`, events and timers export (lib/events.wax): after a run that
# went well, its exit(0) too, never after a failure
finished_ran() {
	native_ran "$1" "export finished() := {
	print \"last\"
	return
}
print \"first\"
$2"
	echo "exit $?"
}
check "a native program's finished() runs after its main" "$(finished_ran finished_main)" $'first\nlast\nexit 0'
check "a native program's finished() runs after exit(0)" "$(finished_ran finished_exit 'exit(0)')" $'first\nlast\nexit 0'
check "a native program's finished() stays out of a failed run" "$(finished_ran finished_failed 'exit(3)')" $'first\nexit 3'
# the native wax (driver.wax, built by wax): `wax <program>` compiles with the wax.wasm beside it and runs the module;
# the one compile.sh built once for the compiler under test, shared by every script, which a check copies before changing,
# its tools beside it (tools_built)
native_wax=$(tools_built) || exit 1
native_folder=$(dirname "$wax")
printf '%s\n' 'print "Hello"' >"$stage/hello.wax"
check "wax hello.wax prints Hello" "$(cd "$stage" && "$native_wax" hello.wax 2>&1)" "Hello"
# the native wax's commands and options, one table (wax/extensions/native/commands.wax; card wax-help)
check "wax help lists the commands and the options" "$("$native_wax" help | grep -c -e '^  wax run ' -e '^  wax repl ' -e '^  wax test ' -e '^  wax version ' -e '^  --memory-gb ' -e '^  --seconds ')" "6"
check "wax --help and wax -h are wax help" "$([ "$("$native_wax" --help)" = "$("$native_wax" help)" ] && [ "$("$native_wax" -h)" = "$("$native_wax" help)" ] && echo same)" "same"
check "wax version shows wax's version, when the native wax was built and the compiler's stamp, as warp version does" "$("$native_wax" version | grep -c -e '^🕯 Wax [0-9.]* (/.*wax.wasm)$' -e '^the native wax · built 20[0-9][0-9]-[01][0-9]-[0-3][0-9] [0-2][0-9]:[0-5][0-9]$' -e '^wax.wasm ')" "3"
check "wax help starts with the version line" "$("$native_wax" help | head -1 | grep -c '^🕯 Wax ')" "1"
# a program's stored values are kept beside its file (wiki/keyword.md stored); code's for the run
mkdir -p "$stage/kept" && printf '%s\n' 'use storage' 'stored visits default 0' 'visits += 1' 'print visits' >"$stage/kept/visits.wax"
kept_ran() { (cd "$stage/kept" && "$native_wax" "$1" 2>&1); }
check "a stored variable is kept across runs" "$(kept_ran visits.wax; kept_ran visits.wax)" $'1\n2'
check "a program given as code keeps its values for the run" "$(kept_ran "$(cat "$stage/kept/visits.wax")")" "1"
check "stored values lie beside the program that keeps them" "$(ls "$stage/kept"; ls "$stage" | grep -c sqlite)" $'visits.database.sqlite\nvisits.wax\n0'
check "wax run runs a program" "$(cd "$stage" && "$native_wax" run hello.wax 2>&1)" "Hello"
check "wax repl is the console" "$(printf '%s\n' '20 + 22' | "$native_wax" repl 2>&1)" "42"
check "an unknown option is refused with the options, never run as code" "$("$native_wax" --nope 2>&1 | head -1; "$native_wax" --nope >/dev/null 2>&1; echo $?)" "wax: no option --nope; the options, before the command or file:
2"
printf '%s\n' 'x = 40000000000' 'x + 2' >"$stage/value.wax"
check "a native wax run shows the program's value" "$(cd "$stage" && "$native_wax" value.wax 2>&1)" "40000000002"
# a program named by an absolute path through a link, which WASI alone would not follow
mkdir -p "$stage/real" && cp "$stage/hello.wax" "$stage/real/" && ln -s "$stage/real" "$stage/linked"
check "a native wax run of a program through a link" "$("$native_wax" "$stage/linked/hello.wax" 2>&1)" "Hello"
# `wax test <areas>` runs the test/wax/run.sh of the tree the folder is in on those areas, its exit status the run's (a stand-in
# run.sh here, so the suite's own results stay untouched)
mkdir -p "$stage/tested/test/wax" && printf '%s\n' 'echo "$@"' 'exit 3' >"$stage/tested/test/wax/run.sh" && chmod +x "$stage/tested/test/wax/run.sh"
check "wax test runs the areas' tests" "$(cd "$stage/tested" && "$native_wax" test hello raise; echo "exit $?")" "--wait hello raise
exit 3"
# from a folder below the tree, where the script is found above it (a folder with no tree above would find this run's own,
# as the stage lies in it)
mkdir -p "$stage/tested/below/deeper"
check "wax test runs the tree's tests from a folder below it" "$(cd "$stage/tested/below/deeper" && "$native_wax" test hello; echo "exit $?")" "--wait hello
exit 3"
printf '%s\n' 'class Stretch { left: float, right: float }' 'use regex' 'print Stretch(1, 2).left' 'print replace_all("a b", " ", "-")' >"$stage/stretch.wax"
check "wax build builds a program whose class shares its name with one of the library's" "$(cd "$tree" && "$native_wax" build "$stage/stretch.wax" >/dev/null 2>&1 && "$stage/stretch" 2>&1)" $'1\na-b'
check "wax build makes a program a native executable named as it" "$(cd "$tree" && "$native_wax" build "$stage/hello.wax" >/dev/null 2>&1 && "$stage/hello" 2>&1)" "Hello"
# any program builds, one of garbage collected values too: each prints as under `wax run`, from a folder with a space too
mkdir -p "$stage/built here"
built_ran() {
	printf '%s\n' "$2" >"$stage/built here/$1.wax"
	"$native_wax" build "$stage/built here/$1.wax" >"$stage/$1.log" 2>&1 || { tail -5 "$stage/$1.log"; return 1; }
	"$stage/built here/$1" one two 2>&1
}
check "wax build builds a program of a map" "$(built_ran a_map 'ages = {"Ada": 36, "Alan": 41}
ages["Grace"] = 85
for name in ages.keys { print "${name} ${ages[name]}" }')" $'Ada 36\nAlan 41\nGrace 85'
check "a built program catches a raise" "$(built_ran a_catch 'xs = [1, 2, 3]
print (try xs#4 else 7)')" "7"
check "a built program's on exit runs at its end" "$(built_ran on_exit 'on exit { print "last" }
print "first"')" $'first\nlast'
check "a built program collects its garbage" "$(built_ran garbage 'length = 0
for i in 1 .. 300000 { length = length + #("item ${i}".split(" ")) }
print length')" "599998"
# a built program's tasks run at once (wax/extensions/native/tasks.c), with the results of a plain run
built_as_run() { [ "$(built_ran "$1" "$2")" = "$("$native_wax" --no-window "$stage/built here/$1.wax" 2>/dev/null)" ] && "$stage/built here/$1"; }
check "a built program's tasks give what a run's give: calls, blocks, a value captured, one given" "$(built_as_run tasks_given 'use tasks
table = [1.5, 2.5, 3.5]
slow(n: int) as int := { t = 0; for i in 1 to n { t += i % 3 }; t }
weighted(a: int, b: float, c: text) as text := "${a * b} ${c} ${table#2}"
inside(n: int) as int := { k = n * 2; job = go { slow(k) + 1 }; (await(job) as int) + 1 }
a = go weighted(2, 1.5, "x")
b = go { total = 0; for x in table { total += x }; total }
print await(a)
print await(b)
print inside(1000)
print await_all((1 to 3).map(n => go { slow(n * 1000) }))')" $'3 x 2.5\n7.5\n2003\n[1000, 2001, 3000]'
check "a built program's task reads and changes the program's values as a run's does" "$(built_as_run tasks_changed 'use tasks
rows = [1]
count = 0
held(n: int) as int := #rows + n
job = go held(2)
counting = go { count += 1; count }
print await(job)
print await(counting)')" $'3\n1'
check "a built program's task cancelled, paused, failed or awaited twice is as a run's" "$(built_as_run tasks_ended 'use tasks
spin(n: int) as int := { t = 0; for i in 1 to n { t += i % 7 }; t }
endless = go { spin(100000000000) }
cancel(endless)
print try await(endless) else "cancelled"
held = go { spin(1000) }
pause(held)
print await(held)
failing = go { [1, 2][5] }
print try await(failing) else "failed"
last = go spin(3000)
print await(last)
print await(last)')" $'cancelled\n3003\nfailed\n8998\n8998'
# more processor time than time passed: one of three tries, as a busy machine gives the threads their turns
overlapping() { local TIMEFORMAT='%R %U' try; for try in 1 2 3; do { time "$1" >/dev/null 2>&1; } 2>&1 | awk '{ exit !($2 > 1.2 * $1) }' && echo yes && return; done; echo no; }
check "a built program's tasks overlap" "$(built_ran tasks_beside 'use tasks
spin(n: int) as int := { t = 0; for i in 1 to n { t += i % 7 }; t }
for job in (1 to 4).map(n => go { spin(300000000 + n) }) { await(job) }' && overlapping "$stage/built here/tasks_beside")" "yes"
# each works on copies of the values as they are at its `go`, those that change them too
check "a built program's tasks that change their own copies overlap" "$(built_ran tasks_apart 'use tasks
counts = [0, 0]
spin(n: int) as int := { t = 0; for i in 1 to n { t += i % 7 }; t }
jobs = (1 to 4).map(n => go { counts#1 += n; spin(300000000 + n) * 0 + counts#1 })
counts#1 = 100
print await_all(jobs)
print counts' && overlapping "$stage/built here/tasks_apart")" $'[1, 2, 3, 4]\n[100, 0]\nyes'
check "a built program's tasks have a variable made inside an if as it is at each go" "$(built_ran tasks_within 'use tasks
right = 0
if right == 0 { x = 0; row = [0]; '"$(for n in $(seq 1 30); do echo -n "x = $n; row = [$n, $n]; job$n = go { x += 1; row.add(x); x * 100 + #row * 10 }; if await(job$n) as int == $n * 100 + 130 and x == $n and #row == 2 { right += 1 }; "; done)"' }
print right')" 30
check "a built program's tasks begun in a loop have the values of their round" "$(built_ran tasks_looped 'use tasks
total = 0
for n in 1 to 50 { x = n * 2; row = [n]; job = go { x += 1; row.add(x); x * 1000 + #row * 100 + row#1 }; total += 1; if await(job) as int == (n * 2 + 1) * 1000 + 200 + n and x == n * 2 and #row == 1 { total += 1 } }
print total')" 100
check "a built program's tasks begun in a loop change a shared variable" "$(built_ran tasks_adding 'use tasks
shared total = 0
jobs: list<Task> = []
for n in 1 to 20 { jobs.add(go { total += n }) }
for job in jobs { await job }
print total')" 210
check "a built program's task keeps its error, whatever the program changed since" "$(built_ran task_failing 'use tasks
rows = [1, 2]
failing = go { rows.add(3); rows#9 }
rows.add(4)
print try await(failing) else "caught"
print rows')" $'caught\n[1, 2, 4]'
# a build proves nothing: a law, a false one too, is only said to be unchecked (`wax verify` checks it)
check "wax build says that a program's laws are unchecked, and checks none" "$(built_ran unproved 'twice(n: int) as int := n * 3
law even: twice(2) == 4
print twice(21)') $(sed "s,$stage/built here/,,g" "$stage/unproved.log")" "63 unproved.wax is not certified: wax verify unproved.wax"
# lib/regex.wax, which fields_of brings, has a class Program as the types module has: the build links the latter's program
check "a built program reads its value's fields" "$(built_ran fields 'class Box { name: text, size: int }
print("${fields_of(Box("x", 3))} ${program.folder != ""}")')" '{name: "x", size: 3} yes'
check "a built program leaves no build folder" "$(ls "$stage/built here" | grep -c build)" "0"
# its wasm2c (wax/extensions/native/wabt.sh): beside the native wax where a release of wax carries it, else downloaded once
# into the user's cache folder; one whose checksum is not wax's is refused, and nothing of it stays
wabt_script="$tree/wax/extensions/native/wabt.sh"
wabt_release=$(sed -n 's/^WABT_RELEASE=//p' "$wabt_script")
# wax's folder in the user's cache folder under that home, by the system
cache_folder() { case $(uname -s) in Darwin) echo "$1/Library/Caches/wax" ;; *) echo "$1/.cache/wax" ;; esac; }
unset XDG_CACHE_HOME
built_from_home() { (cd "$stage" && HOME="$1" "$native_wax" build hello.wax >"$stage/home.log" 2>&1 && ./hello) || tail -3 "$stage/home.log"; }
mkdir -p "$stage/home" "$stage/refused" "$stage/bundled"
check "wax build downloads its wasm2c the first time" "$(built_from_home "$stage/home"; ls "$(cache_folder "$stage/home")" | grep -c "^$wabt_release\$")" $'Hello\n1'
sed -E 's/^([a-z]+-[a-z0-9_]+) [0-9a-f]{64}$/\1 0000000000000000000000000000000000000000000000000000000000000000/' "$wabt_script" >"$stage/refusing.sh"
check "a wasm2c of another checksum is refused" "$(bash "$stage/refusing.sh" --bundle linux-x86_64 "$stage/refused" 2>&1 | grep -c refused; ls "$stage/refused" | wc -l | tr -d ' ')" $'1\n0'
sed 's/^WABT_RELEASE=.*/WABT_RELEASE=wasm2c-none/' "$wabt_script" >"$stage/missing.sh"
check "a wasm2c that is not there to download is named" "$(bash "$stage/missing.sh" --bundle linux-x86_64 "$stage/refused" 2>&1 | grep '^wax build')" "wax build: the download of https://github.com/pannous/wabt/releases/download/wasm2c-none/wasm2c-linux-x86_64.tar.gz failed"
check "a release's wasm2c goes beside its native wax" "$("$wabt_script" --bundle linux-x86_64 "$stage/bundled" 2>&1; ls "$stage/bundled/$wabt_release/bin" "$stage/bundled/$wabt_release/LICENSE" | grep -c -e '^wasm2c$' -e LICENSE)" "2"
# an argument that names no program file is code, run as a program is (core/native/warp.warp is_warp_file)
check "wax runs code given in place of a file" "$("$native_wax" '1+1' 2>&1)" "2"
# wiki/Footguns.md "Index out of range": the native list's read and write check the place
check "a native list read and write past the end raise, and try catches them" "$("$native_wax" 'xs = [1, 2, 3]; (try xs#4 else 7) + (try { xs#4 = 0; 0 } else 1)' 2>&1)" "8"
check "a native list's places run from 1 and from -1, and one outside them is neither read nor written" "$("$native_wax" 'taken(xs: list<int>, at: int) as int := try xs#at else 0
put(xs: list<int>, at: int) as int := try { xs#at = 9; 1 } else 0
xs = [1, 2, 3]
[0, -4, 4, 2 ^ 70, 0 - 2 ^ 70, 1, -1].map(at => [taken(xs, at), put(xs, at)])' 2>&1)" "[[0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [1, 1], [3, 1]]"
# code given runs without a TMPDIR too, as under cron: its files go to the user's temporary folder
# no window under --no-window: a program calling a C function annotated `@Device` (wiki/c.md) stops at the call
check "wax --no-window refuses a program that opens a window" "$(cd "$stage" && printf '%s\n' "@Device InitWindow(width: i64, height: i64, title: text): ø from 'no_such_library'" 'InitWindow(8, 8, "shown")' >window.wax && "$native_wax" --no-window window.wax 2>&1; echo $?)" "wax: InitWindow from no_such_library opens a window or a sound device: refused under --no-window
1"
check "wax runs code given in place of a file without a TMPDIR" "$(env -u TMPDIR "$native_wax" '1+1' 2>&1)" "2"
check "a program file stays after its run" "$(cd "$stage" && "$native_wax" hello.wax >/dev/null && ls hello.wax)" "hello.wax"
# `wax` alone, the console: each line a module of its own, linked to the earlier lines' kept instances, so a definition
# stays for the lines after it and an effect happens once
check "the console keeps a definition and runs each line once" "$(printf '%s\n' 'f(x: int) as int := x * 2' 'print "once"' 'f(21)' | "$native_wax" 2>&1)" "once
42"
# a line that only prints defines nothing, though its module exports the exception tag: no later line runs it again
check "the console runs a line that only prints once, after a value" "$(printf '%s\n' 'x = 5' 'print "a"' 'x + 1' | "$native_wax" 2>&1)" "5
a
6"
# a program using a compiled module (use "m.wasm", extensions/wasm/modules.wax): the native wax links its instance
check "a native wax run links a module the program uses" "$(printf '%s\n' 'add(a: int, b: int) as int := a + b' >"$stage/adding.wax" && $wax "$compiler" "$stage/adding.wax" "$stage/adding.wasm" 2>&1 && "$native_wax" "use \"$stage/adding.wasm\"
add(40, 2)" 2>&1)" "42"
# a module the program uses gone before the run: said once, however many of its words the program calls
printf '%s\n' 'add(a: int, b: int) as int := a + b' 'twice(a: int) as int := a * 2' >"$stage/gone.wax" && $wax "$compiler" "$stage/gone.wax" "$stage/gone.wasm" >/dev/null 2>&1
printf '%s\n' "use \"$stage/gone.wasm\"" 'print add(1, 2)' 'print twice(3)' >"$stage/using_gone.wax" && $wax "$compiler" "$stage/using_gone.wax" "$stage/using_gone.wasm" >/dev/null 2>&1 && rm "$stage/gone.wasm"
check "a missing module is said once" "$("$native_wax" "$stage/using_gone.wasm" 2>&1 | grep -c 'no module')" "1"
# a console value is the line's exported global, one x every later line reads and its functions use
check "the console keeps a value for the lines after it" "$(printf '%s\n' 'x = 2' 'x + 1' 'f(a: int) as int := a * x' 'f(21)' 't = "ab"' 't + t' | "$native_wax" 2>&1)" "2
3
42
\"ab\"
\"abab\""
# the compiler's machine code, written beside wax.wasm by the first run at a heap size and read by the next ones: one
# for each heap size, the default (wax --help) and the one wax's own compiles take (compile.sh WAX_COMPILE_HEAP), in a
# copy of the native folder holding none yet, each size run twice
heap_sizes=$(printf '%s\n' "$("$native_wax" --help 2>&1 | grep -e '--heap-mb' | grep -o 'default [0-9]*')" "default ${WAX_COMPILE_HEAP[1]}" | sort -u | grep -c .)
kept_ran() { (cd "$stage" && "$stage/kept/wax" "$@" kept.wax >/dev/null); }
machine_code_kept() {
	rm -rf "$stage/kept" && cloned "$native_folder" "$stage/kept" && find "$stage/kept/wax-seed" -maxdepth 1 -name 'wax-*.cwasm' -delete && printf '%s\n' 'print "Hello"' >"$stage/kept.wax" || return
	kept_ran && kept_ran && kept_ran "${WAX_COMPILE_HEAP[@]}" && kept_ran "${WAX_COMPILE_HEAP[@]}" && ls "$stage/kept/wax-seed/" | grep -c '^wax-[0-9a-f]*\.cwasm$'
}
check "the native wax keeps the compiler's machine code beside it, one for each heap size" "$(machine_code_kept)" "$heap_sizes"
# a program run again unchanged runs from its machine code kept beside the compiler, never compiled; a change to a file
# it uses compiles it again
check "a program runs again from its kept machine code, compiled anew when a file it uses changes" "$(cd "$stage" && printf '%s\n' 'word() as text := "hi"' >used.wax && printf '%s\n' 'use "used.wax"' 'print word()' >using.wax && "$native_wax" using.wax && "$native_wax" using.wax && printf '%s\n' 'word() as text := "ho"' >used.wax && "$native_wax" using.wax 2>&1)" "hi
hi
ho"
# every spelling of a use names a file whose change compiles the program again, several on a line too (wiki/use.md)
kept_anew() { # <the line using second.wax after first.wax> — what the program says before and after second.wax changes
	(mkdir -p "$stage/anew" && cd "$stage/anew" && printf '%s\n' 'one() as int := 1' >first.wax && printf '%s\n' 'two() as int := 1' >second.wax && printf '%s\n' "$1" 'print one() + two()' >anew.wax && "$native_wax" anew.wax && printf '%s\n' 'two() as int := 5' >second.wax && "$native_wax" anew.wax) 2>/dev/null | paste -sd' ' -
}
for line in 'use first; use second' 'use first;use second' 'use first.wax; use second.wax' 'import first; import second' 'use "first.wax"; use "second.wax"' 'include "first.wax"; include "second.wax"' 'use folder'; do
	check "a program of '$line' is compiled anew when the second file changes" "$(kept_anew "$line")" "2 6"
done
# a module in a folder above, by its name with dots
check "a program is compiled anew when a module in a folder above changes" "$(mkdir -p "$stage/above/parts" "$stage/above/inner" && cd "$stage/above/inner" && for n in 1 2; do printf '%s\n' "part() as int := $n" >../parts/round.wax; printf '%s\n' 'use parts.round' 'print part()' >inner.wax; "$native_wax" inner.wax 2>/dev/null; done | paste -sd' ' -)" "1 2"
# a program's machine code is kept by its path too: a copy of it, byte for byte, names its own file in an error
check "a copy of a program names its own file in an error" "$(cd "$stage" && printf '%s\n' 'sum = 0; for int in [1, "a", 3] { sum += int }; sum' >copied.wax && cp copied.wax copy.wax && "$native_wax" copied.wax >/dev/null 2>&1; "$native_wax" copy.wax 2>&1 | grep -o '[a-z]*\.wax:1:[0-9]*')" "copy.wax:1:39"
# a compiled module given in place of a program runs as it is, with its arguments (as the compiler runs)
check "wax runs a compiled module with its arguments" "$(printf '%s\n' 'print args#2' >"$stage/arguments.wax" && "$native_wax" "$compiler" "$stage/arguments.wax" "$stage/arguments.wasm" && "$native_wax" "$stage/arguments.wasm" first second 2>&1)" "second"
# a module rebuilt without a word a program it runs imports: the run names that word and the module
check "a run names the word its module no longer exports" "$(cd "$stage" && printf '%s\n' 'one() as int := 1' 'two() as int := 2' >words.wax && "$native_wax" "$compiler" words.wax words.wasm && printf '%s\n' 'use "words.wasm"' 'print text(two())' >wording.wax && "$native_wax" "$compiler" wording.wax wording.wasm && printf '%s\n' 'one() as int := 1' >words.wax && "$native_wax" "$compiler" words.wax words.wasm && "$native_wax" wording.wasm 2>&1)" "wax: no two() → int in words.wasm"
# a used module's finished() runs when the run ends, after the program's own output (host.wax: the sound heard out)
check "a used module's finished runs at the run's end" "$(cd "$stage" && printf '%s\n' 'finished() := print "done"' 'word() as int := 1' >ending.wax && "$native_wax" "$compiler" ending.wax ending.wasm && printf '%s\n' 'use "ending.wasm"' 'print text(word())' >ended.wax && "$native_wax" ended.wax 2>&1)" "1
done"
# a link to the native wax (as a package manager installs one) finds the wax-seed/ beside the file itself
check "a link to the native wax runs a program" "$(ln -sf "$native_wax" "$stage/linked-wax" && "$stage/linked-wax" 'print "linked"' 2>&1)" "linked"
# a program's folder is its source's, wherever its module was written: wax's compiler run from source finds its types
check "the native wax runs wax's compiler from its source" "$(cd "$stage" && printf '%s\n' 'print "Hello"' >hello_source.wax && "$native_wax" "$tree/wax/compiler.wax" hello_source.wax hello_source.wasm && "$native_wax" hello_source.wasm 2>&1)" "Hello"
# and it finds the tree's standard library, the nearest folder lib at or above its own (core/paths.wax library_of)
check "wax's compiler run from its source uses a library module" "$(cd "$stage" && printf '%s\n' 'use version' 'print version 1.9 < version 1.10.0' >library_source.wax && "$native_wax" "$tree/wax/compiler.wax" library_source.wax library_source.wasm && "$native_wax" library_source.wasm 2>&1)" "yes"
# C calling back a function of the program run (lib/native/callbacks.h, extensions/native/host_words.wax): qsort
# compares by the program's c_callback_fired
cat >"$stage/sorted.wax" <<'PROGRAM'
qsort(base: int32, count: int, size: int, compare: int) := prim foreign("c", "qsort", base, count, size, compare)
memcpy(destination: int32, source: int, count: int): int := prim foreign("c", "memcpy", destination, source, count)
c_callback_pointer(slot: int): int := prim foreign("c", "c_callback_pointer", slot)
address(at: int): int32 := prim i32.wrap_i64(at)
set_word(at: int, w: int) := prim i32.store(at, w)
word(at: int): int := prim i32.load(at)
ARRAY_AT := 2048
SCRATCH_AT := 3072
# C's compare of the two ints it points at
c_callback_fired(slot: int, a: int, b: int, c: int, d: int, e: int, f: int): int := {
	memcpy(address(SCRATCH_AT), a, 4)
	memcpy(address(SCRATCH_AT + 4), b, 4)
	word(SCRATCH_AT) - word(SCRATCH_AT + 4)
}
set_word(ARRAY_AT, 3)
set_word(ARRAY_AT + 4, 1)
set_word(ARRAY_AT + 8, 2)
qsort(address(ARRAY_AT), 3, 4, c_callback_pointer(0))
print "${word(ARRAY_AT)} ${word(ARRAY_AT + 4)} ${word(ARRAY_AT + 8)}"
PROGRAM
check "C calls back a function of the program the native wax runs" "$(cd "$stage" && "$native_wax" sorted.wax 2>&1)" "1 2 3"
# texts in a native program, held in its memory (types/memory_texts.wax): literals, + and interpolation,
# equality, print, and a text passed to C
check "a native program's texts" "$(native_ran texts 'strlen(s: text): i64 from '"'"'c'"'"'
name = "wax"
greeting = "hello " + name
print greeting
print "${greeting} has ${strlen(greeting)} bytes"
print(if name == "wax" then "same" else "other")')" "hello wax
hello wax has 9 bytes
same"
# a text pattern compares the value's bytes, never its address in the memory (wiki/pattern-matching.md, `match "bob" { "alice" => … }`)
check "a native program matches a text it built against a literal" "$(native_ran text_match 'name = "w" + "ax"
print(match name { "wax" => "matched"; _ => "missed" })')" "matched"
# lists in a native program, held in its memory (types/memory_lists.wax): literals, #, items, add, a loop,
# lists of texts and of ints passed between functions
check "a native program's lists" "$(native_ran lists 'total(xs: list<int>) as int := {
	sum = 0
	for x in xs { sum = sum + x }
	sum
}
names = ["ada", "bo"]
names.add("cy")
numbers = [3, 4]
for at in 1 to 10 { numbers.add(at) }
print "${#names} names, the last ${names#3}"
print "${#numbers} numbers, total ${total(numbers)}, the third ${numbers#3}"')" "3 names, the last cy
12 numbers, total 62, the third 1"
check "a native program's lists joined and copied" "$(native_ran joined 'xs = ["a"] + ["b", "c"]
ys = copy(xs)
ys.add("d")
print xs.join("+") + " " + ys.join("+")')" "a+b+c a+b+c+d"
check "a native program's slices count from the end" "$(native_ran slices 'four = [10, 20, 30, 40]
print "${four[-2 ..]} ${four[0 .. -1]} ${four#(1 to -1)} ${four#(-2 to -1)} ${#four[0 .. 0]}"
print "abcd"[-2 ..] + " " + "abcd"[0 .. -1] + " " + "abcd"#(-2 to -1)')" "[30, 40] [10, 20, 30] [10, 20, 30, 40] [30, 40] 0
cd abc cd"
# records in a native program, held in its memory (types/memory_lists.wax): a class's instance, its fields read and
# written, a Range's slices
check "a native program's records" "$(native_ran records 'class Point { x: int; label: text }
p = Point{x: 3, label: "a"}
p.x = p.x + 4
print "${p.label} ${p.x}"')" "a 7"
# maps in a native program, held in its memory (types/memory_lists.wax): a literal, an entry read, changed and added,
# a count, a walk of its keys and values, and enough keys that it finds them by their hash
check "a native program's maps" "$(native_ran maps 'ages = {ada: 36, bo: 7}
ages["bo"] = 8
ages["cy"] = 1
for at in 1 to 10 { ages["k${at}"] = at }
for name, age in ages { if age > 5 { print "${name} ${age}" } }
print "${#ages} ages, k7 is ${ages["k7"]}, has zed: ${ages.has("zed")}"')" "ada 36
bo 8
k6 6
k7 7
k8 8
k9 9
k10 10
13 ages, k7 is 7, has zed: no"
check "a native program's slices" "$(native_ran slices 'xs = ["a", "b", "c"]
print xs[.. 2].join("+") + " " + xs.drop(1).join("+")')" "a+b b+c"
check "a native slice and its list each keep their items when the other is written" "$(native_ran slice_writes 'xs = [1, 2, 3, 4]
ys = xs[1 .. 3]
xs#2 = 20
ys#2 = 30
ys.add(5)
xs.add(6)
print xs.join(",") + " " + ys.join(",")')" "1,20,3,4,6 2,30,5"
# a module's `export` is exported by the program that uses it too, under its plain name: C calls back the module's
# c_callback_fired though the program defines none
cat >"$stage/comparing.wax" <<'MODULE'
memcpy(destination: int32, source: int, count: int): int := prim foreign("c", "memcpy", destination, source, count)
word(at: int): int := prim i32.load(at)
SCRATCH_AT := 3072
export c_callback_fired(slot: int, a: int, b: int, c: int, d: int, e: int, f: int): int := {
	memcpy(prim i32.wrap_i64(SCRATCH_AT), a, 4)
	memcpy(prim i32.wrap_i64(SCRATCH_AT + 4), b, 4)
	word(SCRATCH_AT) - word(SCRATCH_AT + 4)
}
MODULE
cat >"$stage/sorting.wax" <<'PROGRAM'
use "comparing.wax"
qsort(base: int32, count: int, size: int, compare: int) := prim foreign("c", "qsort", base, count, size, compare)
c_callback_pointer(slot: int): int := prim foreign("c", "c_callback_pointer", slot)
set_word(at: int, w: int) := prim i32.store(at, w)
item(at: int): int := prim i32.load(at)
ARRAY_AT := 2048
set_word(ARRAY_AT, 2)
set_word(ARRAY_AT + 4, 3)
set_word(ARRAY_AT + 8, 1)
qsort(prim i32.wrap_i64(ARRAY_AT), 3, 4, c_callback_pointer(0))
print "${item(ARRAY_AT)} ${item(ARRAY_AT + 4)} ${item(ARRAY_AT + 8)}"
PROGRAM
check "C calls back the export of a module the program uses" "$(cd "$stage" && "$native_wax" sorting.wax 2>&1)" "1 2 3"
# a run within caps, as scripts/guarded.sh's (warp-supervisor 2026-11-22, after a runaway wax took 90 GB): one past
# its time cap stops and names the cap and the program
printf 'n = 0\nwhile yes { n = n + 1 }\n' >"$stage/spinning.wax"
check "a run past its time cap stops, naming the cap and the program" "$(cd "$stage" && "$native_wax" --seconds 1 spinning.wax 2>&1 | grep -o 'wax: spinning.wax ran past the time cap of 1 s')" "wax: spinning.wax ran past the time cap of 1 s"
# Ctrl+C ends the console's running line, a loop here, and the next line is answered
console_interrupted() {
	python3 - "$native_wax" <<'EOF'
import signal, subprocess, sys
console = subprocess.Popen([sys.argv[1]], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
console.stdin.write('print "looping"; n = 0; while yes { n += 1 }\n')
console.stdin.flush()
print(console.stdout.readline(), end="")
console.send_signal(signal.SIGINT)
print(console.communicate("1000 + 234\n", timeout=300)[0], end="")
EOF
}
check "Ctrl+C ends the running line and the console stays" "$(console_interrupted)" "looping
stopped by Ctrl+C
1234"
# the console on a terminal edits its line (wax/extensions/native/editing.wax): each line typed with the keys' escape
# sequences as macOS Terminal, iTerm and xterm send them, on a pseudo terminal, HOME the stage so the history is the
# session's; what the console shows for each line, one a line
console_typed() {
	HOME="$stage" python3 - "$native_wax" "$@" <<'EOF'
import os, pty, re, select, signal, sys, time
# a line's run is over when the prompt starts a new line (each key redraws it after a carriage return)
PROMPT, NEXT_PROMPT, WAIT_SECONDS = "› ".encode(), "\n› ".encode(), 60
child, terminal = pty.fork()
if child == 0:
    os.execv(sys.argv[1], [sys.argv[1]])
output = b""
def read_until(mark: bytes, count: int) -> None:
    global output
    end = time.time() + WAIT_SECONDS
    while output.count(mark) < count and time.time() < end:
        if select.select([terminal], [], [], 0.2)[0]:
            output += os.read(terminal, 4096)
read_until(PROMPT, 1)
for typed in sys.argv[2:]:
    start = len(output)
    os.write(terminal, os.fsencode(typed) + b"\r")
    read_until(NEXT_PROMPT, output.count(NEXT_PROMPT) + 1)
    lines = [part.rstrip("\r").split("\r")[-1].strip() for part in re.sub(rb"\x1b\[[0-9;]*[A-Za-z]", b"", output[start:]).decode(errors="replace").split("\n")]
    print(" ".join(line for line in lines if line and not line.startswith("›")))
os.write(terminal, b"\x04")
end = time.time() + WAIT_SECONDS
while os.waitpid(child, os.WNOHANG)[0] == 0:
    if time.time() > end:
        print("the console did not end on Ctrl+D")
        os.kill(child, signal.SIGKILL)
        break
    # (read on: a terminal's process ends only once what it wrote is read)
    if select.select([terminal], [], [], 0.2)[0]:
        try:
            os.read(terminal, 4096)
        except OSError:
            pass
EOF
}
# what a command says on a terminal where nobody types; "waited" when it reads until it is stopped
said_untyped() {
	python3 - "$@" <<'EOF'
import os, pty, select, signal, sys, time
WAIT_SECONDS = 60
child, terminal = pty.fork()
if child == 0:
    os.execv(sys.argv[1], sys.argv[1:])
said, end = b"", time.time() + WAIT_SECONDS
while time.time() < end:
    if select.select([terminal], [], [], 0.2)[0]:
        try:
            part = os.read(terminal, 4096)
        except OSError:
            break
        if not part:
            break
        said += part
else:
    os.kill(child, signal.SIGKILL)
    said += b"waited"
print(said.decode(errors="replace").replace("\r", "").strip())
EOF
}
printf 'sqrt\n' >"$stage/rooted.wax"
check "a program that is a function says so at once on a terminal, run and built, and still takes what is piped in" "$(said_untyped "$native_wax" "$stage/rooted.wax"
	"$native_wax" build "$stage/rooted.wax" >/dev/null 2>&1; said_untyped "$stage/rooted"; echo 9 | "$stage/rooted" 2>&1)" "(float) -> float
(float) -> float
3"
LEFT=$'\e[D' RIGHT=$'\e[C' UP=$'\e[A' HOME_KEY=$'\e[H' END_KEY=$'\e[F' DELETE=$'\e[3~' BACKSPACE=$'\x7f' CTRL_A=$'\x01' CTRL_E=$'\x05'
ALT_LEFT=$'\e[1;3D' ALT_DELETE=$'\e[3;3~' ALT_BACKSPACE=$'\e\x7f'
check "the console edits its line: arrows, Home/End, Ctrl+A/E, deletes, word moves, the lines before" "$(console_typed \
	"50+1" "+1${HOME_KEY}41${END_KEY}*1" "+1${CTRL_A}44${CTRL_E}*1" "4196${LEFT}${LEFT}${LEFT}${DELETE}" "4${LEFT}3${RIGHT}0" \
	"foo bar 47${HOME_KEY}${ALT_DELETE}${ALT_DELETE}" "49 foo bar${ALT_BACKSPACE}${ALT_BACKSPACE}" "2 * 2${ALT_LEFT}${ALT_LEFT}${ALT_LEFT}1" \
	"print \"aé\"${LEFT}${LEFT}${BACKSPACE}" "${UP}${UP}" 2>&1)" "51
42
45
496
340
47
49
24
é
24"
# an enum of cases without fields in a native program, each case its tag (notes/native.md); an uncaught raise its text on
# stderr and exit status 1
check "a native program picks and compares an enum's cases" "$(native_ran coins 'enum Coin { Penny, Dime }
pick(x: int): Coin := if x > 0 then Dime else Penny
exit(if pick(1) == Dime then 3 else 4)' >/dev/null; echo $?)" "3"
check "a native program's uncaught raise says its text and exits with 1" "$(native_ran raising 'raise "out of coins"'; echo "exit $?")" "out of coins
exit 1"
# a typed list in a native program hands C its own items, packed at their width: C sums them and writes into them
printf '%s\n' '#include <stdint.h>' 'double sum_f32(float* p, int64_t bytes) { double s = 0; for (int64_t i = 0; i < bytes / 4; i++) s += p[i]; return s; }' 'void halved(float* p, int64_t bytes) { for (int64_t i = 0; i < bytes / 4; i++) p[i] /= 2; }' >"$stage/native_items.c"
check "a native list<float32> crosses as C's floats, and C's writes are seen" "$(printf '%s\n' "sum_f32(xs: list<float32>, size: length): f64 from 'c'" "halved(xs: list<float32>, size: length): ø from 'c'" 'xs: list<float32> = [float32(0.5), float32(1.25), float32(4.0)]' 'halved(xs)' 'print(text(sum_f32(xs)) + " " + text(float(xs#2)))' >"$stage/native_items.wax" && "$tree/wax/extensions/native/build.sh" "$compiler" "$stage/native_items.wax" "$stage/native_items" "$stage/native_items.c" 2>&1 && "$stage/native_items" 2>&1)" "2.875 0.625"
check "C's doubles cross both ways, whatever their bits" "$("$native_wax" "$(printf '%s\n' 'use m' 'print(fmin(3.5, 2.1))' 'print(fmin(3.0, 4.5))' 'print(fmin(1e300, -3.5))')" 2>&1)" "$(printf '2.1\n3\n-3.5')"
# code given in place of a file, on the command line or to the console, is read in the current folder and its errors
# name its line alone, as no file holds it (wiki/cli.md)
check "wax names the line of code given in place of a file" "$("$native_wax" 'x = "abc' 2>&1 | grep -c '^line 1:5: this text is never closed')" "1"
# a listener whose event nothing emits never runs: compiling says so, naming the nearest event (wiki/signal.md)
check "a misspelled event is named" "$("$native_wax" 'on clik { print 1 }' 2>&1 | grep -c 'nothing emits clik.*click')" "1"
# what a compile says is kept with the program's machine code: a run of the kept code says it again
check "a program run again says its compile's hints again" "$(printf '%s\n' 'on clik { print 1 }' >"$stage/misspelled.wax"; for _ in 1 2; do "$native_wax" "$stage/misspelled.wax" 2>&1 | grep -c 'nothing emits clik.*click'; done)" $'1\n1'
# a fast build of a program is its own: a plain run after it computes with exact ints (wiki/fast.md)
printf '%s\n' 'print 9223372036854775807 + 1' >"$stage/past_word.wax"
check "wax fast runs a program's file, its ints wrapping" "$("$native_wax" fast "$stage/past_word.wax" 2>&1)" "-9223372036854775808"
check "a plain run after a fast one is exact" "$("$native_wax" "$stage/past_word.wax" 2>&1)" "9223372036854775808"
check "an event of the page is known" "$("$native_wax" 'html{ form{ on submit { print 1 } } }' 2>&1 | grep -c 'nothing emits')" "0"
check "the console names the line of an error" "$(printf '%s\n' 'x = "abc' | "$native_wax" 2>&1 | grep -c '^line 1:5: this text is never closed')" "1"
printf '%s\n' 'twice(x: int) as int := x * 2' >"$stage/helper.wax"
check "code given uses a file of the current folder" "$(cd "$stage" && "$native_wax" 'use "helper.wax"; twice(21)' 2>&1)" "42"
check "wax - runs the program standard input gives" "$(printf '%s\n' 'print 1 + 1' | "$native_wax" - 2>&1)" "2"
# hello compiled by a compiler run from source with no warm state yet, in a folder named <name> holding copies of the
# folders given (wax's own, and lib where it sits beside it as in wax's tree) but the provers (wax/prove),
# which are no part of the compiler, and run; each copy of wax's compiler compiles itself from cold (about 50 s), so
# the checks after share the copies
cold_hello() {
	local folder="$stage/$1"
	shift
	rm -rf "$folder" && mkdir -p "$folder" && cp -R "$@" "$folder/" && : >"$folder/wax/warm.packed" && : >"$folder/wax/types.wasm" && rm -rf "$folder/wax/prove" && printf '%s\n' 'print "Hello"' >"$folder/hello.wax" && cd "$folder" && "$native_wax" "$folder/wax/compiler.wax" hello.wax hello.wasm 2>&1 && "$native_wax" hello.wasm 2>&1
}
check "a compiler with no library beside it compiles hello" "$(cold_hello bare "$tree/wax")" "Hello"
# a compiler with no lib beside it nor one folder above it refuses a program that uses the library, saying so
printf '%s\n' 'use version' >"$stage/uses_library.wax"
check "a compiler with no library beside it nor above it says so where a program uses it" "$(cd "$stage" && "$native_wax" "$stage/bare/wax/compiler.wax" uses_library.wax uses_library.wasm 2>&1 | grep -c 'no standard library: no folder lib beside .*/bare/wax or above it')" "1"
# a library file's use of a types module file, `use "types/host.wax"`, is read in the compiler's folder
check "a compiler in wax's tree, the library beside its folder, compiles hello" "$(cold_hello tree "$tree/wax" "$tree/lib")" "Hello"
# an option before the program is told to it (the user: every run of a painting program headless, --no-window): `--no-window` makes it windowless, a program without it is not
printf '%s\n' 'use os' 'print windowless()' >"$stage/windowless.wax"
check "wax --no-window runs the program windowless" "$(cd "$stage" && "$native_wax" --no-window windowless.wax 2>&1; "$native_wax" windowless.wax 2>&1)" "yes
no"
# `wax verify <file>` runs the verify program beside its compiler on the file, from any folder
# the programs verified here are files of their own, which scripts/certify.sh --check sweeps
cp "$(dirname "$0")/native_axiom_only.wax" "$stage/axiom_only.wax"
check "wax verify gives each axiom and law its verdict, from any folder" "$(cd "$stage" && "$native_wax" verify axiom_only.wax 2>&1 | grep -v '^rests on: ')" "choice: Axiom"
# a module the program and another used module both use is one file, so it starts once (wiki/use.md "the order statements run in")
printf '%s\n' 'print "starts"' 'same(n: int) as int := n' >"$stage/once.wax"
printf '%s\n' 'use "once.wasm"' 'twice(n: int) as int := same(n) * 2' >"$stage/once_more.wax"
printf '%s\n' 'use "once.wasm"' 'use "once_more.wasm"' 'print twice(same(3))' >"$stage/once_used.wax"
check "a module two others use starts once in a direct run" "$(cd "$stage" && "$native_wax" build --wasm once.wax && "$native_wax" build --wasm once_more.wax && "$native_wax" once_used.wax 2>&1)" "starts
6"
# a trial the run's stack ends says nothing of its law (wiki/proof.md, Untested), one that raises breaks it
printf '%s\n' 'power(n: nat): nat := match n { zero => 1; successor(k) => power(k) * 2 }' 'law doubled(n: nat): power(n) % 7 < 5' >"$stage/deep.wax"
check "a law whose trial runs out of stack is Untested, saying why" "$(cd "$stage" && "$native_wax" verify deep.wax 2>/dev/null | grep '^doubled: ')" "doubled: Untested, its trial ran out of stack"
printf '%s\n' 'power(n: nat): nat := match n { zero => 1; successor(k) => power(k) * 2 }' 'print "hello"' 'law power(n) % 7 < 5' 'law later(i: int): i + 1 > i' >"$stage/nameless.wax"
check "a law without a name whose trial stops is shown once, by its statement" "$(cd "$stage" && "$native_wax" verify nameless.wax 2>/dev/null | grep -v '^rests on: ')" "power(n) % 7 < 5, for every n: nat: Untested, its trial ran out of stack
later: Proved"
printf '%s\n' 'double(n: nat): nat := match n { zero => 0; successor(k) => double(k) + 2 }' 'law wrong(n: nat): double(n) == n' 'law both(a: nat, b: nat): double(b) == b or a > 5' >"$stage/wrong.wax"
check "a counterexample is found before a larger trial runs out of stack" "$(cd "$stage" && "$native_wax" verify wrong.wax 2>/dev/null | grep -v '^rests on: ')" "wrong: FAILED, counterexample n = 1
both: FAILED, counterexample a = 0, b = 1"
printf '%s\n' 'at(i: int): int := if i > 5 then raise "past" else i' 'law kept(i: int): at(i) == i' >"$stage/raising.wax"
check "a law whose trial raises is FAILED" "$(cd "$stage" && "$native_wax" verify raising.wax 2>/dev/null | grep -c '^kept: FAILED')" "1"
# a check that runs out of memory keeps the verdicts before and names the law it was at
printf '%s\n' 'down(n: int where n ≥ 0) as int := if n == 0 then 0 else down(n - 1)' 'law quick(n: int): n + 0 == n' 'law long(): down(600000) == 0' 'law after(n: int): 0 + n == n' >"$stage/stopping.wax"
check "a wax verify that runs out of memory keeps the verdicts before and names the law it stopped at" "$(cd "$stage" && "$native_wax" --heap-mb 400 verify stopping.wax 2>&1 | grep -aoE '^quick: Proved|stopped at the law long')" "quick: Proved
stopped at the law long"
# a check is no run of the program: what waits for the run's end (`on exit`, events) is not called, and wax proved runs
# it once, after the program
printf '%s\n' 'on exit { eprint "left" }' 'law same(n: int): n == n + 0' 'print "runs"' >"$stage/leaving.wax"
check "wax verify leaves a program's on exit alone" "$(cd "$stage" && "$native_wax" verify leaving.wax 2>&1 | grep -v '^rests on: ')" "same: Proved"
# the laws wax verify tries, and the top level they need, reach no more than a program under --sandbox (wiki/cli.md "Proofs")
mkdir -p "$stage/checked/inside" && cat >"$stage/checked/inside/writes.wax" <<PROGRAM
write("$stage/checked/top.txt", "x")
puts(n: int) as bool := { write("$stage/checked/law.txt", "x"); yes }
law puts_true(n: int): puts(n)
PROGRAM
check "wax verify lets neither a program's top level nor its laws write outside the folder" "$(cd "$stage/checked/inside" && "$native_wax" verify writes.wax >/dev/null 2>&1; ls "$stage/checked")" "inside"
printf 'hidden' >"$stage/checked/secret.txt"
printf '%s\n' "seen(n: int) as bool := read(\"$stage/checked/secret.txt\") == \"hidden\"" 'law secret(n: int): seen(n)' >"$stage/checked/inside/reads.wax"
read_outside() { (cd "$stage/checked/inside" && "$native_wax" verify "$@" reads.wax 2>/dev/null | grep -c '^secret: Tested'); }
check "a law reads a file outside the folder only with wax verify --unsandboxed" "$(read_outside) $(read_outside --unsandboxed)" "0 1"
# such a law was not judged: no counterexample, the file named; one of a file missing in the folder is judged
cat >"$stage/checked/inside/refused.wax" <<PROGRAM
puts(n: int) as bool := { write("$stage/checked/law.txt", "x"); yes }
seen(n: int) as bool := read("$stage/checked/secret.txt") == "hidden"
missing(n: int) as bool := not exists("nowhere.txt")
law secret(n: int): seen(n)
law puts_true(n: int): puts(n)
law unfound(n: int): missing(n)
PROGRAM
check "a law whose file the sandbox refused is Untested, naming the file and the option that grants it" "$(cd "$stage/checked/inside" && "$native_wax" verify refused.wax 2>/dev/null | grep -v '^rests on: ')" "secret: Untested, its trial needs $stage/checked/secret.txt, which wax verify --unsandboxed grants
puts_true: Untested, its trial needs $stage/checked/law.txt, which wax verify --unsandboxed grants
unfound: Tested"
# only the trials are held to the folder: what follows them, a build's compile and the program of wax proved, is not
printf 'print missing_word\n' >"$stage/checked/typo.wax"
check "wax build names the error of a program outside the current folder" "$(cd "$stage/checked/inside" && "$native_wax" build --wasm ../typo.wax 2>&1 | grep -c 'typo.wax line 1:7: nothing defines missing_word')" "1"
printf '%s\n' 'double(n: int) as int := n + n' 'law doubled(n: int): double(n) == 2 * n' "print read(\"$stage/checked/secret.txt\")" >"$stage/checked/inside/proved.wax"
check "the program of wax proved reads a file outside the folder" "$(cd "$stage/checked/inside" && "$native_wax" proved proved.wax 2>/dev/null)" "hidden"
check "wax proved runs a program's on exit once, at its end" "$(cd "$stage" && "$native_wax" proved leaving.wax 2>&1)" "runs
left"
# whatever the check refuses in a used module fails it too, though no law reaches it and every law is proved
verified_beside() { printf '%s\n' "$2" 'shared(n: int) as int := n + 1' >"$stage/$1.wax"; printf '%s\n' "use \"$1.wax\"" 'law next(n: int): shared(n) == n + 1' >"$stage/$1_user.wax"; (cd "$stage" && "$native_wax" verify "$1_user.wax" 2>&1; echo "exit $?") | grep -oE 'refused by [a-z ]+|^exit .*' | uniq; }
check "wax verify fails on a type error in what a used module exports" "$(verified_beside exports_typo 'export broken() as int := "text" * []')" "refused by argument type
exit 1"
check "wax verify fails on a false condition in what a used module exports" "$(verified_beside exports_false $'root(n: int where it >= 0) as int := n\nexport broken() as int := root(-3)')" "refused by condition
exit 1"
check "wax verify names an enum of a used module the kernel refuses, which stays data, and passes" "$(verified_beside kept_enum 'enum Loop { make(turn: (Loop) -> int), stop }')" "refused by strict positivity
exit 0"
check "wax verify passes a used module whose exports hold" "$(verified_beside exports_fine 'export fine() as int := 3')" "exit 0"
# `wax verify` ends with the line of what the verdicts rest on (wiki/cli.md "Proofs"): a program's axioms its laws rest
# on, the kernel's claims and its files; wax check and wax trust are wax verify
check "wax verify lists the kernel's files on its rests-on line" "$(cd "$stage" && "$native_wax" verify axiom_only.wax 2>&1 | grep -c '^rests on: .*kernel/terms.wax')" "1"
check "wax check and wax trust are wax verify, with a note" "$(cd "$stage" && "$native_wax" trust axiom_only.wax 2>&1 | head -2 && "$native_wax" check axiom_only.wax 2>&1 | head -1)" "got it: wax trust is wax verify
choice: Axiom
got it: wax check is wax verify"
cp "$(dirname "$0")/native_resting.wax" "$stage/resting.wax"
check "wax verify of a program names the axioms its laws rest on first" "$(cd "$stage" && "$native_wax" verify resting.wax | grep -c '^rests on: fact, given, ')" "1"
check "wax verify of a file it cannot read says so and nothing more" "$(cd "$stage" && "$native_wax" verify nosuch.wax 2>&1; echo "exit $?")" "cannot read nosuch.wax
exit 1"
# a native wax built standalone holds its seed (build.sh --standalone): it runs with no seed folder beside it, its seed
# unpacked into the cache folder of the user's home once
native_wax_built "$stage/standalone" --standalone >/dev/null && rm -rf "$stage/standalone/wax-seed"
check "a standalone wax runs a program and verifies a file with no seed folder beside it" "$(cd "$stage" && HOME="$stage/home" "$stage/standalone/wax" hello.wax 2>&1 && HOME="$stage/home" "$stage/standalone/wax" verify axiom_only.wax 2>&1 | grep -v '^rests on: ')" "Hello
choice: Axiom"
check "a standalone wax keeps its seed in the system's cache folder" "$(ls "$(cache_folder "$stage/home")" | grep -c '^seed-')" "1"
[ "$(uname -s)" = Darwin ] || check "a standalone wax follows XDG_CACHE_HOME" "$(cd "$stage" && XDG_CACHE_HOME="$stage/caches" "$stage/standalone/wax" hello.wax 2>&1; ls "$stage/caches/wax" | grep -c '^seed-')" "Hello
1"
# the first run of a new standalone wax deletes the seeds no run used for three days, in a cache folder of the test's own
seeds=$(cache_folder "$stage/seeds") && mkdir -p "$seeds"/{seed-old,seed-held,seed-recent,other-old} && touch -t 202001010000 "$seeds"/{seed-old,seed-held,other-old}
python3 -c 'import fcntl, os, sys, time; fcntl.flock(os.open(sys.argv[1], os.O_RDONLY), fcntl.LOCK_SH); print("held", flush=True); time.sleep(600)' "$seeds/seed-held" >"$stage/holding" & holder=$!
for ((waited = 0; waited < 100; waited++)); do [ -s "$stage/holding" ] && break; sleep 0.1; done
seeds_after_run() { (cd "$stage" && HOME="$stage/seeds" "$stage/standalone/wax" hello.wax 2>&1); ls -A "$seeds" | sed -E 's/^seed-[0-9a-f]{6,}$/its own/' | sort; }
check "a new standalone wax deletes the old seeds no run holds" "$(seeds_after_run)" "$(printf '%s\n' Hello "its own" other-old seed-held seed-recent)"
kill "$holder"
own_seed=$(find "$seeds" -maxdepth 1 -name 'seed-*[0-9]*') && touch -t 202001010000 "$own_seed"
check "a run marks its seed as used" "$(seeds_after_run >/dev/null; find "$own_seed" -maxdepth 0 -mtime -1 | wc -l | tr -d ' ')" "1"
# a seed is kept for a day after its last use
unused_hours() { python3 -c 'import os, sys, time; os.utime(sys.argv[1], (time.time() - 3600 * int(sys.argv[2]),) * 2)' "$1" "$2"; }
rm -rf "$own_seed" && mkdir -p "$seeds"/{seed-today,seed-yesterday} && unused_hours "$seeds/seed-today" 20 && unused_hours "$seeds/seed-yesterday" 30
check "a new standalone wax deletes a seed unused for more than a day" "$(seeds_after_run | grep -E 'today|yesterday')" "seed-today"
# and wasmtime's static library beside the shared one (warp's scripts/wasmtime-c-api.sh) is linked into it whole
# the libraries an executable loads beyond the system's own
libraries_beyond_system() {
	case $(uname -s) in
	Darwin) otool -L "$1" | tail -n +2 | grep -v libSystem ;;
	MINGW* | MSYS*) llvm-objdump -p "$1.exe" | sed -n 's/.*DLL Name: //p' | grep -viE '^(kernel32|ntdll|ucrtbase|msvcrt|advapi32|user32|ws2_32|bcrypt|bcryptprimitives|userenv|shell32|ole32|oleaut32|psapi|dbghelp|crypt32|secur32|synchronization|api-ms-win-.*)\.dll$' ;;
	*) ldd "$1" | grep -vE 'linux-vdso|ld-linux|lib(c|m|dl|rt|pthread|gcc_s)\.so' ;;
	esac
}
if [ -f "$stage/standalone/lib/libwarp_wasmtime.a" ]; then
	check "a standalone wax needs no library but the system's" "$(libraries_beyond_system "$stage/standalone/wax")" ""
else skipped "a standalone wax needs no library but the system's" "no static libwarp_wasmtime.a beside this machine's wax"; fi
# `wax format <file>` writes the program in canonical spelling in place, by the compiler beside it (wiki/cli.md "Formatting"):
# a copy of a program of the stage, formatted and read, a refusal said
format_read() { (cd "$stage" && cp "$1" "$2" && "$native_wax" format "$2" 2>/dev/null || echo "format failed"; cat "$2"); }
printf '%s\n' 'x = 1+2' 'f(a)= a*2' >"$stage/unformatted.wax"
check "wax format prints the program in canonical spelling" "$(format_read unformatted.wax spelled.wax)" "x = 1 + 2
f(a) = a * 2"
# a record's instance is the C struct of its fields: C reads each at C's offset, and sees a field the program sets
check "a native record crosses to C as the struct its fields make" "$(native_ran record_struct 'class Pair { tag: int32; weight: float; label: text }
field_i32(at: Pair, offset: int): int32 := prim foreign("c", "field_i32", at, offset)
field_f64(at: Pair, offset: int): float := prim foreign("c", "field_f64", at, offset)
pair = Pair(tag: int32(3), weight: 2.5, label: "seven")
pair.weight = 4.5
print "${field_i32(pair, 0)} ${field_f64(pair, 8)} ${pair.label}"')" "3 4.5 seven"
# a function value is held in the memory: a closure keeps what it captures, and a function is given by its name
check "a native function value runs, its captures kept and a function given by name" "$(native_ran function_values 'step = 3
moved: (int) -> int = x => x + step
twice(f: (int) -> int, x: int): int := f(f(x))
negated(x: int): int := 0 - x
print "${twice(moved, 1)} ${twice(negated, 5)} ${moved(10)} ${[1, 2, 3].contains(2)}"')" "7 5 13 yes"
# an optional is held in the memory: a plain value in its box, a record as itself, ø told apart from both
check "a native optional holds a number, a record or ø" "$(native_ran optionals 'class Pair { left: int; right: int }
paired(n: int): Pair? := if n > 0 then Pair(left: n, right: n * 2) else ø
half(x: float): float? := if x > 0.0 then x / 2.0 else ø
b: int? = 4
c: int? = 4
d: int? = ø
print "${half(5.0) ?? 0.0} ${half(-1.0) ?? 9.5} ${paired(3)!.right} ${if paired(0) then "some" else "none"} ${b == c} ${b == d} ${d is ø}"')" "2.5 9.5 6 none yes no yes"
# an enum's first case is a value, never ø
check "a native optional holds an enum's first case" "$(native_ran present 'enum Color { Red, Green }
seen(c: Color?) := if c == ø then "none" else "some"
print "${seen(Color.Red)} ${seen(ø)}"')" "some none"
# a record taken after a text starts where C's struct would, its float read
check "a native record after a text reads its float" "$(native_ran aligned 'class Wide { x: float }
name = "hello"
w = Wide(2.5)
print "${name} ${w.x}"')" "hello 2.5"
# C calling back a wax function a natively built program hands it (lib/callbacks.wax c_callback, lib/native/callbacks.h)
check "a native program's C calls back a function value" "$(native_ran called_back 'use c
use callbacks
qsort(base: list<int32>, count: i64, size: i64, compare: handle): void from '"'"'c'"'"'
xs: list<int32> = [int32(3), int32(1), int32(4), int32(2)]
qsort(xs, 4, 4, c_callback((a, b) => int(field_i32(a, 0)) - int(field_i32(b, 0)), ["handle", "handle"]))
print "${xs#1} ${xs#2} ${xs#3} ${xs#4}"')" "1 2 3 4"
# a record handed to C as the struct of its fields, C's writes into them read back once the call returns
# (extensions/c/foreign.wax c_record_laid): mktime turns the 31st of February 2024 into the 2nd of March, day 61
check "a record crosses to C as its struct and comes back as C wrote it" "$(native_ran record_crossed 'class Tm { second: int32; minute: int32; hour: int32; day: int32; month: int32; year: int32; weekday: int32; yearday: int32; dst: int32; offset: int; zone: int }
mktime(t: Tm): i64 from '"'"'c'"'"'
t = Tm(int32(0), int32(0), int32(12), int32(31), int32(1), int32(124), int32(0), int32(0), int32(-1), 0, 0)
mktime(t)
print "${t.month} ${t.day} ${t.yearday}"')" "2 2 61"
# a class extending another, its instance passed where the class it extends is taken (wiki/class.md), run by the native wax
printf '%s\n' 'class Shape { x: int; twice() := x * 2 }' 'class Square extends Shape { side: int }' 'shape_x(s: Shape) := s.x' 'print shape_x(Square(3, 4)) + Square(3, 4).twice()' >"$stage/extends.wax"
check "wax runs a class extending another" "$(cd "$stage" && "$native_wax" extends.wax 2>&1)" "9"
# a C function from a library named by its path (card native-other-platforms), which the executable loads when the program calls it
printf '%s\n' 'long doubled(long x) { return 2 * x; }' >"$stage/doubled.c" && cc -shared -o "$stage/libdoubled.dylib" "$stage/doubled.c"
check "a native program calls C from a library named by its path" "$(native_ran doubled_by_path "doubled(x: i64): i64 from '$stage/libdoubled.dylib'
exit(doubled(21))" >/dev/null; echo $?)" "42"
# a library whose file name holds its version, as Linux names Python's: the newest is taken (lib/native/libraries.h)
mkdir -p "$stage/versions"
for version in 3.9 3.12; do
	printf '%s\n' "long minor_version(void) { return ${version#3.}; }" >"$stage/version.c" && cc -shared -o "$stage/versions/libwaxversioned$version.so.1.0" "$stage/version.c"
done
check "a native program calls C from the newest library that names its version" "$(LD_LIBRARY_PATH="$stage/versions" native_ran versioned "minor_version(): i64 from 'waxversioned'
exit(minor_version())" >/dev/null; echo $?)" "12"
# wax format keeps an else-if chain written over lines as it reads, and the formatted program runs (card format-else-if)
printf '%s\n' 'x = 2' 'if x == 1 { print 1 }' 'else if x == 2 { print 2 }' 'else { print 3 }' >"$stage/else_if.wax"
check "wax format keeps an else-if chain over lines" "$(format_read else_if.wax else_if_formatted.wax)
$(cd "$stage" && "$native_wax" else_if_formatted.wax 2>&1)" "x = 2
if x == 1 { print 1 }
else if x == 2 { print 2 }
else { print 3 }
2"
# wax format writes a function's result type after `as`, the canonical spelling; the colon is its alias (wiki/function.md)
printf '%s\n' 'f(x: int) as int := x + 1' 'g(x: int): int := x * 2' >"$stage/result_type.wax"
check "wax format writes a result type after as" "$(format_read result_type.wax result_type_formatted.wax)" "f(x: int) as int := x + 1
g(x: int) as int := x * 2"
# wax format keeps a range's atom unbracketed, `"abc"[1 .. 2]`, and the formatted program runs
printf '%s\n' 'print("abc"[1 .. 2])' >"$stage/range_index.wax"
check "wax format keeps an atom before .. unbracketed" "$(format_read range_index.wax range_index_formatted.wax; cd "$stage" && "$native_wax" range_index_formatted.wax 2>&1)" 'print("abc"[1 .. 2])
b'
# a program compiled by a compiler named by a path from the current folder runs from any folder: its library is named
# from the root (the user's rule 2026-11-26: a compiler's modules are found through its own folder)
printf '%s\n' 'print "relative"' >"$stage/relative.wax"
check "a program compiled by a compiler named by a relative path runs from any folder" "$(cd "$(dirname "$(dirname "$compiler")")" && "$native_wax" "$(basename "$(dirname "$compiler")")/$(basename "$compiler")" "$stage/relative.wax" "$stage/relative.wasm" && cd / && "$native_wax" "$stage/relative.wasm" 2>&1)" "relative"
# a class without fields shows as its constructor form; an enum beside a class builds too (wiki/class.md, wiki/enum.md)
check "a native program shows a class without fields" "$(native_ran flag 'class Flag {}
print Flag()')" "Flag{}"
check "a native program with an enum beside a class" "$(native_ran enum_beside 'enum Color { Red, Green }
class Wide { x: float }
print "${Color.Green} ${Wide(2.5).x}"')" "Green 2.5"
# an error in a used module names that module by its full path, as it names the program (core/errors.wax place_of)
mkdir -p "$stage/erring" && printf '%s\n' 'broken(): int := "ab"' >"$stage/erring/part.wax" && printf '%s\n' 'use "part.wax"' 'print broken()' >"$stage/erring/main.wax"
check "an error in a used module names its full path" "$("$native_wax" "$stage/erring/main.wax" 2>&1 | grep -c "^$stage/erring/part.wax line 1:")" "1"
# a used module kept shaped (extensions/shaped.wax) is taken only as its source, and that of what it uses, is now
mkdir -p "$stage/kept" && printf '%s\n' 'use "deep.wax"' 'middle(n: int) as int := deep(n) * 10' >"$stage/kept/middle.wax" && printf '%s\n' 'use "middle.wax"' 'print middle(1)' >"$stage/kept/main.wax"
kept_said() { printf 'deep(n: int) as int := n + %s\n' "$1" >"$stage/kept/deep.wax" && "$native_wax" "$stage/kept/main.wax" 2>&1; }
check "a changed module is read anew by the module and the program using it" "$(kept_said 1) $(kept_said 2) $(kept_said 1)" "20 30 20"
# a file a module includes is a source of it too, and stays refused as a module beside it (wiki/use.md)
printf '%s\n' 'include "part.wax"' 'whole(n: int) as int := part(n) * 10' >"$stage/kept/whole.wax" && printf '%s\n' 'use "whole.wax"' 'print whole(1)' >"$stage/kept/whole_main.wax" && printf '%s\n' 'use "whole.wax"' 'use "part.wax"' 'print part(1)' >"$stage/kept/part_main.wax"
whole_said() { printf 'part(n: int) as int := n + %s\n' "$1" >"$stage/kept/part.wax" && "$native_wax" "$stage/kept/whole_main.wax" 2>&1; }
check "a changed file is read anew by the module including it" "$(whole_said 1) $(whole_said 2) $(whole_said 1)" "20 30 20"
check "a file a kept module includes is refused as a module beside it" "$("$native_wax" "$stage/kept/part_main.wax" 2>&1 | grep -c 'part is included by whole and used as a module: keep one of the two')" "1"
# a kept module's operators and aliases reach the program using it, as when it is read
printf '%s\n' 'infix operator ⊞(a: int, b: int): int := a * 10 + b' 'total(n: int) as int := n + 1' 'alias sum_up => total' >"$stage/kept/signs.wax" && printf '%s\n' 'use "signs.wax"' 'print sum_up(4 ⊞ 2)' >"$stage/kept/signs_main.wax"
check "a module's operator and alias are known in the first run and the next" "$("$native_wax" "$stage/kept/signs_main.wax" 2>&1) $("$native_wax" "$stage/kept/signs_main.wax" 2>&1)" "43 43"
# and so do those of a file it includes, itself or through another
printf '%s\n' 'include "signs.wax"' >"$stage/kept/inner.wax" && printf '%s\n' 'include "inner.wax"' >"$stage/kept/holder.wax" && printf '%s\n' 'use "holder.wax"' 'print sum_up(4 ⊞ 2)' >"$stage/kept/holder_main.wax"
check "an operator and an alias of a file a module includes are known in the first run and the next" "$("$native_wax" "$stage/kept/holder_main.wax" 2>&1) $("$native_wax" "$stage/kept/holder_main.wax" 2>&1)" "43 43"
# runs at the same moment each get a temporary file of their own, never another's (lib/file.wax temp_file)
TEMP_RUNS=48
# (compiled once: each run then only runs the module, so they start together and stay light)
printf '%s\n' 'use file' 'print temp_file()' >"$stage/temp_name.wax" && $wax "$compiler" "$stage/temp_name.wax" "$stage/temp_name.wasm" >/dev/null 2>&1 && mkdir -p "$stage/temp_names"
for run in $(seq $TEMP_RUNS); do "$native_wax" "$stage/temp_name.wasm" >"$stage/temp_names/$run.txt" 2>&1 & done; wait
check "runs at the same moment get $TEMP_RUNS temporary files of their own" "$(cat "$stage/temp_names"/*.txt | grep '^/' | sort -u | wc -l | tr -d ' ')" "$TEMP_RUNS"
# `wax format check <file>` lists what the format would change, `file:line: layout: …`, and exits 1 if anything would
# (wiki/cli.md "Other programs")
printf '%s\n' 'x = 1' >"$stage/formatted.wax"
check "wax format check exits 0 when nothing would change" "$(cd "$stage" && "$native_wax" format check formatted.wax 2>&1; echo $?)" "0"
check "wax format check lists each line that would change and exits 1" "$(cd "$stage" && "$native_wax" format check unformatted.wax 2>&1; echo $?)" "unformatted.wax:1: layout: x = 1 + 2
unformatted.wax:2: layout: f(a) = a * 2
1"
# a word before the program picks the build mode (wiki/cli.md "Build modes")
check "wax release runs the program" "$(cd "$stage" && "$native_wax" release hello.wax 2>&1)" "Hello"
check "a run's options stand before a build mode's word and after it" "$(cd "$stage" && "$native_wax" --heap-mb 2048 release --seconds 1 --no-gc spinning.wax 2>&1 | grep -o 'wax: spinning.wax ran past the time cap of 1 s')" "wax: spinning.wax ran past the time cap of 1 s"
# wax format reads a program in its own grammar, the operators of the modules it uses known (wiki/operator.md), and a
# used module's refusal leaves it reading the same (card refusal-partway)
for refused in no yes; do
	mkdir -p "$stage/format_$refused" && printf '%s\n' 'infix operator ⊕ := left + right' "$([ $refused = yes ] && echo 'to move piece from a to b := piece + a - b')" >"$stage/format_$refused/m.wax" && printf '%s\n' 'use "m.wax"' 'x = 1⊕2' >"$stage/format_$refused/p.wax"
	check "wax format spaces an operator of a used module$([ $refused = yes ] && echo ' that refuses a form')" "$(format_read "format_$refused/p.wax" "format_$refused/q.wax")" 'use "m.wax"
x = 1 ⊕ 2'
done
# a file is one definition: one both included and used is refused, naming both (wiki/use.md)
mkdir -p "$stage/included_used" && printf '%s\n' 'twice(x: int) as int := x * 2' >"$stage/included_used/b.wax" && printf '%s\n' 'include "b.wax"' 'use "b.wax"' 'print twice(3)' >"$stage/included_used/p.wax"
check "a file both included and used is refused, naming both" "$(cd "$stage/included_used" && "$native_wax" run p.wax 2>&1 | grep -o 'b is included by p and used as a module: keep one of the two')" "b is included by p and used as a module: keep one of the two"
# `wax build --wasm app.wax` links the program and the modules it uses, its own compiled ones too, into one module that
# plain wasmtime runs without wax's loader: app.full.wasm as linked, app.wasm trimmed (wiki/cli.md)
WASMTIME_RUN="wasmtime -W gc,exceptions,function-references --invoke main"
mkdir -p "$stage/linked" && printf '%s\n' 'add(a: int, b: int) as int := a + b' >"$stage/linked/adding.wax" && $wax "$compiler" "$stage/linked/adding.wax" "$stage/linked/adding.wasm" >/dev/null 2>&1
printf '%s\n' 'use "adding.wasm"' 'print "Hello ${add(1, 2)}"' >"$stage/linked/app.wax" && (cd "$stage/linked" && "$native_wax" build --wasm app.wax >/dev/null 2>&1)
for linked in app.full.wasm app.wasm; do
	check "wax build --wasm links a program and its modules into $linked, which runs alone" "$(cd "$stage" && $WASMTIME_RUN "linked/$linked" 2>&1)" "Hello 3"
done
# a linked module starts before the program using it, so its values are made, and `try` catches what it raises
printf '%s\n' 'use code' 'print parse("1 + 2")' 'print try { parse("f(a, a") } else "does not parse"' >"$stage/linked/parsing.wax" && (cd "$stage/linked" && "$native_wax" build --wasm parsing.wax >/dev/null 2>&1)
check "a module linked by wax build --wasm is started, its raise caught by the program" "$($WASMTIME_RUN "$stage/linked/parsing.wasm" 2>&1)" $'1 + 2\ndoes not parse'
# a module of the program's own, its top-level values made from those of a module it uses
printf '%s\n' 'names = ["Ann", "Bo"]' 'name_at(i: int) as text := names#i' >"$stage/linked/names.wax"
printf '%s\n' 'use "names.wasm"' 'first = name_at(1)' 'greeting() as text := "Hello ${first}"' >"$stage/linked/greetings.wax"
printf '%s\n' 'use "greetings.wasm"' 'print greeting()' >"$stage/linked/greeted.wax"
(cd "$stage/linked" && for module in names greetings; do $wax "$compiler" "$module.wax" "$module.wasm"; done && "$native_wax" build --wasm greeted.wax) >/dev/null 2>&1
check "a linked module starts after the one it uses, its top-level values made" "$($WASMTIME_RUN "$stage/linked/greeted.wasm" 2>&1)" "Hello Ann"
# --trim=none keeps app.wasm as linked, as big as app.full.wasm, where the default trim drops what nothing reaches
module_bytes() { wc -c <"$stage/linked/$1" | tr -d ' '; }
trimmed=$(module_bytes app.wasm)
(cd "$stage/linked" && "$native_wax" build --wasm --trim=none app.wax >/dev/null 2>&1)
check "wax build --wasm --trim=none keeps the linked module whole, the default trims it" "$([ "$(module_bytes app.wasm)" -ge "$(module_bytes app.full.wasm)" ] && [ "$trimmed" -lt "$(module_bytes app.full.wasm)" ] && $WASMTIME_RUN "$stage/linked/app.wasm" 2>&1)" "Hello 3"
printf '%s\n' 'twice(n: int) as int := n * 2' 'law even: twice(2) == 4' 'print twice(21)' >"$stage/linked/debugged.wax" && (cd "$stage/linked" && "$native_wax" build --wasm -g debugged.wax >/dev/null 2>&1)
check "wax build --wasm -g builds a program of laws" "$($WASMTIME_RUN "$stage/linked/debugged.wasm" 2>&1)" "42"
# its laws tried in a sandbox, the compile after them reads files outside the current folder again
mkdir -p "$stage/linked/below" && printf '%s\n' 'twice(n: int) as int := n * 2' >"$stage/linked/doubling.wax" && printf '%s\n' 'use "../doubling.wax"' 'law even: twice(2) == 4' 'print twice(21)' >"$stage/linked/below/climbing.wax"
check "wax build --wasm -g reads a file above the current folder" "$(cd "$stage/linked/below" && "$native_wax" build --wasm -g climbing.wax >/dev/null 2>&1; $WASMTIME_RUN climbing.wasm 2>&1)" "42"
# the same program is the same module wherever it and the compiler stand
same='xs: list<any> = [1, "a"]
f(x: any) as int := x as int
print f(xs[0])
print xs.map(x => "${x}")'
for folder in here there/deeper; do mkdir -p "$stage/$folder" && printf '%s\n' "$same" >"$stage/$folder/same.wax" && $wax "$compiler" "$stage/$folder/same.wax" "$stage/$folder/same.wasm" >/dev/null 2>&1; done
check "a program compiles to the same bytes in any folder" "$(cmp "$stage/here/same.wasm" "$stage/there/deeper/same.wasm" && grep -c "$stage\|$(dirname "$compiler")" "$stage/here/same.wasm")" "0"
# app.wasm exports the program's own functions, none of the modules it uses, and holds only what they reach: a hello
# is under 30 KB
printf '%s\n' 'print "hello"' >"$stage/linked/small.wax" && (cd "$stage/linked" && "$native_wax" build --wasm small.wax >/dev/null 2>&1)
check "wax build --wasm drops what a program never reaches" "$([ "$(module_bytes small.wasm)" -lt 30000 ] && $WASMTIME_RUN "$stage/linked/small.wasm" 2>&1)" "hello"
printf '%s\n' 'shout(t: text) as text := t.upper() + "!"' 'print shout("hi")' >"$stage/linked/shouting.wax" && (cd "$stage/linked" && "$native_wax" build --wasm shouting.wax >/dev/null 2>&1)
printf '%s\n' 'use "shouting.wasm"' 'print shout("over there")' >"$stage/linked/calling.wax"
check "a trimmed module keeps the functions it exports, which another program calls" "$(cd "$stage/linked" && "$native_wax" calling.wax 2>&1 | tail -1)" "OVER THERE!"
check "a linked module names no folder to find modules in" "$(grep -c wax.library "$stage/linked/app.full.wasm")" "0"
# a program that states no law is built without the check of its laws, which a wax without its verify tool shows; a law
# in a file it uses counts
cp -R "$native_folder" "$stage/unchecking" && rm -f "$stage/unchecking/wax-seed/verify.wasm"
printf '%s\n' 'helped(n: int) as int := n + 1' 'law wrong: helped(1) == 3' >"$stage/linked/helping.wax"
printf '%s\n' 'use helping' 'print helped(1)' >"$stage/linked/helped.wax"
check "wax build --wasm starts no check for a program without laws" "$(cd "$stage/linked" && "$stage/unchecking/wax" build --wasm small.wax 2>&1; $WASMTIME_RUN small.wasm 2>&1)" "hello"
check "wax build --wasm checks a program where a file it uses states a law" "$(cd "$stage/linked" && "$stage/unchecking/wax" build --wasm helped.wax 2>&1 | grep -c 'not built by the check of its laws')" "1"
# a program the check refuses, a function of a float where one giving nothing is asked, is compiled as a run compiles it
unnamed_work='use fast
best(name: text, work: () -> ø) := { work(); print name }
twice(x: float) as float := x * 2
best("a", () => { twice(1.5) })'
check "wax build builds a program the check of laws refuses" "$(built_ran unnamed_work "$unnamed_work")" "a"
printf '%s\n' "$unnamed_work" 'law four: 2 + 2 == 4' >"$stage/linked/refused.wax"
check "wax build --wasm compiles a program of laws the check refuses" "$(cd "$stage/linked" && "$native_wax" build --wasm refused.wax >/dev/null 2>&1; "$native_wax" refused.wasm 2>&1)" "a"
# `wax verify file.wax out.wasm` also compiles the program to out.wasm, which runs as a compile's module does (wiki/cli.md)
(cd "$stage/linked" && "$native_wax" verify app.wax verified.wasm >/dev/null 2>&1)
check "wax verify file.wax out.wasm compiles the program, its prints too" "$(cd "$stage/linked" && "$native_wax" verified.wasm 2>&1)" "Hello 3"
# a seed folder holding no wax source (notes/coc-plan.md "Modules without source"): the compiler reads none, its warm
# state holds what it reads, and a library module compiled once is used by its name
check "a seed folder holding no wax source compiles hello and a program using a library module" "$(rm -rf "$stage/sourceless" && cp -R "$native_folder" "$stage/sourceless" && (cd "$stage/sourceless/wax-seed/lib" && "$native_wax" ../wax.wasm math.wax math.wasm >/dev/null 2>&1) && find "$stage/sourceless/wax-seed" -name '*.wax' -delete && cd "$stage" && printf '%s\n' 'print "Hello"' >sourceless_hello.wax && printf '%s\n' 'use math' 'print(gcd(12, 18))' >sourceless_math.wax && "$stage/sourceless/wax" sourceless_hello.wax 2>&1 && "$stage/sourceless/wax" sourceless_math.wax 2>&1)" "Hello
6"
# and builds a native executable: the types module's files as a native build reads them come from its warm state too
check "a seed folder holding no wax source builds a native executable" "$(cd "$tree" && "$stage/sourceless/wax" build "$stage/sourceless_hello.wax" >/dev/null 2>&1 && "$stage/sourceless_hello" 2>&1)" "Hello"
# from any folder, a relative program too: wax's own build script is the seed folder's, the tree is no part of it
check "wax build works from a folder outside the tree" "$(rm -f "$stage/sourceless_hello" && cd "$stage" && "$stage/sourceless/wax" build sourceless_hello.wax >/dev/null 2>&1 && "$stage/sourceless_hello" 2>&1)" "Hello"
# a native build keeps its values in the memory, where no any is: it raises texts only (wiki/Error.md)
check "a native build refuses raising a number, naming the fix" "$(native_ran raised_number 'raise 42' | grep -c 'raise(text(x))')" "1"
# a console line setting an earlier line's value sets that one value, every later line reading the new one
check "the console sets a value an earlier line gave" "$(printf '%s\n' 's = 1' 's = 2' 's' | "$native_wax" 2>&1)" "1
2
2"
# a console line defining a word again replaces the earlier line's: the lines after it call the new one
check "the console replaces a function a later line defines again" "$(printf '%s\n' 'f(x: int) as int := x * 2' 'f(21)' 'f(x: int) as int := x * 3' 'f(14)' | "$native_wax" 2>&1)" "42
42"
# a console line defining a word for other parameter types keeps the earlier one: both overloads answer
check "the console keeps an overload of other parameter types" "$(printf '%s\n' 'f(x: int) as int := x * 2' 'f(x: text) as text := x + x' 'f(21)' 'f("a")' | "$native_wax" 2>&1)" '42
"aa"'
# a console line keeps whatever it declares for the lines after it: a class, a function of untyped parameters, an enum
check "the console keeps a class" "$(printf '%s\n' 'class P { x: int, y: int }' 'p = P(3, 4)' 'p.x + p.y' | "$native_wax" 2>&1)" "P{x: 3, y: 4}
7"
check "the console keeps a function without parameter types, and its replacement" "$(printf '%s\n' 'f(x) := x * 2' 'f(3)' 'f(x) := x * 3' 'f(3)' | "$native_wax" 2>&1)" "6
9"
check "the console keeps an enum" "$(printf '%s\n' 'enum Color { red, green }' 'c = Color.green' 'c == Color.green' | "$native_wax" 2>&1)" "green
yes"
check "the console keeps a library a line uses" "$(printf '%s\n' 'use units' 'a = 5' '3km + 200m' | "$native_wax" 2>&1)" "5
3200m"
check "the console takes a use after a value, and keeps both" "$(printf '%s\n' 'a = 5' 'use units' '3km + 200m' 'a + 1' | "$native_wax" 2>&1)" "5
3200m
6"
# an entry goes on while a bracket is open
check "the console reads a class of several lines" "$(printf '%s\n' 'class P {' 'x: int' 'y: int' '}' 'P(3, 4).y' | "$native_wax" 2>&1)" "4"
check "the console reads an entry of several lines" "$(printf '%s\n' 'f(x: int) := {' 'x * 2' '}' 'xs = [f(1),' 'f(2)]' '#xs' | "$native_wax" 2>&1)" "[2, 4]
2"
# `wax format check --since <ref> <file>` lists only the lines git diff shows changed since the ref (wiki/cli.md
# "Formatting"): a branch's check carries no old lines
mkdir -p "$stage/since" && printf '%s\n' 'x=1+2' >"$stage/since/old.wax" && (cd "$stage/since" && git init -q && git add old.wax && git -c user.name=t -c user.email=t@t commit -qm old) && printf '%s\n' 'y=3+4' >>"$stage/since/old.wax"
check "wax format check --since lists only the lines changed since the ref" "$(cd "$stage/since" && "$native_wax" format check --since HEAD old.wax 2>&1; echo $?)" "old.wax:2: layout: y = 3 + 4
1"
# a module used by its name, `use named_word`, is hashed as a quoted path is: its edit compiles the program anew
check "a program is compiled anew when a module it uses by name changes" "$(cd "$stage" && printf '%s\n' 'named_word() as text := "hi"' >named_word.wax && printf '%s\n' 'use named_word' 'print named_word()' >naming.wax && "$native_wax" naming.wax && printf '%s\n' 'named_word() as text := "ho"' >named_word.wax && "$native_wax" naming.wax 2>&1)" "hi
ho"
# wax format writes an escape and a nul of a text as \e and \0, never the raw bytes
printf '%s\n' 'x = "a\eb\0c"' >"$stage/escapes.wax"
check "wax format keeps \e and \0 written as escapes" "$(format_read escapes.wax escapes_formatted.wax | head -1)" 'x = "a\eb\0c"'
# wax format check names each line format rewrites, the lines after one it drops or joins not shifted with it
printf 'x = 1\n\n\n\ny = 2\nz=3+4\nw = 5\n' >"$stage/dropped.wax"
check "wax format check lists the lines format drops and rewrites, not the unchanged ones after them" "$(cd "$stage" && "$native_wax" format check dropped.wax 2>&1; echo $?)" "dropped.wax:3: layout: 
dropped.wax:4: layout: 
dropped.wax:6: layout: z = 3 + 4
1"
# the GC heap, one size that never grows (`--heap-mb`, 2048 by default), and its collector (`--no-gc`, lib/collector.wax):
# what a run says of it, done or why it stopped
heap_heard() { (cd "$stage" && "$native_wax" "$@" 2>&1) | grep -o -m1 'done\|GC heap out of memory\|GC paused and heap full'; }
CHURNING='for round in 1 upto 40 { xs = (1 upto 500000).map(i => i) }'
printf '%s\n' 'xs = (1 upto 8000000).map(i => i)' 'print "done"' >"$stage/holding.wax"
printf '%s\n' "$CHURNING" 'print "done"' >"$stage/churning.wax"
printf '%s\n' 'use collector' 'collecting(no)' "$CHURNING" 'print "done"' >"$stage/paused.wax"
printf '%s\n' 'use collector' 'collecting(no)' 'collecting(yes)' "$CHURNING" 'print "done"' >"$stage/resumed.wax"
printf '%s\n' 'use collector' 'collecting(no)' 'for round in 1 upto 40 { xs = (1 upto 500000).map(i => i); collect() }' 'print "done"' >"$stage/collected.wax"
check "a run holds 64 MB in the default heap" "$(heap_heard holding.wax)" "done"
check "a run whose live data outgrows half its heap stops" "$(heap_heard --heap-mb 64 holding.wax)" "GC heap out of memory"
check "a run makes many times its heap of garbage, collected" "$(heap_heard --heap-mb 64 churning.wax)" "done"
check "a run without a collector stops once it has allocated its heap" "$(heap_heard --no-gc --heap-mb 64 churning.wax)" "GC heap out of memory"
check "a program that paused collecting stops when its heap is full" "$(heap_heard --heap-mb 64 paused.wax)" "GC paused and heap full"
check "a program that resumed collecting runs on" "$(heap_heard --heap-mb 64 resumed.wax)" "done"
check "a program collecting itself while paused runs on" "$(heap_heard --heap-mb 64 collected.wax)" "done"
# the heap follows what a run keeps: one that fills its 4 GB with garbage and keeps little takes far less
MOST_OF_GARBAGE_MB=1500
printf '%s\n' 'for round in 1 upto 400 { xs = (1 upto 500000).map(i => i) }' 'print "done"' >"$stage/littering.wax"
peak_heard() { (cd "$stage" && python3 -c 'import resource, subprocess, sys
done = subprocess.run(sys.argv[2:], capture_output=True, text=True).stdout.strip()
unit = 1 << 20 if sys.platform == "darwin" else 1 << 10
peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // unit
print(done, "within" if peak < int(sys.argv[1]) else f"{peak} MB")' "$MOST_OF_GARBAGE_MB" "$native_wax" "$@" 2>&1); }
check "a run that keeps little takes little memory, however much garbage it makes" "$(peak_heard littering.wax)" "done within"
# wax format keeps a postfix operator's operand unbracketed before a dot, `#ys!.last` counts ys!.last, and the formatted program runs
printf '%s\n' 'ys: list<text>? = ["ab", "cde"]' 'print(#ys!.last)' >"$stage/postfix_dot.wax"
check "wax format keeps #ys!.last as it reads" "$(format_read postfix_dot.wax postfix_dot_formatted.wax | tail -1; cd "$stage" && "$native_wax" postfix_dot_formatted.wax 2>&1)" "print(#ys!.last)
3"
# a script a test run starts finds the tree's wax of the compiler under test leading PATH, and tests that compiler,
# never building one from it
check "a script a test run starts tests the run's compiler" "$(bash -c 'source "$0/test/wax/compile.sh" && echo "$compiler"' "$tree" 2>&1)" "$compiler"
# a run whose live data outgrows half its GC heap is told the heap's size and the option that changes it, not the memory cap
check "a run past its GC heap names the heap and its option" "$( (cd "$stage" && "$native_wax" --heap-mb 64 holding.wax 2>&1) | grep -o -m1 'GC heap of 64 MB (--heap-mb')" "GC heap of 64 MB (--heap-mb"
# wax --stage-costs compiles the program anew, its machine code kept from an earlier run or not, and says what each
# stage of that compile cost, or that the host has no instructions clock to count them
check "wax --stage-costs says what each stage of the program's compile cost" "$(cd "$stage" && "$native_wax" hello.wax >/dev/null 2>&1; "$native_wax" --stage-costs hello.wax 2>&1 | grep -cE '^type and typed rules: [0-9]|^stage costs: unavailable|^Hello$')" "2"
# a plain wasm module, compiled by no wax (here written byte by byte: square(x: i32) → i32), is used by its exports' types
printf '\x00asm\x01\x00\x00\x00\x01\x06\x01\x60\x01\x7f\x01\x7f\x03\x02\x01\x00\x07\x0a\x01\x06square\x00\x00\x0a\x09\x01\x07\x00\x20\x00\x20\x00\x6c\x0b' >"$stage/plain.wasm"
check "a program uses a plain wasm module's exported function" "$("$native_wax" "use \"$stage/plain.wasm\"
print square(7)" 2>&1)" "49"
check "a wasm module is used by its file's name, and takes a program's ints" "$(cd "$stage" && "$native_wax" 'use plain.wasm
n = 7
print square(n)' 2>&1)" "49"
# a program is named as its author likes, the types module's own path included
mkdir -p "$stage/named/types" && echo 'print "mine: ${1 + 2}"' >"$stage/named/types/types.wax"
check "a program may be named types/types.wax" "$("$native_wax" "$stage/named/types/types.wax" 2>&1)" "mine: 3"
# parse reads a text by wax's own reader, parse.wasm beside the compiler (lib/code.wax); a text it cannot read raises
check "parse reads a text as code, and raises where it cannot" "$(cd "$stage" && "$native_wax" 'use code
print parse("1 + 2 * x")
print try parse("(1 2") else "bad"' 2>&1)" "1 + 2 * x
bad"
# parsed code prints as the code it stands for, brackets only where precedence needs them, however it is printed
# (wiki/node.md); each a run of `n = parse("(1 + 2) * x")` and the line
code_printed() { (cd "$stage" && "$native_wax" "use code
n = parse(\"(1 + 2) * x\")
$1" 2>&1); }
check "print shows parsed code as code" "$(code_printed 'print n')" "(1 + 2) * x"
check "a list shows the code it holds as code" "$(code_printed 'print [n]')" "[(1 + 2) * x]"
check "a text shows the code in its hole as code" "$(code_printed 'print "${n}"')" "(1 + 2) * x"
check "a program's last line shows its code as code" "$(code_printed 'n')" "(1 + 2) * x"
check "parsed code is the same code however it is spaced" "$(code_printed 'print parse("n * 1") == parse("n*1")')" "yes"
# data quotes code, prints as it, and takes it apart in a match (wiki/data.md "data inside a program", wiki/node.md,
# wiki/pattern-matching.md "Code"): a hole takes or gives code, a rest hole a call's other arguments, a hole named twice
# equal code only, and a variable's name in quoted code stays a symbol
cat >"$stage/quoted.wax" <<'WAX'
use code
print [data(n * 1) == data(n*1), data(n + 1) == data(n - 1), parse("n * 1") == data(n * 1)]
k = 5
print data(k + 1)
call = data f(1, "a")
print call
print(data [a, b])
print(data ((1 + 2) * x))
doubled(a) := data($a * 2)
print doubled(data(k + 1))
simpler(c: Node): Node := match c { data($a + 0) => a; data($a * 1) => a; _ => c }
print [simpler(data(k * 1)), simpler(data(k * 2))]
rest_called(c: Node): Node := match c { data($f($first, $rest...)) => data($f($rest...)); _ => c }
print rest_called(data(g(1, 2, 3)))
agreeing(c: Node): text := match c { data($f($x, $x)) => "twice"; _ => "no" }
print [agreeing(data(g(4, 4))), agreeing(data(g(4, 5)))]
pattern Tripled = triple($a, 3)
third(c: Node): Node := match c { Tripled(a) => a; _ => c }
print [third(data(triple(k, 3))), third(data(triple(k, 2)))]
data = [1, 2]
for x in data { print x }
WAX
check "data quotes code and takes it apart" "$(cd "$stage" && "$native_wax" quoted.wax 2>&1)" '[yes, no, yes]
k + 1
f(1, "a")
[a, b]
(1 + 2) * x
(k + 1) * 2
[k, k * 2]
g(2, 3)
["twice", "no"]
[k, triple(k, 2)]
1
2'
# a node read by its parts' names (wiki/node.md "Nodes from wax code"), a node without them raising
cat >"$stage/parted.wax" <<'WAX'
use code
pair = data (x: 3)
print [pair.key, pair.value, pair.op, pair.name]
area = parse("area(r) := 3 * r * r")
print area.key
print area.op
print area.value
call = data f(1, 2)
print call.bracket
commas = data [a, b]
print commas.separator
print [data(x).bracket == ø, data(x).separator == ø]
print try "${data(x).value}" catch e { "no value" }
WAX
check "a node's parts are read by their names" "$(cd "$stage" && "$native_wax" parted.wax 2>&1)" '[x, 3, ":", "x"]
area(r)
:=
3 * r * r
(
,
[yes, yes]
no value'
check "a program that is a function takes the result piped into it" "$("$native_wax" "2+2" | "$native_wax" "square" 2>/dev/null)" "16"
check "a function of a text takes the piped text as it is" "$(printf 'hello\n' | "$native_wax" "upper" 2>/dev/null)" '"HELLO"'
check "a word of several types given piped text answers nothing and shows how to read it" "$(printf '[1, 2, 3]\n' | "$native_wax" "sum" 2>"$stage/piped.txt"; echo $?; grep -c 'parse_json(stdin())' "$stage/piped.txt")" $'1\n1'
check "the way it shows gives the answer" "$(printf '[1, 2, 3]\n' | "$native_wax" "use os; use json; sum(parse_json(stdin()) as list<int>)" 2>"$stage/summed.txt" || { echo "exit $?:"; cat "$stage/summed.txt"; })" "6"
check "a word of several types says its name at once on a terminal" "$(said_untyped "$native_wax" sum)" "sum"
check "a function named in the console is shown as its type, the lines after it left alone" "$(printf '%s\n' 'x = 3' 'upper' 'x + 1' 'x + 2' | "$native_wax" 2>/dev/null)" "3
(text) -> text
4
5"
# another user of the folder reads the machine code kept there, and one who cannot is told so
check "every user reads the machine code kept" "$(find "$stage/kept/wax-seed" -maxdepth 1 -name 'wax-*.cwasm' ! -perm -044 | wc -l | tr -d ' ')" "0"
unreadable_said() { chmod 000 "$stage"/kept/wax-seed/wax-*.cwasm && (cd "$stage" && printf '%s\n' 'print "Hello again"' >unread.wax && "$stage/kept/wax" unread.wax 2>&1 | sed 's/, so it is compiled again: .*//'); }
if [ "$(id -u)" = 0 ]; then skipped "machine code that cannot be read is said to be so" "root reads every file"
else check "machine code that cannot be read is said to be so" "$(unreadable_said)" "wax: this machine code cannot be read
Hello again"; fi
# a sound that is the program's last act is heard out before the run ends, here on SDL's silent device; the first run compiles it
if [ "$(uname -s)" = Darwin ]; then
	printf '%s\n' 'use sound' 'loudness = 0.0' 'play(A4, 3s)' >"$stage/last_sound.wax"
	last_sound_played() { (cd "$stage" && SDL_AUDIO_DRIVER=dummy "$native_wax" last_sound.wax >/dev/null 2>&1); }
	last_sound_played
	started=$SECONDS
	last_sound_played
	check "a program ending in a sound of 3 s runs until it is heard" "$((SECONDS - started >= 3))" "1"
else skipped "a program ending in a sound of 3 s runs until it is heard" "SDL3 is not part of this system's setup"; fi
# machine code any processor of the system reads, which a release carries (packaging/release.sh)
check "wax --portable runs a program" "$(cd "$stage" && "$native_wax" --portable hello.wax 2>&1)" "Hello"
# the words wiki/cli.md names, and a command given what it does not take
words="$stage/cli_words" && mkdir -p "$words" && printf '%s\n' 'x=1+2' 'print x' >"$words/spaced.wax"
check "wax debug runs a program" "$(cd "$words" && "$native_wax" debug spaced.wax 2>&1)" "3"
check "wax lint is wax format, with a note" "$(cd "$words" && "$native_wax" lint check spaced.wax 2>&1)" "got it: wax lint is wax format
spaced.wax:1: layout: x = 1 + 2"
check "wax format help shows its usage" "$(cd "$words" && "$native_wax" format help 2>&1 | grep -c '^  wax format ')" "3"
check "wax format and wax optimize without a file say how they are used" "$(cd "$words" && for word in format optimize; do "$native_wax" $word 2>&1; echo "exit $?"; done)" "wax: it is wax format <file.wax|folder>…
exit 2
wax: it is wax optimize <file.wax>
exit 2"
check "an option wax build does not have is refused, and nothing is built" "$(cd "$words" && "$native_wax" build --wsam spaced.wax 2>&1; echo "exit $?"; ls)" "wax: --wsam is no option of this command; it is wax build <file.wax>
exit 2
spaced.wax"
check "wax build --help shows each form of it" "$("$native_wax" build --help | grep -c '^  wax build ')" "3"
# a program that starts wax starts the one that runs it, not another on the PATH
mkdir -p "$words/another" && printf '%s\n' '#!/bin/sh' 'echo "another wax"' >"$words/another/wax" && chmod +x "$words/another/wax"
printf '%s\n' 'use os' 'print command(wax_command("spaced.wax")).trim()' >"$words/starting.wax"
check "a program's wax command is the wax that runs it" "$(cd "$words" && PATH="$words/another:$PATH" "$native_wax" starting.wax 2>&1)" "3"
# lib/file.wax append_file adds at the file's end, so programs adding to one file at once keep every line
printf '%s\n' 'use file' 'for i in 1 to 1000 { append_file("both.txt", "${args#1} ${i}\n") }' >"$words/adding.wax"
check "two programs adding 1000 lines each to one file at once leave 2000" "$(cd "$words" && { "$native_wax" adding.wax a & "$native_wax" adding.wax b & wait; } 2>&1; grep -cE '^[ab] [0-9]+$' both.txt)" "2000"
printf '%s\n' 'use file' 'append_file("fresh.txt", "one\n")' 'append_file("fresh.txt", "two\n")' 'print file_lines("fresh.txt")' >"$words/adding_twice.wax"
check "append_file makes a missing file and adds to it, under --sandbox too" "$(cd "$words" && "$native_wax" --sandbox adding_twice.wax 2>&1)" '["one", "two"]'
# a built program's task that waits for its turn is named where it is written, with the reason; one that overlaps is not
check "wax build says which change a task loses" "$(built_ran tasks_in_turn 'use tasks
count = 0
bump(n: int) as int := { global count = count + n; count }
a = go bump(3)
b = go { 1 + 1 }
print await_all([a, b])') $(sed "s,$stage/built here/,,g" "$stage/tasks_in_turn.log")" "[3, 2] warning: tasks_in_turn.wax line 3:26: the task changes its own copy of count, and the program's count stays as it is. To have the change, give the value back and add it up after await, which runs at once with the rest, or write \`shared count = …\`, whose tasks run one after the other: bump(n: int) as int := { global count = count + n; count }"
check "a run of it says so too" "$("$native_wax" --no-window "$stage/built here/tasks_in_turn.wax" 2>&1 | sed "s,$stage/built here/,,g")" "warning: tasks_in_turn.wax line 3:26: the task changes its own copy of count, and the program's count stays as it is. To have the change, give the value back and add it up after await, which runs at once with the rest, or write \`shared count = …\`, whose tasks run one after the other: bump(n: int) as int := { global count = count + n; count }
[3, 2]"
# a built program's heap is collected, paused and limited as its interpreted run's: the programs and words of heap_heard
built_heard() {
	(cd "$stage" && "$native_wax" --heap-mb 64 build "$1.wax" >"$1.log" 2>&1) || { tail -3 "$stage/$1.log"; return; }
	"$stage/$1" 2>&1 | grep -m1 -o 'done\|GC heap out of memory\|GC paused and heap full\|no C function.*'
}
check "wax --heap-mb build gives the built program its heap: live data past it stops the run" "$(built_heard holding)" "GC heap out of memory"
check "a built program makes many times its heap of garbage, collected" "$(built_heard churning)" "done"
check "a built program that paused collecting stops when its heap is full" "$(built_heard paused)" "GC paused and heap full"
check "a built program that resumed collecting runs on" "$(built_heard resumed)" "done"
check "a built program collecting itself while paused runs on" "$(built_heard collected)" "done"
# small values that stay among many that go leave room in pieces, which a full heap puts together for a large list
printf '%s\n' 'class Found { name: text; at: float }' 'kept: list<Found> = []' 'rows: list<list<float>> = []' 'for round in 1 to 20 {' \
	'	passing: list<Found> = []' '	for i in 1 to 200000 { found = Found("found ${i}", float(i)); passing.add(found); if i % 40 == 0 { kept.add(found) } }' \
	'	if round % 2 == 0 { rows.add((1 to 200000).map(i => float(i))) }' '}' 'print "done"' >"$stage/scattered.wax"
check "a built program whose free heap is in pieces runs on" "$(built_heard scattered)" "done"
# the heap is the whole program's, all its tasks' threads together: what fits it without threads fits it with them
printf '%s\n' 'use tasks' 'held(n: int) as int := { xs = (1 upto 2000000).map(i => i + n); #xs }' \
	'print await_all((1 to 8).map(n => go held(n)))' 'print "done"' >"$stage/held_by_tasks.wax"
printf '%s\n' 'use tasks' 'churned(n: int) as int := { xs = (1 upto 1000000).map(i => i + n); #xs }' \
	'print await_all((1 to 8).map(n => go churned(n)))' 'xs = (1 upto 2000000).map(i => i)' 'print #xs' 'print "done"' >"$stage/held_after_tasks.wax"
printf '%s\n' 'use tasks' 'held(n: int) as int := { xs = (1 upto 8000000).map(i => i + n); #xs }' \
	'print await_all((1 to 2).map(n => go held(n)))' 'print "done"' >"$stage/too_large_task.wax"
check "a built program's tasks that fit its heap one by one all end" "$(built_heard held_by_tasks)" "done"
check "a built program has the whole heap once its tasks are done" "$(built_heard held_after_tasks)" "done"
check "a built program's task too large for its heap stops it as a run's" "$(built_heard too_large_task)" "GC heap out of memory"
exit $((failures > 0))
