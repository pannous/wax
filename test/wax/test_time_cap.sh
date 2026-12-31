#!/usr/bin/env bash
# the time cap of the native wax, --seconds <n> (wiki/cli.md): a program past it ends with status 1, what it printed out;
# a law past it is Untested and wax verify goes on. Run it with bash test/wax/test_time_cap.sh
source "$(dirname "$0")/compile.sh"
native_wax=$(tools_built) || exit 1
cd "$stage" || exit 1
printf '%s\n' 'print("before")' 'n = 0' 'while yes { n = n + 1 }' >looping.wax
ended=$("$native_wax" --seconds 1 looping.wax 2>&1; echo "status $?")
check "an endless loop ends at the cap, what it printed out" "$(echo "$ended" | grep -E '^(before|status|wax: )')" "before
wax: looping.wax ran past the time cap of 1 s (--seconds <n> before the program changes it, --backtrace shows where it was)
status 1"
printf '%s\n' 'spinning(n: int) as int := { m = n' 'while yes { m = m + 1 }' 'm }' 'print(spinning(1))' >lost.wax
check "--backtrace shows the function the cap ended" "$("$native_wax" --backtrace --seconds 1 lost.wax 2>&1 | grep -oE 'spinning|ran past the time cap' | sort -u)" "ran past the time cap
spinning"
printf '%s\n' 'spin(n: int) as int := { m = n' 'while yes { m = m + 1 }' 'm }' 'law forever(a: int): spin(a) == 1' 'law after(a: int): a * a >= 0' >laws.wax
verdicts=$("$native_wax" --seconds 1 verify laws.wax 2>/dev/null)
check "a law past the cap is Untested, the law after it keeps its verdict" "$(echo "$verdicts" | grep -oE '^(forever: Untested, its trial ran past 1 s|after: (Proved|Tested))' | sed -E 's/Proved|Tested/held/')" "forever: Untested, its trial ran past 1 s
after: held"
printf '%s\n' 'down(n: int): int := if n == 0 then 0 else down(n - 2)' 'law down(4) == 0' 'print down(3)' >down.wax
check "a top level past the cap runs no law, and wax verify says so" "$("$native_wax" --seconds 1 verify down.wax 2>&1 | grep -oE 'the laws did not run: down.wax ran past the time cap of 1 s|down\(4\) == 0: Untested')" "the laws did not run: down.wax ran past the time cap of 1 s
down(4) == 0: Untested"
check "--seconds after the command is told its place" "$("$native_wax" verify --seconds 1 down.wax 2>&1 | grep -o '^wax: --seconds stands before the command: wax --seconds <n> verify')" "wax: --seconds stands before the command: wax --seconds <n> verify"
seed_folder=$(dirname "$native_wax")/wax-seed/
check "the proof search past its cap says so and names no option" "$("$native_wax" --seconds 1 "${seed_folder}verify.wasm" --seed "$seed_folder" laws.wax 2>&1 </dev/null | grep '^wax: ')" "wax: the proof search ended after 1 s: a law it had not decided is not proved"
check "--heap-mb reaches the proof search of wax verify" "$("$native_wax" --heap-mb 64 verify laws.wax 2>&1 | grep -o -m1 'verify.wasm.s live data outgrew half its GC heap of 64 MB')" "verify.wasm's live data outgrew half its GC heap of 64 MB"
# (a program sets itself a cap of 1 s, as the native wax sets one every run has, and sleeps past it)
printf '%s\n' 'use web' 'use c' 'time_cap_set(seconds: i64, said: text, file: text): void from "c"' 'if args.contains("capped") { time_cap_set(1, "capped", "none") }' 'if args.contains("serving") { listening(0) }' 'sleep_ms(3000)' 'print "still here"' >waiting.wax
check "a program that serves outlives the cap every run has" "$("$native_wax" waiting.wax capped serving 2>&1)" "still here"
check "one that serves nothing does not" "$("$native_wax" waiting.wax capped 2>&1)" "capped"
check "--seconds given ends a server too" "$("$native_wax" --seconds 1 waiting.wax serving 2>&1 | grep -o 'ran past the time cap of 1 s')" "ran past the time cap of 1 s"
exit $failures
