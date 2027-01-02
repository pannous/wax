#!/usr/bin/env bash
# Every job slot's command runs guarded (scripts/guarded.sh): its output and status its own, a runaway past the memory
# or time cap killed with its largest process named. Source: warp-supervisor 2026-11-22, after one runaway wax took
# 90 GB and the terminal with it. Run it with bash test/wax/test_guarded.sh
source "$(dirname "$0")/../native/checks.sh"
guarded="$(dirname "$0")/../../scripts/guarded.sh"

# what a guarded run says on stderr, if it was killed (the cap, a process past the time cap), and its status
guarded_run() { "$guarded" "$@" 2>&1 >/dev/null | grep -o 'past the cap of [0-9]* [GBs]*\(: .*\)*\|runaway-input'; echo "status ${PIPESTATUS[0]}"; }

check "a guarded command's output and status are its own" "$("$guarded" bash -c 'echo said; exit 3'; echo "status $?")" "said
status 3"
check "a command past the memory cap is killed and its input named" \
	"$(guarded_run --memory-gb 1 python3 -c 'block = bytearray(2 << 30); import time; time.sleep(30)  # runaway-input')" \
	"past the cap of 1 GB
runaway-input
status 137"
check "a command whose processes pass the memory cap only together is killed, the tree named as the holder" \
	"$("$guarded" --memory-gb 1 bash -c 'for half in 1 2; do python3 -c "block = b\"x\" * (700 << 20); import time; time.sleep(30)" & done; wait' 2>&1 >/dev/null | grep -o 'past the cap of 1 GB\|took it together'; echo "status ${PIPESTATUS[0]}")" \
	"past the cap of 1 GB
took it together
status 137"
# memory a process holds though none of it is resident, as swapped or compressed pages are: macOS keeps a named memory
# object on its maker's account after it is unmapped (300 MB of it, against a cap of 200)
HELD_UNMAPPED='
import ctypes, time
size, NAMED, ON_ACCOUNT, READ_WRITE, ANYWHERE, COPY = 300 << 20, 0x020000, 0x002000, 3, 1, 1
kernel, long = ctypes.CDLL(None), ctypes.c_uint64
task = ctypes.c_uint.in_dll(kernel, "mach_task_self_").value
held, length, at = ctypes.c_uint(0), long(size), long(0)
assert kernel.mach_make_memory_entry_64(task, ctypes.byref(length), long(0), NAMED | ON_ACCOUNT | READ_WRITE, ctypes.byref(held), 0) == 0
assert kernel.mach_vm_map(task, ctypes.byref(at), long(size), long(0), ANYWHERE, held, long(0), 0, READ_WRITE, READ_WRITE, COPY) == 0
ctypes.memset(at.value, 1, size)
kernel.mach_vm_deallocate(task, at, long(size))
time.sleep(8)
'
[ "$(uname)" != Darwin ] || check "memory a command holds counts though it is not resident" \
	"$("$guarded" --memory-gb 0.2 python3 -c "$HELD_UNMAPPED" 2>&1 | grep -o 'took 0.3 GB, past the cap of 0.2 GB'; echo "status ${PIPESTATUS[0]}")" \
	"took 0.3 GB, past the cap of 0.2 GB
status 137"
check "a command past the time cap is killed, its children too" \
	"$(guarded_run --seconds 1 bash -c 'sleep 30 & sleep 30')" \
	"past the cap of 1 s: sleep 30
status 137"
check "a script of short runs may take longer than the time cap" "$("$guarded" --seconds 2 bash -c 'for run in 1 2 3 4; do sleep 1; done; echo done'; echo "status $?")" "done
status 0"
check "a script of short runs past the cap given for it as a whole is killed" "$("$guarded" --whole-seconds 2 bash -c 'for run in 1 2 3 4 5 6 7 8; do sleep 1; done; echo done' 2>&1 | grep -o 'done\|its cap of 2 s'; echo "status ${PIPESTATUS[0]}")" "its cap of 2 s
status 137"
# a test cut short, its runner killed with it, as a guard kills a runaway's whole tree, is red, never green by the
# checks it printed before (test/wax/run.sh ended; card test-killed)
runner="$(dirname "$0")/run.sh"
cut_short="$(cd "$(dirname "$0")/../.." && pwd)/data/wax-tests/cut-short/test_cut_short.sh"
mkdir -p "$(dirname "$cut_short")" && printf '%s\n' 'echo "✓ a check before the cut"' 'kill -9 $PPID "$(ps -o ppid= -p $PPID)" $$' 'echo "✓ a check never reached"' >"$cut_short"
check "a test killed partway with its runner is red: it did not run to its end" "$(bash "$runner" all_run "" no no "$cut_short" | grep -c 'test_cut_short.sh: test_cut_short.sh ran to its end')" "1"
printf '%s\n' 'echo "✓ a check before the kill"' 'exit 137' >"$cut_short"
check "a test the guard killed says after how long" "$(bash "$runner" all_run "" no no "$cut_short" >/dev/null; grep -ho 'ran to its end: got stopped after [0-9]* minutes' "$(dirname "$cut_short")/../test_cut_short.sh.txt")" "ran to its end: got stopped after 0 minutes"
# the trial's output is no test's: left beside the tests' outputs, its red checks would count as the suite's
rm -f "$(dirname "$cut_short")/../test_cut_short.sh.txt"
# names without a test file among those asked for: the others run, the missing are named and the run is red; the runner in
# a tree of its own beside a stand-in compiler, as a suite runs in this one
stand_in="$(dirname "$cut_short")/tree"
mkdir -p "$stand_in/test/wax" && cp "$runner" "$stand_in/test/wax/" && ln -sfn "$(cd "$(dirname "$guarded")" && pwd)" "$stand_in/scripts"
echo 'wax=true; ran() { :; }; tools_built() { :; }' >"$stand_in/test/wax/compile.sh"
echo 'echo "✓ a check of a test that exists"' >"$stand_in/test/wax/test_present.sh"
# asked_for <names>: what a run of them says of its tests, and its status
asked_for() { bash "$stand_in/test/wax/run.sh" --wait "$@" 2>/dev/null | grep -o '^wax tests: .* tests\|^no test of .*'; echo "status ${PIPESTATUS[0]}"; }
check "a run asked for tests that do not exist runs the others, names the missing and is red" "$(asked_for absent present test/wax/test_gone.sh)" "wax tests: 1 ✓, 0 ✗, 0 ⊘ skipped in 1 tests
no test of absent test/wax/test_gone.sh, not run
status 1"
check "a run of tests that all exist is green" "$(asked_for present)" "wax tests: 1 ✓, 0 ✗, 0 ⊘ skipped in 1 tests
status 0"
check "a run asked only for tests that do not exist runs none" "$(asked_for absent)" "status 2"
# and a repository of its own, unchanged since its origin/main: whether native is needed is read there, never in the one around it
touch "$stand_in/test/wax/test_native.sh"
git -C "$stand_in" init -q && git -C "$stand_in" add test
standing=$(git -C "$stand_in" -c user.name=stand-in -c user.email= commit-tree -m "the stand-in" "$(git -C "$stand_in" write-tree)")
for ref in HEAD refs/remotes/origin/main; do git -C "$stand_in" update-ref "$ref" "$standing"; done
check "a run whose only test that exists is not needed is red for the missing one" "$(asked_for absent native)" "status 1"
exit $((failures > 0))
