# scripts/lib/platform.sh: where the machine-wide job slots live and how many there are (sourced by job-slot.sh); the
# store is the one warp's sessions share on this machine, so wax's and warp's runs take slots from one count
# what is so on this machine only, set in its own file, where there is one: MACHINE_SLOT_STORE, the folder of the job
# slots; MACHINE_BUILD_VOLUME, the volume of the trees and the compilers they share; MACHINE_LANDING_TREES=(…)
MACHINE_FILE=$HOME/.config/wax/machine.sh
[ ! -f "$MACHINE_FILE" ] || source "$MACHINE_FILE"
if [ -n "${MACHINE_SLOT_STORE:-}" ]; then slot_store=${WARP_COMPILER_STORE:-$MACHINE_SLOT_STORE}
elif [ -d /workspace/warp-store ]; then slot_store=${WARP_COMPILER_STORE:-/workspace/warp-store}  # the box's, shared by its agents
else slot_store=${WARP_COMPILER_STORE:-$HOME/.cache/wax/compilers}; fi
# the integrator's landing trees, warp's and wax's: their runs may take one more job slot, which no other run takes, so
# a landing never starves (a tree whose name only starts the same, integrate2, is no landing tree), and run all their
# tests at once
INTEGRATION_TREES=(${MACHINE_LANDING_TREES[@]+"${MACHINE_LANDING_TREES[@]}"})
# whether a run with this working folder and command line belongs to a landing tree
landing_run() {
	local tree
	for tree in ${INTEGRATION_TREES[@]+"${INTEGRATION_TREES[@]}"}; do [[ " $PWD/ $*/" == *" $tree/"* ]] && return 0; done
	return 1
}
# how many tests one run starts at once: on the Mac a worker's tree runs one at a time, its heavy runs going to the
# cloud (notes/agents/procedure.md); a landing tree, and any other machine, uses all cores but FREE_CORES
test_runners() {
	if [ "$(uname)" = Darwin ] && ! landing_run "$@"; then echo 1; else job_cores; fi
}
# the compilers built from wax's tree, shared by every tree on this Mac, each in a folder named by the hash of its
# inputs (test/wax/compile.sh); its volume is the worktrees', so a tree copies from it by clones
WAX_STORE_VOLUME=${MACHINE_BUILD_VOLUME:-}
WAX_STORE=$WAX_STORE_VOLUME/Build/wax-store
# wax_store_found: the store's real path; elsewhere than a Mac there is none, and a Mac without its volume says so
wax_store_found() {
	[ "$(uname)" = Darwin ] && [ -n "$WAX_STORE_VOLUME" ] || return 1
	/sbin/mount | grep -q " on $WAX_STORE_VOLUME " || { echo "wax: $WAX_STORE_VOLUME is not mounted: the compiler builds into this tree's data/, shared with no other tree" >&2; return 1; }
	mkdir -p "$WAX_STORE" && (cd -P "$WAX_STORE" && pwd -P)
}
# the compilers the store keeps: the newest WAX_STORE_KEPT_COUNT, and every one younger than WAX_STORE_KEPT_HOURS
WAX_STORE_KEPT_COUNT=100
WAX_STORE_KEPT_HOURS=4
# wax_store_pruned [--dry-run] [<store>]: the store's compiler folders (wax1-*) beyond the kept ones removed, each one
# printed; a folder a process has open (its files, its working folder), or the installed wax or its seed lives in, stays.
# --dry-run only prints them. test/wax/compile.sh runs it after each build, so the store never outgrows its volume
# lsof -nP looks up no host and port names, which can take a minute and a half
wax_store_pruned() {
	local dry= store folder name index=0 protected
	[ "${1-}" = --dry-run ] && { dry=1; shift; }
	store=${1:-$(wax_store_found)} && store=$(cd -P "$store" && pwd -P) || return 1 # lsof names real paths
	protected=$({
		lsof -w -nP -Fn 2>/dev/null | awk -v store="$store/" 'index(substr($0, 2), store) == 1 { split(substr($0, 2 + length(store)), part, "/"); print part[1] }'
		for folder in "$(command -v wax)" "$(wax_seed_found)"; do readlink -f "$folder"; done | awk -v store="$store/" 'index($0, store) == 1 { split(substr($0, 1 + length(store)), part, "/"); print part[1] }'
	} | sort -u)
	while IFS= read -r folder; do
		index=$((index + 1)); name=${folder##*/}
		[ "$index" -le "$WAX_STORE_KEPT_COUNT" ] && continue
		[ -n "$(find "$folder" -maxdepth 0 -mmin "-$((WAX_STORE_KEPT_HOURS * 60))")" ] && continue
		[[ $'\n'$protected$'\n' == *$'\n'$name$'\n'* ]] && continue
		echo "$folder"
		[ -n "$dry" ] || rm -rf "$folder"
	done < <(ls -dt "$store"/wax1-* 2>/dev/null)
}
# the folder a tree's test runs go in, and its compilers where no store is, by its real path: a module's WASI follows no
# link to an absolute path (data/ is often one, to a scratch volume)
WAX_TREE_DATA=data/wax-tests
wax_tree_data() { mkdir -p "$1/$WAX_TREE_DATA" && (cd -P "$1/$WAX_TREE_DATA" && pwd -P); }
# wax_builds_found <tree>: where the tree's compilers are built: the store, else the tree's own data
wax_builds_found() { wax_store_found || wax_tree_data "$1"; }
build_output_ready() { [ -f "$1" ] && [ -s "$1" ] && test "${2:--s}" "$1"; }
# placed <built> <folder>: the built folder put in place whole by one rename, unless another build, in this tree or
# another, put the folder there first: that one stays, the same bytes, and this one goes
placed() {
	local error="no completed $3"
	if build_output_ready "$1/$3" "${4:--s}"; then
		error=$(perl -e 'rename $ARGV[0], $ARGV[1] or die "$!\n"' "$1" "$2" 2>&1) && return 0
	fi
	build_output_ready "$2/$3" "${4:--s}" && { rm -rf "$1"; return; }
	echo "placed: cannot publish $1 to $2: $error; $1 retained" >&2
	return 1
}
# how many test and census jobs run at once machine-wide, from every worktree: all cores but FREE_CORES, and no more
# than the memory left after MEMORY_RESERVED holds at JOB_PEAK_MEMORY each (a compile of wax fills its 4 GB GC heap,
# run.wax heap_mb, and peaks at 4.3 GB), or
# <store>/job-slots/count when present (43 parallel test runs of ten workers drove the load to 106)
FREE_CORES=2
# the cores jobs may take: all but FREE_CORES, at least one; 0 where their number cannot be read
job_cores() { local cores=$(getconf _NPROCESSORS_ONLN); echo $(( cores > FREE_CORES ? cores - FREE_CORES : cores > 0 )); }
JOB_PEAK_MEMORY=$((4608 * 1024 * 1024))
# the memory kept free: on the Mac, where people work beside the jobs, more than on a box that only runs jobs
[ "$(uname)" = Darwin ] && RESERVED_GB=8 || RESERVED_GB=2
MEMORY_RESERVED=$((RESERVED_GB * 1024 * 1024 * 1024))
# one slot's memory budget, which its command's processes share (scripts/guarded.sh): twice a compile's peak; past it a
# command runs away
SLOT_MEMORY_CAP_GB=$((2 * JOB_PEAK_MEMORY / 1024 / 1024 / 1024))
# how many compiles one slot runs side by side within its budget, at most the machine's job slots
slot_compiles() {
	local by_memory=$(( SLOT_MEMORY_CAP_GB * 1024 * 1024 * 1024 / JOB_PEAK_MEMORY )) slots
	slots=$(job_slots) || return 1
	echo $(( slots < by_memory ? slots : by_memory ))
}
# by full path: cron's PATH has no /usr/sbin
memory_bytes() { /usr/sbin/sysctl -n hw.memsize 2>/dev/null || awk '$1 == "MemTotal:" { print $2 * 1024 }' /proc/meminfo; }
# the memory free now: none while macOS calls the pressure critical, or <store>/job-slots/memory-free when present
CRITICAL_PRESSURE=4
memory_free_bytes() {
	cat "$slot_store/job-slots/memory-free" 2>/dev/null && return
	local level  # the pressure, then the percentage free
	level=($(/usr/sbin/sysctl -n kern.memorystatus_vm_pressure_level kern.memorystatus_level 2>/dev/null))
	if [ ${#level[@]} = 2 ]; then
		[ "${level[0]}" -lt $CRITICAL_PRESSURE ] && echo $(( $(memory_bytes) / 100 * level[1] )) || echo 0
	else awk '$1 == "MemAvailable:" { print $2 * 1024 }' /proc/meminfo; fi
}
# a run starts beside others only where a whole job fits before the reserve; past MEMORY_TO_STOP the newest one that can
# start again is stopped (scripts/job-slot.sh --restartable)
MEMORY_TO_START=$((MEMORY_RESERVED + JOB_PEAK_MEMORY))
MEMORY_TO_STOP=$JOB_PEAK_MEMORY
# memory_held <pids>: the kilobytes these processes hold in all, those of the largest one and its command line. What a
# process holds is not what is resident (ps rss): a full machine compresses and swaps its pages, and a runaway of 2 GB
# showed less than 1 (2026-12-30). A Mac tells it as the footprint, Linux as resident and swapped; a process neither
# reads, another user's or one just ended, counts as resident
memory_held() {
	[ $# -gt 0 ] || return 0
	{
		ps -o pid=,rss=,command= -p "$(IFS=,; echo "$*")"
		if [ "$(uname)" = Darwin ]; then footprint -f bytes --noCategories "${@/#/--pid=}" 2>/dev/null | sed -nE 's/^.* \[([0-9]+)\]: .*Footprint: ([0-9]+) B .*/held \1 \2/p'
		else local paths=("${@/#//proc/}"); awk '/^VmSwap:/ { split(FILENAME, part, "/"); print "swapped", part[3], $2 }' "${paths[@]/%//status}" 2>/dev/null; fi
	} | awk '
		$1 == "held" { held[$2] = $3 / 1024; next }
		$1 == "swapped" { held[$2] += $3; next }
		{ pid = $1; held[pid] = $2; sub(/^ *[0-9]+ +[0-9]+ /, ""); line[pid] = $0 }
		END { for (pid in line) { total += held[pid]; if (held[pid] >= most) { most = held[pid]; largest = line[pid] } }; printf "%d %d %s\n", total, most, largest }'
}
memory_below() { [ "$(memory_free_bytes)" -lt "$1" ]; }
# at least one: a run alone starts whatever the memory (scripts/job-slot.sh memory_to_start)
job_slots() {
	cat "$slot_store/job-slots/count" 2>/dev/null && return
	local by_cores=$(job_cores) memory=$(memory_bytes)
	[ "$by_cores" -ge 1 ] && [ "${memory:-0}" -ge 1 ] || { echo "job_slots: getconf or memory_bytes read nothing (cores $by_cores, memory ${memory:-0}); write a count to $slot_store/job-slots/count" >&2; return 1; }
	local by_memory=$(( (memory - MEMORY_RESERVED) / JOB_PEAK_MEMORY ))
	local slots=$(( by_cores < by_memory ? by_cores : by_memory ))
	echo $(( slots > 1 ? slots : 1 ))
}
