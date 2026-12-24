# scripts/lib/wax-host.sh: what runs wax's modules (sourced by scripts/refresh-seed.sh and wax/extensions/native/build.sh):
# the native wax on PATH, else (the first build on a new machine) wasmtime's own command with the proposals wax's
# modules use, calling their main with the module's path as its program's
WASMTIME_PROPOSALS=gc=y,function-references=y,exceptions=y
# the native wax's wasm stack (wax/extensions/native/run.wax WASM_STACK_BYTES), which a compile of wax's compiler needs,
# inside a process stack let grow as far as the system allows
WASMTIME_STACK=max-wasm-stack=251658240
# the GC heap a run gets when its caps name none, the native wax's (wax/extensions/native/run.wax heap_mb): one size from
# the start, as a heap that starts small and grows is collected so often that a compile of wax takes seven times as long
WASMTIME_HEAP_MB=4096
# every compile on the native wax takes one of the machine's job slots, in place inside a run that holds one: a compile
# of wax's compiler peaks over 3 GB, and the builds of six trees at once outside the slots swapped the machine
JOB_SLOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)/job-slot.sh"
# wax_ran <module.wasm> [<arguments>…]: the module run with the arguments, its status the run's
wax_ran() { if command -v wax >/dev/null; then "$JOB_SLOT" wax "$@"; else wasmtime_ran "$@"; fi; }
# wasmtime_ran <module.wasm> [<arguments>…]: the module run on wasmtime's own command, as the native wax runs it; a
# machine with no native wax yet takes a `wax` command that does only this (.github/workflows/windows.yml); of the
# native wax's caps before the module, each with its value, `--heap-mb 4096` sizes the heap here too, the others are its own
wasmtime_ran() (
	heap_mb=$WASMTIME_HEAP_MB
	while [[ $1 == --heap-mb || $1 == --seconds || $1 == --memory-gb ]]; do [[ $1 != --heap-mb ]] || heap_mb=$2; shift 2; done
	heap_bytes=$((heap_mb * 1024 * 1024))
	read=()
	for argument in "$@"; do read+=("$(module_path "$argument")"); done
	ulimit -s unlimited 2>/dev/null || ulimit -s "$(ulimit -H -s)" 2>/dev/null
	preloads=$(modules_preloaded "$1")
	started=${1%.wasm}.started.wasm
	started_first $preloads >"$started.$$" && mv -f "$started.$$" "$started" || exit 1
	MSYS_NO_PATHCONV=1 wasmtime run -W "$WASMTIME_PROPOSALS,$WASMTIME_STACK" -O "gc-heap-initial-size=$heap_bytes,gc-heap-reservation=$heap_bytes,gc-heap-reservation-for-growth=0,gc-heap-may-move=n" --dir . --dir "$(root_folder)" $preloads --preload "program=$(host_path "$1")" --invoke main --argv0 "${read[0]}" "$(host_path "$started")" "${read[@]:1}"
)
# wasmtime_wax_written <path>: a `wax` command there that runs modules by wasmtime_ran of these scripts, for a machine with
# no native wax yet
wasmtime_wax_written() {
	printf '#!/bin/bash\nsource "%s/scripts/lib/wax-host.sh" && wasmtime_ran "$@"\n' "$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd -P)" >"$1" && chmod +x "$1"
}
# started_first [--preload <name>=<file>]…: the module wasmtime runs, as text: its main runs each preloaded module's
# warp/start, which sets that module's constants, then the program's main, as the native wax and the playground do
started_first() {
	local preload imports='' calls=''
	for preload in "$@"; do
		[ "$preload" = --preload ] && continue
		imports+="(import \"${preload%%=*}\" \"warp/start\" (func \$${preload%%=*})) "
		calls+="call \$${preload%%=*} "
	done
	echo "(module $imports(import \"program\" \"main\" (func \$main)) (func (export \"main\") ${calls}call \$main))"
}
# the modules a module imports, which the native wax links (wax/extensions/native/linking.wax module_path): its types
# module by its absolute path, the library by its hash's name (extensions/wasm/library.wax), each preloaded under that
# name, found by it in the module's bytes; an empty one is none yet (a build step's types module before the compiler
# writes it, scripts/lib/wax-beside.sh wax_stage_prepared)
modules_preloaded() {
	local name file
	for name in $(grep -aoE '/[A-Za-z0-9_./-]+\.wasm|types-[0-9]+\.wasm' "$1" | sort -u); do
		file=$(import_found "$name" "$1")
		[ -s "$file" ] && echo "--preload $name=$(host_path "$file")"
	done
}
# the file a module's import names: an absolute path as it stands, else the first there of the name beside the module,
# in the library folder the module records, in the seed folder beside the wax on PATH
import_found() {
	local folder
	case $1 in /*) guest_file "$1"; return ;; esac
	for folder in "$(dirname "$2")" "$(recorded_folder "$2")" "$(dirname "$(readlink -f "$(command -v wax)")")/wax-seed"; do
		[ -f "$folder/$1" ] && { echo "$folder/$1"; return; }
	done
}
# the folder of the library a compiled module records in its custom section (extensions/wasm/modules.wax): the path
# right after the section's name
recorded_folder() {
	local at
	at=$(grep -aob 'wax\.library/' "$1" | tail -1 | cut -d: -f1)
	[ -n "$at" ] && tail -c +$((at + 12)) "$1" | grep -aoE -m1 '^/[A-Za-z0-9_./-]+' | head -1
}
# a path the module reads, as bash finds the file: on Windows below the drive (root_folder)
guest_file() { if on_windows; then echo "/$(drive)$1"; else echo "$1"; fi; }
# Windows: the module's / is the drive bash works on (wax opens an absolute path below /, types/host.wax ROOT_FOLDER),
# so a path Git Bash writes as /<drive>/… reaches it as /…, left so for the module (MSYS_NO_PATHCONV); the module's own
# file wasmtime opens as the host names it
on_windows() { case $(uname -s) in MINGW* | MSYS*) return 0 ;; *) return 1 ;; esac; }
# the current folder's drive, read as POSIX writes it: a sh a Windows program starts holds it as Windows does, D:/a
drive() { cygpath -u "$PWD" | cut -d/ -f2; }
root_folder() { if on_windows; then local drive=$(drive); echo "${drive^^}:\\::/"; else echo /; fi; }
module_path() { if on_windows && [[ $1 == /$(drive)/* ]]; then echo "${1#/$(drive)}"; else echo "$1"; fi; }
host_path() { if on_windows; then cygpath -w "$1"; else echo "$1"; fi; }
