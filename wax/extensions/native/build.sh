#!/usr/bin/env bash
# A wax program built to a native executable: compiled by wax to a module, which wasm2c writes as C, which cc
# builds with wasm2c's runtime, lib/native/wasi.c and the C glue of its imports (main.c, glue.awk beside this
# script). wasm2c takes no GC type, so its texts, lists, enums and class instances are in the module's memory
# (memory.wax beside this script), as the compiler writes them for `native`, which reads types/memory_texts.wax and
# types/memory_lists.wax in the place of types/text_bytes.wax and types/list_items.wax; an uncaught raise is written to
# stderr. Maps and catches of a text are in its memory too; `any`, `number` and the enum cases holding them stay GC
# values it cannot use.
#   wax/extensions/native/build.sh [--standalone] [--fast] [--wax <executable>] <compiler.wasm> <program.wax> <executable> [<C compiler arguments>…]
#   wax/extensions/native/build.sh [--heap-mb <n>] --module <module.wasm> <executable> [<C compiler arguments>…]
# --module: a program compiled already, with its values garbage collected, by `wax build` (driver.wax built): any program,
# where the form above takes one of no GC value. Its wasm2c is wax's own wabt with garbage collection (wabt.sh),
# its entry program.c; --heap-mb: the most its heap may take
# --standalone: the parts of the compiler's seed folder (scripts/lib/wax-beside.sh WAX_PARTS) built into the executable,
# which the native wax unpacks once into its cache folder (main.c wax_seed, linking.wax seed_folder_found) in place of
# a wax-seed/ folder beside it; and each library -l<name> whose static library lib<name>.a is in a -L folder linked
# whole into it (its functions are found by name, so no reference pulls them in): one file, needing only the system's
# --fast: the program's ints are machine words (wiki/fast.md), as the native wax's own are: it carries C's 64 bits as they
# are, a double's among them
# the arguments after the executable are the C compiler's, the libraries the program's C functions are in:
# scripts/lib/wax-beside.sh wax_linked's for the native wax (driver.wax)
# The compiler runs on the native wax given by --wax (`wax build` passes itself, so it works from any folder, from
# the seed folder beside an installed wax), else on the native wax on PATH, else on wasmtime (scripts/lib/wax-host.sh).
# The C headers are lib/ beside this script (the seed folder's or the tree's). The build's files go in
# <executable>.build/
set -euo pipefail
C_COMPILER=cc
# -std=gnu2x: wasm2c writes C23 (static asserts without a message), by the name compilers before gcc 14 and clang 18 know
# too, and glibc shows POSIX (sigaction, sigaltstack) only
# to a GNU dialect
C_FLAGS="-O2 -std=gnu2x"
MODULE_NAME=program
# the words an int's operation calls past the small ints only (kernel/primitives.wax INT_ROWS) and a raise, as wasm2c declares
# them: the C compiler is told they are seldom called, so it keeps them off the way a program mostly takes
SELDOM_CALLED='s/^static .* w2c_program_(carried|raise)_.*;$/__attribute__((cold)) &/'
# clang writes a called function out in place up to this size, 225 by itself: a list's read and the checks in it
INLINED_SIZE=700
WASM2C_RUNTIME=share/wabt/wasm2c
WABT_HEADERS=include
STANDALONE_OPTION=--standalone
# spelled the same in extensions/options.wax CommandOption.Fast, which the compiler reads
FAST_OPTION=--fast
# the seed's name: the first digits of its parts' contents hashed, so a seed built again unchanged finds its unpacked folder
SEED_NAME_DIGITS=12
# how many hex digits name wasm2c's runtime compiled, kept in wax's cache folder (wabt.sh KEPT_FOLDER)
RUNTIME_KEY_DIGITS=16
# the main thread's stack, 256 MB (lib/native/wasi.c PROGRAM_STACK_BYTES, the thread it gives elsewhere)
MAIN_STACK_BYTES=0x10000000

# spelled the same in wax/extensions/native/driver.wax WAX_OPTION, which passes it
WAX_OPTION=--wax
# spelled the same in driver.wax MODULE_OPTION, which passes it
MODULE_OPTION=--module
# spelled the same in extensions/options.wax CommandOption.HeapMb, which driver.wax passes
HEAP_OPTION=--heap-mb
standalone="" wax_executable="" fast=() module="" heap_limit=""
while true; do
	case ${1-} in
		"$STANDALONE_OPTION") standalone=1; shift ;;
		"$FAST_OPTION") fast=("$FAST_OPTION"); shift ;;
		"$WAX_OPTION") wax_executable=${2-}; shift $(($# > 1 ? 2 : 1)) ;;
		"$HEAP_OPTION") heap_limit=-DHEAP_LIMIT_MB=${2-}; shift $(($# > 1 ? 2 : 1)) ;;
		"$MODULE_OPTION") module=${2-}; shift $(($# > 1 ? 2 : 1)) ;;
		*) break ;;
	esac
done
[ -z "$module" ] || set -- "" "" "$@"
[ $# -ge 3 ] || { echo "usage: $0 [$STANDALONE_OPTION] [$FAST_OPTION] [$WAX_OPTION <executable>] <compiler.wasm> <program.wax> <executable> [<C compiler arguments>…], or $0 [$HEAP_OPTION <n>] $MODULE_OPTION <module.wasm> <executable> [<C compiler arguments>…]" >&2; exit 2; }
compiler=$1 program=$2 executable=$3
shift 3
# whole_archive <static library>: the linker's arguments that link all of it
whole_archive() {
	case $(uname -s) in
		Darwin) echo "-Wl,-force_load,$1" ;;
		*) echo "-Wl,--whole-archive,$1,--no-whole-archive" ;;
	esac
}
# the linker's arguments each system spells its own way: the executable's own C functions (main.c native_call,
# wax_host_callback) exported, found by name as libc's are; on Windows its threads (winpthreads, linked in, so no
# DLL of the compiler's goes with it) and a main thread's stack as deep as the others give it (Windows gives 1 MB,
# macOS 8 MB; lib/native/wasi.c runs the program on macOS's main thread): deeper than the wasm stack a run may take
# (run.wax WASM_STACK_BYTES), so a recursion too deep traps in wasm, never overflows the host
system_linked() {
	case $(uname -s) in
		MINGW* | MSYS*) echo "-Wl,--export-all-symbols -Wl,-Bstatic -lpthread -Wl,-Bdynamic -Wl,--stack,$MAIN_STACK_BYTES" ;;
		Darwin) echo "-rdynamic -Wl,-stack_size,$MAIN_STACK_BYTES" ;;
		*) echo "-rdynamic" ;;
	esac
}
# the C compiler's arguments of a standalone build: each -l<name> with a lib<name>.a in a -L folder replaced by it whole
statically_linked() {
	local argument folder folders=() static
	for argument in "$@"; do case $argument in -L*) folders+=("${argument#-L}") ;; esac; done
	for argument in "$@"; do
		static=""
		case $argument in -l*) for folder in ${folders[@]+"${folders[@]}"}; do [ -f "$folder/lib${argument#-l}.a" ] && static=$folder/lib${argument#-l}.a && break; done ;; esac
		if [ -n "$static" ]; then whole_archive "$static"; else echo "$argument"; fi
	done
}
if [ -n "$standalone" ] && [ $# -gt 0 ]; then
	linked=()
	while IFS= read -r argument; do linked+=("$argument"); done < <(statically_linked "$@")
	set -- "${linked[@]}"
fi
here="$(cd -P "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
# the C headers travel with this script, never with the compiler: the seed folder's lib/ (two folders up) or the tree's (three)
library=$(for up in ../.. ../../..; do [ -d "$here/$up/lib/native" ] && { cd -P "$here/$up/lib" && pwd -P; break; }; done)
[ -n "$library" ] || { echo "build.sh: no lib/native beside this script ($here)" >&2; exit 1; }
source "$here/wabt.sh"
# the C compiler's and the linker's arguments that leave out what a program of --module does not reach, its functions
# hidden (HIDDEN) but those found by name
HIDDEN=-fvisibility=hidden
unused_dropped() {
	case $(uname -s) in
		Darwin) echo "-Wl,-dead_strip -Wl,-x" ;;
		*) echo "-Wl,--gc-sections -Wl,-s" ;;
	esac
}
written_in_place() {
	case $("$C_COMPILER" --version) in *clang*) echo "-mllvm -inline-threshold=$INLINED_SIZE" ;; esac
}
# compiled <C file> <object> [<flag>…]
compiled() {
	local file=$1 object=$2
	shift 2
	"$C_COMPILER" $C_FLAGS -ffunction-sections -fdata-sections -I"$building" -I"$wabt/$WASM2C_RUNTIME" -I"$wabt/$WABT_HEADERS" -I"$library" -c "$file" -o "$object" "$@"
}
# written_as_c <wasm2c> <module> [<option>…]: the module's C in the build's folder
written_as_c() {
	local wasm2c=$1 module=$2
	shift 2
	"$wasm2c" "$@" "$module" -n "$MODULE_NAME" -o "$building/$MODULE_NAME.c"
	sed -E "$SELDOM_CALLED" "$building/$MODULE_NAME.c" >"$building/told.c" && mv "$building/told.c" "$building/$MODULE_NAME.c"
}
# runtime_compiled: the folder of the wabt's runtime compiled, kept for its sources, the C compiler and its flags
runtime_compiled() {
	local kept making part
	kept=$KEPT_FOLDER/wasm2c-runtime-$({ cat "$wabt/$WASM2C_RUNTIME"/* "$wabt/$WABT_HEADERS"/wasm-rt*.h; "$C_COMPILER" --version; echo "$C_FLAGS"; } | sha256_of | cut -c1-$RUNTIME_KEY_DIGITS)
	if [ ! -d "$kept" ]; then
		making=$kept.$$
		mkdir -p "$making"
		for part in impl mem-impl exceptions-impl gc-impl gc-copy-impl; do compiled "$wabt/$WASM2C_RUNTIME/wasm-rt-$part.c" "$making/$part.o" $HIDDEN || return 1; done
		if [ -d "$kept" ]; then rm -rf "$making"; else mv "$making" "$kept"; fi
	fi
	echo "$kept"
}
command -v "$C_COMPILER" >/dev/null || { echo "wax build: no C compiler, $C_COMPILER, on the PATH (macOS: xcode-select --install; Debian, Ubuntu: apt install gcc; Fedora: dnf install gcc)" >&2; exit 1; }
if [ -n "$module" ]; then
	wabt=$(wabt_folder "$here/../../..")
	building="$executable.build"
	mkdir -p "$building" && building="$(cd -P "$building" && pwd -P)"
	written_as_c "$wabt/bin/wasm2c" "$module" --enable-gc
	awk -f "$here/glue.awk" "$building/$MODULE_NAME.h" >"$building/glue.c"
	runtime=$(runtime_compiled)
	compiled "$building/$MODULE_NAME.c" "$building/$MODULE_NAME.o" $HIDDEN $(written_in_place)
	compiled "$here/program.c" "$building/entry.o" $heap_limit
	"$C_COMPILER" $C_FLAGS $(system_linked) $(unused_dropped) -o "$executable" "$building/$MODULE_NAME.o" "$building/entry.o" "$runtime"/*.o -lm "$@"
	rm -rf "$building"
	exit
fi
# wax_compiled <arguments>: the compiler run by the wax given, else by the host
if [ -n "$wax_executable" ]; then wax_compiled() { "$wax_executable" "$@"; }
else source "$here/../../../scripts/lib/wax-host.sh"; wax_compiled() { wax_ran "$@"; }; fi
# a call in last place is wasm's return_call, which wasm2c writes correctly only after 1.0.42: the Homebrew keg
# wabt-head (a local tap) stands in for wabt until then
# TODO (card tail-call-slowdown) at wabt 1.0.43: brew unpin wabt-head && brew uninstall wabt-head && brew upgrade wabt && brew link wabt
wasm2c=$(command -v wasm2c) || { echo "no wasm2c on the PATH (brew install wabt)" >&2; exit 1; }
wabt="$(cd -P "$(dirname "$(readlink -f "$wasm2c")")/.." && pwd -P)"
building="$executable.build"
mkdir -p "$building" && building="$(cd -P "$building" && pwd -P)"
[ -z "$standalone" ] || source "$here/../../../scripts/lib/wax-beside.sh" || { echo "--standalone needs wax's tree" >&2; exit 1; }
# (the library the compiler compiled once, types.wasm, is the GC one: a native build compiles the types module's files
# anew, from their code in the warm state, its own files for texts and lists among them)
wax_compiled "$compiler" ${fast[@]+"${fast[@]}"} native "$program" "$building/$MODULE_NAME.wasm"
written_as_c "$wasm2c" "$building/$MODULE_NAME.wasm"
seed=()
if [ -n "$standalone" ]; then
	seeded="$(dirname "$compiler")"
	parts=("${WAX_PARTS[@]}" $(cd "$seeded" && echo $WAX_LIBRARY_LINKED))
	(cd "$seeded" && COPYFILE_DISABLE=1 tar -cf "$building/seed.tar" "${parts[@]}")
	seed_name=seed-$(cd "$seeded" && find "${parts[@]}" -type f | sort | xargs shasum | shasum | cut -c1-$SEED_NAME_DIGITS)
	seed=(-DWAX_SEED="\"$building/seed.tar\"" -DWAX_SEED_NAME="\"$seed_name\"")
fi
awk -f "$here/glue.awk" "$building/$MODULE_NAME.h" >"$building/glue.c"
"$C_COMPILER" $C_FLAGS $(system_linked) ${seed[@]+"${seed[@]}"} -I"$building" -I"$wabt/$WASM2C_RUNTIME" -I"$wabt/$WABT_HEADERS" -I"$library" -o "$executable" \
	"$building/$MODULE_NAME.c" "$here/main.c" "$wabt/$WASM2C_RUNTIME/wasm-rt-impl.c" "$wabt/$WASM2C_RUNTIME/wasm-rt-mem-impl.c" "$wabt/$WASM2C_RUNTIME/wasm-rt-exceptions-impl.c" -lm "$@"
rm -rf "$building"
