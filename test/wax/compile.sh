# the helper of wax's shell tests (source it): ran <name> <program> is what the program printed, compiled by wax, the
# new compiler, and run, or the compiler's error. Its modules run on the native wax on PATH (wax/extensions/native)
source "$(dirname "${BASH_SOURCE[0]}")/../native/checks.sh"
wax=$(command -v wax) && wax=$(readlink -f "$wax") || { echo "no native wax on PATH: scripts/refresh-seed.sh installs it" >&2; exit 2; }
tree="$(cd -P "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd -P)"
source_compiler="$tree/wax/compiler.wax"
source "$tree/scripts/lib/wax-beside.sh"
source "$tree/scripts/lib/platform.sh"
source "$tree/wax/extensions/native/wabt.sh"
# with no wasm2c on PATH, the one a release of wax carries beside itself
PATH="$PATH:$(dirname "$wax")/$WABT_RELEASE/bin"
# the folder runs go in, and the compilers built, one folder each named by their inputs (wax_compiler_key), in the store
# every tree shares, else in the tree's data/ (scripts/lib/platform.sh)
data=$(wax_tree_data "$tree") || exit 1
store=$(wax_builds_found "$tree")
# wax's seed, wax built by itself, beside the native wax with its types module and kernel (scripts/refresh-seed.sh)
seed=$(wax_seed_found)
[ -f "$seed" ] || { echo "no wax seed at $seed: scripts/refresh-seed.sh --wax installs it" >&2; exit 2; }
# wax's compiler built by itself <n> times into <folder>, a folder holding it already kept; prints the module, or the
# failed step's error. A module reads its types module beside itself (the host reads no link out of a folder): wax0.wasm
# is the source compiled by the seed beside the seed's types module, so a rule form the tree's types module is the first
# to write is known; wax1.wasm the source compiled by wax0 beside the folder's types module, each next one by the one
# before. The folder is built whole beside it, from its own copy of the source, and then put in its place, so scripts
# sharing it never read half a module, and two building it at once never embed each other's library or warm state
# the warm state a compiler embeds (wax/compiler.wax WARM_STATE) and the library it holds, copied into the tree from its
# folder, for a compiler run from the tree's source
warm_state="$tree/$WAX_WARM"
library_module="$tree/$WAX_LIBRARY_MODULE"
# the term maker's files of the prover, wax/prove/bodies.wax and the files it reads a body's term with
# (notes/audit/prover-detach.md "What the prover holds")
TERM_MAKER=(bodies waits matches statements recursion courses loops)
# the compiler's own source files, listed from the tree's root, which the census walks, the term maker's after them:
# the census loads it, so its meters read the prover's own bodies too. The theory's door and its provers, the rest of
# wax/prove, stay outside the build until the switch (S3); test_theory and test_theory_verify cover them; wax usage
# (wax/extensions/usage) reads the theory's front, so it stays out too
compiler_sources() { git -c core.quotepath=off ls-files 'wax/*.wax' ':!wax/prove' ':!wax/proofs' ':!wax/extensions/usage'; printf 'wax/prove/%s.wax\n' "${TERM_MAKER[@]}"; }
compiler_built() {
	local folder=$1 last=$2 said
	# (what the build says is printed only when it fails: a notice of a build that went on is no part of the path)
	build_output_ready "$folder/wax$last.wasm" || said=$(folder_built "$folder" "$last") || { echo "$said"; return 1; }
	tree_copied "$folder/${WAX_LIBRARY_MODULE##*/}" "$library_module" && tree_copied "$folder/${WAX_WARM##*/}" "$warm_state" || return 1
	echo "$folder/wax$last.wasm"
}
folder_built() {
	local building=$1.$$
	# each step run in the folder on relative paths, as a module names the files it was compiled from: two builds of one
	# source are the same bytes wherever they ran; a failed build takes its own folder away
	mkdir -p "$building" && wax_beside_copied "$tree" "$building" && (cd "$tree/wax" && cp -R "${WAX_SOURCE[@]}" "$building/") && "$tree/scripts/job-slot.sh" --restartable bash "$tree/test/wax/compile.sh" "$building" "$2" "$1" || { rm -rf "$building"; return 1; }
	placed "$building" "$1" "wax$2.wasm" || return 1
	# the store's old compilers go once a build is in (scripts/lib/platform.sh); the folder just placed is the newest
	wax_store_pruned >/dev/null || true
	build_output_ready "$1/wax$2.wasm"
}
# the compilers of folder_built, in the folder: wax0 is the seed's, holding no library and no warm state; each next one
# is the one before's, holding the library and warm state that one writes beside the source (scripts/lib/wax-beside.sh)
steps_built() {
	local n seeded compiler
	n=0
	seeded=$(wax_seed_linked "$seed" .) && compiler=$seeded || return 1
	while [ "$n" -le "$1" ]; do
		{ wax_stage_prepared "$compiler" "$seeded" . && wax_stage_compiled "$compiler" "$seeded" . "wax$n.wasm"; } 2>&1 || return 1
		compiler=wax$n.wasm
	n=$((n + 1))
	done
}
# machine_code_written <compiler>: its machine code written beside it (wax/extensions/native/compiler.wax module_loaded)
# by one compile of a line, in the build's job slot: compiling the machine code of wax's compiler peaks over 12 GB, so
# no run sharing the folder compiles it from cold, nor many at once
machine_code_written() {
	local program=machine-code status
	echo 1 >"$program.wax" && wax_ran "$1" "$program.wax" "$program.wasm" >/dev/null
	status=$?
	rm -f "$program.wax" "$program.wasm"
	return $status
}
# a built file put in the tree whole, so a reader never sees half of it
tree_copied() { cmp -s "$1" "$2" || { cloned "$1" "$2.$$" && mv "$2.$$" "$2"; }; }
# cloned <file or folder> <new path>: a copy, a clone where the volume makes one (APFS, as the store shares the trees')
cloned() { cp -c -R "$1" "$2" 2>/dev/null || { rm -rf "$2" && cp -R "$1" "$2"; }; }
# run, not sourced, compile.sh <building folder> <n> <folder>: the build's steps alone, which folder_built runs in a
# job slot (scripts/job-slot.sh; inside a run that holds one, in that slot), so every compiler build on the machine is
# counted; a folder another build put in place while this one waited is kept
if [ "${BASH_SOURCE[0]}" = "$0" ]; then build_output_ready "$3/wax$2.wasm" || { cd "$1" && steps_built "$2" && machine_code_written "wax$2.wasm"; }; exit; fi
# the compiler under test: the module a test script is given as its first arguments, --compiler <module>
# (test/wax/run.sh --stage passes one wax built of itself), else wax1, this tree's source compiled by the seed, built
# once for each state of wax/, lib/ and the build steps (this file and scripts/lib/wax-beside.sh), and shared by every
# script of every tree; a script a test run starts finds the tree's wax of the compiler under test leading PATH (below),
# and tests that compiler, never one built from it
under_test="$(dirname "$(dirname "$wax")")/wax1.wasm"
if [ "$1" = --compiler ]; then compiler="$2"; shift 2
elif [ -f "$under_test" ]; then compiler=$under_test
else
	compiler_key=$(wax_compiler_key "$tree" "$seed") || exit 1
	compiler=$(compiler_built "$store/wax1-$compiler_key" 1) || { echo "wax1: $compiler" >&2; exit 1; }
fi
# the compiler's seed folder, beside it: the compiler as wax.wasm and what it reads beside itself, all portable, built
# once, which every native wax built for it copies (scripts/compiler-build.sh carries it elsewhere); the tools join it
# when a script first runs one (tools_built)
seed_folder="$(dirname "$compiler")/wax-seed"
seed_folder_built() {
	build_output_ready "$seed_folder/wax.wasm" && return
	mkdir -p "$seed_folder.$$" && (cd "$(dirname "$compiler")" && cp -R "${WAX_BESIDE[@]}" "${WAX_SOURCES[@]}" "$seed_folder.$$/") && cp "$compiler" "$seed_folder.$$/wax.wasm" && machine_code_copied "$seed_folder.$$" && wax_certified_copied "$(dirname "$seed")" "$seed_folder.$$" || { rm -rf "$seed_folder.$$"; return 1; }
	placed "$seed_folder.$$" "$seed_folder" wax.wasm
}
# machine_code_copied <seed folder>: the compiler's machine code beside its copy there, named by that copy's stem, the
# hash kept (wax/extensions/native/compiler.wax cache_named)
machine_code_copied() {
	local code
	for code in "${compiler%.wasm}"-*.cwasm; do [ ! -e "$code" ] || cloned "$code" "$1/wax-${code##*-}" || return 1; done
}
# tools_built: the native wax with the tools beside it (scripts/lib/wax-beside.sh WAX_TOOLS), for a script that runs
# them (`wax verify`, `wax usage`): each compiled the first time a script asks, into the compiler's seed folder, which
# every native wax built from then on copies, and copied beside this one (wax_tools_beside); prints the native wax. With no wasm2c the
# installed wax runs the modules, its own tools beside it
tools_built() {
	! command -v wasm2c >/dev/null || wax_tools_beside "$wax" || return 1
	echo "$wax"
}
# native_wax_built <folder> [--standalone]: the tree's native wax (wax/extensions/native/driver.wax) built into the
# folder, bin/wax with a copy of the compiler's seed folder beside it, wasmtime's library and, where the installed wax
# has it, wgpu's, the seed built into it too with --standalone (build.sh); prints its path or the build's error
native_wax_built() {
	local libraries="$(cd -P "$(dirname "$wax")/lib" && pwd -P)"
	wax_linked "$1"
	seed_folder_built && mkdir -p "$1/lib" && cloned "$seed_folder" "$1/wax-seed" \
		&& cp "$libraries"/libwarp_wasmtime.* "$1/lib/" \
		&& find "$libraries" -maxdepth 1 -name 'libwgpu_native.*' -exec cp {} "$1/lib/" \; \
		&& "$tree/wax/extensions/native/build.sh" --fast ${2-} "$1/wax-seed/wax.wasm" "$tree/wax/extensions/native/driver.wax" "$1/wax" "${WAX_LINKED[@]}" >"$1/build.log" 2>&1 \
		|| { echo "the tree's native wax did not build: $(grep -A3 -m1 "error\|undefined reference" "$1/build.log" || tail -3 "$1/build.log")" >&2; return 1; }
	echo "$1/wax"
}
# the modules of a test run on this tree's native wax, built once for each compiler beside it, so a program's C imports
# and the driver's other host words are this tree's; with no wasm2c the installed wax runs them, said once
tree_wax_built() {
	local folder="$(dirname "$compiler")/bin"
	build_output_ready "$folder/wax" -x || { native_wax_built "$folder.$$" >/dev/null || { rm -rf "$folder.$$"; return 1; }; placed "$folder.$$" "$folder" wax -x || return 1; }
	echo "$folder/wax"
}
# and the programs are compiled by the copy of the compiler beside it, as a user's are, so the library it writes goes
# beside that copy, never into the tree; it leads PATH, so a script running `wax` runs the wax under test, never an
# installed one
if command -v wasm2c >/dev/null; then wax=$(tree_wax_built) && compiler="$(dirname "$wax")/wax-seed/wax.wasm" && PATH="$(dirname "$wax"):$PATH" || exit 1; else echo "no wasm2c: the installed wax runs the modules, not this tree's" >&2; fi
# each test script its own folder in the tree's data/ (never the system's temporary folder)
stage="$data/$$"
mkdir -p "$stage" || exit 1
trap 'rm -rf "$stage"' EXIT

ran() {
	printf '%s\n' "$2" >"$stage/$1.wax"
	$wax "$compiler" "$stage/$1.wax" "$stage/$1.wasm" 2>&1 && $wax "$stage/$1.wasm" 2>&1
}
