# the helper of the tests that check wax's own proofs in Lean (source it, with `proof` naming the run's folder): the forms a
# program exports, the Lean modules of one folder, built after what they import, and what Lean says of them
source "$(dirname "${BASH_SOURCE[0]}")/compile.sh"
language="$tree/wax/proofs/language"
command -v lean >/dev/null || { skipped "the theorems about wax's own source" "no lean on PATH"; exit "$failures"; }
wax=$(tools_built) || exit 1
folder="$data/$proof.$$"
mkdir -p "$folder"

# the program's own forms, as the emitter takes them, written as Lean's Program (wax/prove/forms_exported.wax)
forms_exported() {
	local seed_folder="$(dirname "$wax")/wax-seed"
	[ -f "$folder/forms_exported.wasm" ] || (cd "$seed_folder" && "$wax" --heap-mb 4096 wax.wasm "$tree/wax/prove/forms_exported.wax" "$folder/forms_exported.wasm") >&2 || return 1
	"$wax" --heap-mb 4096 "$folder/forms_exported.wasm" "$tree/wax/" "$language/$1.wax"
}
# The Lean modules, one folder of them: the forms, the kernel's own functions, and the emitted wasm, whose semantics is
# WasmPi's (notes/language-proof.md "What is reused"), built beside this tree's data, or in a cloud box's
# toolchain (notes/cloud-toolchain.md)
LEAN_JOBS=3  # modules Lean reads at once: at most one large one (7 GB) beside two others (2.6 GB each)
large=()  # the modules that queue one behind another: those that compute long, and each that reads a program's emitted wasm whole; a test names its own
alone=()  # the modules that take so much memory that nothing is built beside them; a test names its own
wasmpi="$tree/data/lean/wasmpi/.lake/build/lib/lean"
[ -d "$wasmpi" ] || wasmpi=/opt/wax-toolchain/wasmpi
wasm_checked=$([ -f "$wasmpi/WasmPi/Execution/Modules.olean" ] && echo yes)
# the rest of a test speaks of emitted wasm: without its semantics it ends here, red
wasm_needed() { [ "$wasm_checked" ] || { check "the theorems about the emitted wasm" "NOT CHECKED: no built WasmPi at $wasmpi" "checked"; exit "$failures"; }; }
modules="$folder/modules"
mkdir -p "$modules"
cp "$language"/{host,forms,forms_apart,unset,forms_meet,keys}.lean "$modules/"
{ echo 'import Lean'; cat "$language/names.lean"; } >"$modules/names.lean"
{ echo 'import names'; cat "$language/words.lean"; } >"$modules/words.lean"
# a program's exported forms as the module <program>_forms, or of the name given
forms_module() {
	forms_exported "$1" >"$folder/$1.forms.lean" || exit 1
	{ echo 'import forms'; cat "$folder/$1.forms.lean"; } >"$modules/${2:-$1_forms}.lean"
}
# a program's emitted module, <program>.mod.wasm; the kernel files it uses are the ones beside the compiler, so the types module and
# the program share one copy of them, as in the export. The copy stands in a wax folder where the program does in the tree's, so its
# classes have one number in both (wax/core/stage.wax class_tag)
module_emitted() {
	local place="$modules/wax/proofs/language"
	mkdir -p "$place" "$modules/wax/types"; : >"$modules/wax/types/rules.wax"
	sed "s|\"\.\./\.\./|\"$(dirname "$wax")/wax-seed/|" "$language/$1.wax" >"$place/$1.wax"
	"$wax" build --wasm --whole-library "$place/$1.wax" >"$modules/$1.said" 2>&1 && mv "$place/$1.mod.wasm" "$modules/"
}
# the program that program_read.lean reads whole: its forms as terms_forms, its emitted module as program.mod.wasm, its
# functions read by modules program_part_<n>, one after the other
PROGRAM_STRETCHES=8  # READ_IN_PARTS over PARTS_AT_ONCE (wasm/checks.lean); one too few and program_read finds a part missing
program_read() {
	local at part
	forms_module "$1" terms_forms
	[ "$wasm_checked" ] || return 0
	module_emitted "$1" && mv "$modules/$1.mod.wasm" "$modules/program.mod.wasm" || return 1
	cp "$language/wasm/program_code.lean" "$modules/"
	large+=(program_code)
	for ((at = 0; at < PROGRAM_STRETCHES; at++)); do
		part=program_part_$at
		large+=("$part")
		printf '%s\n' 'import program_code' 'namespace Language.Wasm' 'variable [Hosted]' "compiled_parts program_compiles : module.program at $at" 'end Language.Wasm' >"$modules/$part.lean"
	done
	printf 'import %s\n' "${large[@]}" | /usr/bin/grep program_part_ >"$modules/program_parts.lean"
}
# every module of the folder built after those it imports; what Lean says of one is in <module>.said
modules_built() (
	cd "$modules" || exit 1
	local module imported in_order before=
	# each module after one it imports
	for module in *.lean; do
		for imported in $(sed -nE 's/^(public )?import //p' "$module"); do
			[ ! -f "$imported.lean" ] || echo "$imported ${module%.lean}"
		done
	done >imports
	in_order=$(tsort imports | /usr/bin/grep -xF "$(printf '%s\n' "${large[@]}")")  # the large ones as they import each other
	{
		echo "all: $(printf '%s ' *.lean | sed 's/\.lean /.olean /g')"
		printf '%%.olean: %%.lean\n\t@LEAN_PATH="%s:." lean -R . -o $@ $< >$*.said 2>&1\n' "$wasmpi"
		sed -E 's/(.*) (.*)/\2.olean: \1.olean/' imports
		for module in $in_order; do
			[ -z "$before" ] || echo "$module.olean: | $before.olean"
			before=$module
		done
	} >Makefile
	made() {
		for module in $(/usr/bin/grep -xF "$(printf '%s\n' "${alone[@]}")" <<<"$in_order"); do  # in that order, so none is built as what another waits for
			make --keep-going --jobs "$1" $(sed -nE "s/^$module\.olean: (\| )?//p" Makefile); make "$module.olean"
		done
		make --keep-going --jobs "$1" all
	} >>"$folder/make.said" 2>&1
	made "$LEAN_JOBS" || made 1  # a module that found too little memory beside another is taken alone
)
# what Lean says of these modules' theorems: the axioms each rests on, or its errors
theorems_said() {
	local module
	for module; do
		[ -f "$modules/$module.said" ] || { echo "$module is not checked: one before it failed"; continue; }
		[ -f "$modules/$module.lean" ] || { cat "$modules/$module.said"; continue; }
		/usr/bin/grep "rests on\|error" "$modules/$module.said"
	done
}
