# the helper of the tests that check wax's own proofs in Lean (source it, with `proof` naming the run's folder): the forms a
# program exports, the Lean modules of one folder, built after what they import, and what Lean says of them
source "$(dirname "${BASH_SOURCE[0]}")/compile.sh"
language="$tree/wax/proofs/language"
command -v lean >/dev/null || { skipped "the theorems about wax's own source" "no lean on PATH"; exit "$failures"; }
folder="$data/$proof.$$"
mkdir -p "$folder"
ln -s "$tree/lib" "$folder/lib"  # a module that reads programs finds the library's folder beside itself
wax=$(tools_built) || exit 1

# the program's own forms, as the emitter takes them, written as Lean's Program (wax/prove/forms_exported.wax)
forms_exported() {
	local seed_folder="$(dirname "$wax")/wax-seed"
	[ -f "$folder/forms_exported.wasm" ] || (cd "$seed_folder" && "$wax" --heap-mb 4096 wax.wasm "$tree/wax/prove/forms_exported.wax" "$folder/forms_exported.wasm") >&2 || return 1
	"$wax" --heap-mb 4096 "$folder/forms_exported.wasm" "$tree/wax/" "$language/$1.wax" "${@:2}"
}
# The Lean modules, one folder of them: the forms, the kernel's own functions, and the emitted wasm, whose semantics is
# WasmPi's (notes/language-proof.md "What is reused"), built beside this tree's data, or in a cloud box's
# toolchain (notes/cloud-toolchain.md)
DEEP='set_option maxRecDepth 1000000'  # a list of all the tool's functions is as deep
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
cp "$language"/{host,forms,forms_apart,unset,forms_meet,keys,silent}.lean "$modules/"
{ echo 'import Lean'; cat "$language/names.lean"; } >"$modules/names.lean"
{ echo 'import names'; cat "$language/words.lean"; } >"$modules/words.lean"
# a program's exported forms as the module <program>_forms, or of the name given; where it has many functions these stand in modules
# <name>_0, <name>_1 … before it, for Lean takes 9 GB for the tool's 15000 at once
FORMS_AT_ONCE=4000
forms_module() {
	local module=${2:-$1_forms} said
	said="$folder/$module.said"
	forms_exported "$1" >"$said" 2>"$said.wrong" && forms_divided "$said" "$modules/$module" 2>>"$said.wrong" && return
	check "the forms of $1 are exported" "$(head -n 5 "$said.wrong"; tail -c 300 "$said")" ""
	exit "$failures"
}
forms_divided() {
	awk -v name="$2" -v most=$FORMS_AT_ONCE -v all="$(/usr/bin/grep -ac '^def exported_f[0-9]' "$1")" '
		BEGIN { short = name; sub(/.*\//, "", short); for (part = 0; all > most && part * most < all; part++) { print "import " short "_" part >(name ".lean") } print "import forms" >(name ".lean") }
		/^def exported_f[0-9]/ { file = all > most ? name "_" int((count++) / most) ".lean" : name ".lean"; if (all > most && !(file in begun)) { begun[file]; print "import forms\n" head >file } print >file; next }
		{ if (!count) head = head $0 "\n"; print >(name ".lean") }
		END { for (file in begun) print "end Language.Forms" >file }' "$1"
}
# a program's functions as Lean's definitions (`wax verify --lean`)
functions_exported() { "$wax" verify --lean "$folder/$1.export.lean" "$language/$1.wax" >"$folder/$1.export.said" 2>&1 || { cat "$folder/$1.export.said" >&2; return 1; }; }
# a program's emitted module, <program>.mod.wasm; the kernel files it uses are the ones beside the compiler, so the types module and
# the program share one copy of them, as in the export. The copy stands in a wax folder where the program does in the tree's, so its
# classes have one number in both (wax/core/stage.wax class_tag)
module_emitted() {
	local place="$modules/wax/proofs/language"
	mkdir -p "$place" "$modules/wax/types"; : >"$modules/wax/types/rules.wax"
	sed "s|\"\.\./\.\./|\"$(dirname "$wax")/wax-seed/|" "$language/$1.wax" >"$place/$1.wax"
	"$wax" build --wasm --whole-library "$place/$1.wax" >"$modules/$1.said" 2>&1 && mv "$place/$1.mod.wasm" "$modules/"
}
# a module's functions read in so many parts by modules <name>_part_<n>, one after the other, and <name>_parts importing them all: what
# <name>_code has looked up of the theorem named, for this side of the module
READ_AT_ONCE=4  # the modules that share the parts; each reads its own one after the other, in the room of one
parts_read() {
	local name=$1 theorem=$2 side=$3 parts=$4 at part
	large+=("${name}_code")
	for ((at = 0; at < READ_AT_ONCE; at++)); do
		part=${name}_part_$at
		large+=("$part")
		printf '%s\n' "import ${name}_code" 'namespace Language.Wasm' 'variable [Hosted]' "$DEEP" "compiled_parts $theorem : $side at $at by $READ_AT_ONCE of $parts" 'end Language.Wasm' >"$modules/$part.lean"
	done
	printf 'import %s\n' "${large[@]}" | /usr/bin/grep "${name}_part_" >"$modules/${name}_parts.lean"
}
# the program that program_read.lean reads whole: its forms as terms_forms, its emitted module as program.mod.wasm
program_read() {
	forms_module "$1" terms_forms
	[ "$wasm_checked" ] || return 0
	module_emitted "$1" && mv "$modules/$1.mod.wasm" "$modules/program.mod.wasm" || return 1
	cp "$language/wasm/program_code.lean" "$modules/"
	parts_read program program_compiles module.program 32  # as program_read.lean says
}
# the tool `wax verify` as it is shipped beside the compiler, joined with the types module it imports and read against terms_forms,
# with the tags its own program gives the cases and classes; in so many parts as the theorem says that joins them
shipped_read() {
	local shipped="$(dirname "$wax")/wax-seed" library
	[ -f "$shipped/verify.wasm" ] || "$wax" verify "$language/squares.wax" >"$folder/verify.said" 2>&1  # the tool is compiled at its first run
	library=$(cd "$shipped" && ls types-*.wasm) && cp "$shipped/verify.wasm" "$shipped/$library" "$modules/" || return 1
	forms_exported ../../prove/verify "$shipped/$library" >"$folder/verify.forms.lean" || return 1
	{ printf '%s\n' 'import forms' 'set_option maxRecDepth 100000' 'namespace Shipped' 'open Language.Forms'; /usr/bin/grep -E '^def exported_(cases|classes) ' "$folder/verify.forms.lean"; echo 'end Shipped'; } >"$modules/shipped_tags.lean"
	printf '%s\n' 'import decoded' 'import terms_forms' 'import shipped_tags' 'namespace Language.Wasm' 'open Language.Forms' 'variable [Hosted]' "$DEEP" \
		"compiled_functions shipped \"verify.wasm\" with \"$library\" of Shipped" 'compiled_looked shipped_compiles : shipped.program' 'compiled_looked shipped_runtime_compiles : shipped.runtime' 'end Language.Wasm' >"$modules/shipped_code.lean"
	parts_read shipped shipped_compiles shipped.program "$1"
}
# The functions that may come to an operation without a meaning: the library's makers of texts, which write into a text's own bytes, and what
# shows terms in messages and values as texts. No theorem says of one of these that it was proven.
WITHOUT_MEANING="# (text) -> int
arguments_shown (Term, Showing) -> text
big_text (int) -> text
byte_text (int) -> text
bytes_copied (text, int, int, text, int) -> ø
character_offset (text, int) -> int
contains (text, text) -> bool
continuation_byte (int) -> text
copied_into (text, int, text) -> int
digits (Magnitude) -> text
encoded (int) -> text
equal (text, text) -> bool
equal_shown (Term, Showing) -> text?
equal_side (Term, Showing) -> text
find (text, text) -> position
find (text, text, int) -> position
free_shown (int, Showing) -> text
int_shown (Term) -> text?
invisibles_escaped (text) -> text
is_no_word_byte (int) -> bool
join (list<text>, text) -> text
joined (text, text) -> text
key_word (text) -> text
negated_digits (int) -> text
notation_escaped (text) -> text
one_text (text, text) -> bool
operand_shown (Term, Showing) -> text
operator_shown (Term, Showing) -> text?
padded_limb (int) -> text
replace (text, text, text) -> text
set_text_byte (text, int, int) -> ø
show (Account) -> text
show (Expression) -> text
show (Shape) -> text
show (Tally) -> text
show (Tree) -> text
show (list<int>) -> text
show (text) -> text
show(any) (any) -> text
shown (Term, Environment?, list<Hypothesis>) -> text
shown_by (Checker, Term) -> text
shown_in (Term, Showing) -> text
side_shown (Term, Showing) -> text
text (Account) -> text
text (Expression) -> text
text (Shape) -> text
text (Tally) -> text
text (Tree) -> text
text (codepoint) -> text
text(any) (any) -> text
text_made (int) -> text
trial (Environment) -> ø
λ (fn λ, codepoint) -> text
λ (fn λ<Showing>, Term) -> text"
# <program> [its forms' module]: which of its functions come to such an operation is asked of Lean
meanings_asked() { sed "s/^import terms_forms$/import ${2:-$1_forms}/" "$language/meanings_reached.lean" >"$modules/$1_meanings.lean"; }
# those of these programs' functions that are none of the list: a theorem about their finished runs says nothing
without_meaning() {
	local program
	for program; do
		if [ -f "$modules/${program}_meanings.olean" ]; then /usr/bin/grep -vxF "$WITHOUT_MEANING" "$modules/${program}_meanings.said" | sed "s/^/$program: /"; else echo "$program: not asked"; fi
	done
}
# the shared modules those of the folder stand on, read against this program's own forms
shared_modules() {
	local added=yes module shared
	while [ "$added" ]; do
		added=
		for module in $(sed -nE 's/^import //p' "$modules"/*.lean | sort -u); do
			for shared in kernel wasm tool; do
				[ -f "$modules/$module.lean" ] || [ ! -f "$language/$shared/$module.lean" ] || { cp "$language/$shared/$module.lean" "$modules/"; added=yes; }
			done
		done
	done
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
			make --keep-going --jobs "$1" $(sed -nE "s/^$module\.olean: (\| )?//p" Makefile); make "$module.olean" || return  # those after it wait for it, and each would build it again
		done
		make --keep-going --jobs "$1" all
	} >>"$folder/make.said" 2>&1
	made "$LEAN_JOBS" || /usr/bin/grep -q "error" ./*.said || made 1  # a module that found too little memory beside another is taken alone
	for module in *.said; do
		[ ! -f "${module%.said}.lean" ] || [ -f "${module%.said}.olean" ] || /usr/bin/grep -q "error" "$module" || echo "error: Lean was stopped here before it said anything" >>"$module"
	done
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
