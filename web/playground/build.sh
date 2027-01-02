#!/bin/bash
# Builds web/playground: the self-hosted compiler for the browser (warp.wasm with the lib/ it compiles with, copied from
# the installed warp beside warp into wax-lib/, driver.js runs it), samples.js (samples/<chapter>/*.wax for
# the example menu), keywords.js (the editor's hard and soft keywords) and version.js (the commit built, shown in the ⋯
# menu). Serve the repository root and open the page:
#   web/playground/build.sh && python3 -m http.server 8000   →   http://localhost:8000/web/playground/
# Usage: build.sh [--compiler <module>] [compiler|served|site <site>]   (all when omitted)
#   compiler  → wax-lib/: the installed lib/ (its warp.wasm, runtime.wasm, modules/ and sources), no machine code
#   site <site> → collects the built page into a fresh <site> folder, as deployed (pages.yml, scripts/browser-dry-run.sh)
#   served → the repository's served-files.js alone, for a wax-lib/ linked in from elsewhere (after-push.sh)
set -euo pipefail

page="$(cd "$(dirname "$0")" && pwd)"
repository="$(cd "$page/../.." && pwd)"
# lib/uniscript.wax's C library as WebAssembly, from its releases (github.com/pannous/uniscript)
UNISCRIPT_RELEASE=v1.0.11
UNISCRIPT_SHA256=2395bfb26581d5f52f3812989ac100259d8e82911477d0ceab9818c78eafb5a1
# wax's compiler: this checkout's, built from its source by the tests' helper (test/wax/compile.sh), or --compiler
# <module>; the sources and the types module it reads are beside it, and so are the seed's compiler, wax.wasm there, and
# the parser, which the programs of lib/code.wax ask, and the verifier of the programs' laws (law-worker.js)
PAGE_TOOLS='parse|verify'
COMPILER_GIVEN=()
if [ "${1:-}" = --compiler ]; then
	[ -f "$2" ] || { echo "error: no compiler $2 (build.sh --compiler <module>)" >&2; exit 1; }
	COMPILER_GIVEN=("$1" "$2"); shift 2
fi
COMPILER=$(set +u --; source "$repository/test/wax/compile.sh" "${COMPILER_GIVEN[@]}" >/dev/null &&
	WAX_TOOLS=($(printf '%s\n' "${WAX_TOOLS[@]}" | grep -E "^($PAGE_TOOLS)\.wasm:")) && wax_tools_built "$tree" "$compiler" >&2 && echo "$compiler")
INSTALLED_LIBRARY=$(dirname "$COMPILER")
# the sources a compiler bakes in (scripts/compiler-inputs.sh: core/ and extensions/ but not core/native/, the native
# warp's own, and lib/'s modules): one built from a commit where they differ ships its lag to the page
COMPILER_SOURCES=(core extensions ':(exclude)core/native' 'lib/*.warp')
# what the browser cannot use of it: wasmtime's machine code, native libraries, kept values, stale compilers
NOT_FOR_THE_BROWSER=(--exclude='*.cwasm' --exclude='*.cwasm.key' --exclude='*.dylib' --exclude='*.so' --exclude='*.kept'
	--exclude='*.stale' --exclude='*.inputs' --exclude='warp-self.wasm*' --exclude='data/'
	--exclude='wax[0-9].wasm' --exclude='/bin/' --exclude='/wax-seed/' --exclude=/{check,usage,fix}.wasm)
# what `build.sh site <folder>` collects from web/playground into the deployed site (pages.yml)
SITE_FILES=(playground.css playground.js deploy.js assistant.js completion.js shortcuts.js entities.tsv guide.js
	page-compiler.html guide.md guide-expert.md primer.md markup.js markup-transitions.js markup-forms.js canvas.js laws.js worker.js law-worker.js task-worker.js
	task-workers.js kept-database.js js-members.js coi-serviceworker.js host.js "host-*.js" values.js wasi.js driver.js components.js foreign_python.py python_capi.py
	imports.js stopping.js std.js examples.js first-compile compiled codemirror-wax-mode.js codemirror lib samples.js keywords.js
	keywords.txt assistant.json version.js candle.svg apple-touch-icon.png)
# the workers the deployed site serves as one file each, with the scripts they import (inline_worker_scripts)
INLINED_WORKERS=(worker.js law-worker.js task-worker.js)
# of the examples and samples: three took more than the memory of the slot the tests build the page in
COMPILES_AT_ONCE=$(source "$repository/scripts/lib/platform.sh" && slot_compiles)
COMPILE_HEAP_MB=3072 # of each: garbage fills the default 4096 whole, and two such compiles nearly the slot's memory cap
# the samples slow to compile, 4 to 9 s in a browser: those whose code uses one of these libraries come compiled too
SLOW_LIBRARIES='window|keys|mouse|shown_frames|frames|shaders|wgsl|gpu|draw|pga_draw|meshlets|forest'
DOMAIN=wax.pannous.com
# the folder of the deployed builds, each named by its time (collect_site), and what lies beside it at the site's root: the
# page itself, the version it compares its own with, the service worker of the whole site and the primer
BUILDS_FOLDER=builds
ROOT_FILES=(index.html version.js coi-serviceworker.js primer.md)
# the library sources a first compile reads, sent to the page in one file, wax-lib/sources.json (wasi.js preloadSources)
PRELOADED_SOURCES=('nodes.wax' 'kernel/*.wax' 'types/*.wax' 'sugar/*.wax' 'extensions/**/*.wax' 'lib/**/*.wax')
# the exports of warp.wasm the page calls (driver.js, values.js): the browser's copy keeps only these, and Binaryen drops
# what they never reach and the name section (1.35 → 1.26 MB gzipped); an export missing here fails the tour loudly
COMPILER_EXPORTS=(main memory given_compiled raised wax/uncaught)
# core/commands/commands.warp WASM_OPT's features: Binaryen's -all would add exact references Firefox refuses
WASM_OPT_FEATURES=(--enable-gc --enable-reference-types --enable-bulk-memory --enable-multivalue --enable-sign-ext
	--enable-nontrapping-float-to-int --enable-mutable-globals --enable-tail-call --enable-simd --enable-extended-const
	--enable-multimemory --enable-exception-handling)

cd "$repository"

# the modules a lib/ source's use lines name (core/parsing/parser.warp used_modules: `use x` leading a line)
used_modules() { [ -f "$1" ] && sed -nE 's/^(use|import|require) ([a-z_0-9]+)[[:space:]]*$/\2/p' "$1" | sort -u; }

# module_source <library> <module>: the module's source there, lib/<module>.warp, or a runtime module's root
# extensions/<module>/<module>.warp (core/passes/uses.warp module_folder), else nothing
module_source() { local found; for found in "$1/$2.warp" "$1/extensions/$2/$2.warp"; do [ -f "$found" ] && { echo "$found"; return; }; done; }

# built_of_changed <module> <seen>: whether lib/<module>.warp or one of the modules it uses, transitively, differs
# from the installed library's, the text its prebuilt image was built of
built_of_changed() {
	local name=$1 seen=$2 used source
	source=$(module_source "$repository/lib" "$name")
	# (a used library of no lib/ source, `use sqlite3`'s lib/native/sqlite3.warp, is not built in)
	[ -n "$source" ] || return 1
	cmp -s "$source" "$INSTALLED_LIBRARY/${source#$repository/lib/}" || return 0
	for used in $(used_modules "$source"); do
		[[ $seen == *" $used "* ]] && continue
		built_of_changed "$used" "$seen$name " && return 0
	done
	return 1
}

build_compiler() {
	rm -rf "$page/wax-lib"
	rsync -aL "${NOT_FOR_THE_BROWSER[@]}" "$INSTALLED_LIBRARY/" "$page/wax-lib/"
	cp "$COMPILER" "$page/wax-lib/wax.wasm"
	# the tree's library over it, so the page runs this checkout's lib/ before an install: a module whose source or
	# the source of a module it uses (transitively, as core/passes/library.warp built_of_texts) changed is compiled
	# from its source (its prebuilt modules/<name>.wasm dropped)
	rsync -aL "${NOT_FOR_THE_BROWSER[@]}" --exclude=compiler/ --exclude=modules/ --exclude="*.wasm" "$repository/lib/" "$page/wax-lib/lib/"
	# and the page's own window, GPU, sound and requests over the native ones, which call what a browser lacks
	rsync -a "$page/native/" "$page/wax-lib/lib/host/native/"
	local module name
	for module in "$page/wax-lib/modules/"*.wasm; do
		[ -f "$module" ] || continue
		name=$(basename "$module" .wasm)
		# (an image of no lib/ source, a module's .splice.wasm, the page never reads)
		[ -n "$(module_source "$repository/lib" "$name")" ] || { rm "$module"; continue; }
		built_of_changed "$name" " " || continue
		rm "$module"
		echo "lib/$name.warp or a module it uses changed: compiled from its source"
	done
	write_sources "$page/wax-lib"
	# the library's modules compiled once, so an edited program that uses them compiles its own code alone; one that is
	# not made ready is said and read from its source
	(set +u --; source "$repository/scripts/lib/wax-beside.sh" && wax_library_ready "$page/wax-lib/wax.wasm") || true
	slim_compiler "$page/wax-lib/wax.wasm"
	slim_compiler "$page/wax-lib/verify.wasm"
	uniscript_fetched
	echo "built $page/wax-lib from $COMPILER and lib/ ($(du -sh "$page/wax-lib" | cut -f1))"
}

# uniscript's library as the page has it, lib/uniscript.wasm (host-foreign.js packedLibraryImports): 10 MB, so fetched,
# never in git
uniscript_fetched() {
	local file="$page/lib/uniscript.wasm"
	uniscript_right() { [ "$(shasum -a 256 "$1" 2>/dev/null | cut -d' ' -f1)" = "$UNISCRIPT_SHA256" ]; }
	uniscript_right "$file" && return
	curl -fsSL "https://github.com/pannous/uniscript/releases/download/$UNISCRIPT_RELEASE/uniscript_c.wasm" -o "$file.new" && uniscript_right "$file.new" ||
		{ echo "error: no uniscript_c.wasm $UNISCRIPT_RELEASE of the hash UNISCRIPT_SHA256: use uniscript would fail in the page" >&2; exit 1; }
	mv "$file.new" "$file"
}

# the compiler's commit (warp.wasm.inputs) must have this checkout's COMPILER_SOURCES, else the page runs an older
# language than its lib/ (~30 samples failed on "no field coefficient"); WARP_LAGGING_COMPILER=1
# takes it anyway
refuse_lagging_compiler() {
	local commit
	commit=$(sed -n 's/.* commit=\([^ ]*\).*/\1/p' "$INSTALLED_LIBRARY/warp.wasm.inputs" 2>/dev/null || true)
	if [ -z "$commit" ]; then echo "warning: $INSTALLED_LIBRARY/warp.wasm.inputs names no commit: the compiler may lag lib/" >&2; return; fi
	git diff --quiet "$commit" -- "${COMPILER_SOURCES[@]}" 2>/dev/null && return
	[ "${WARP_LAGGING_COMPILER:-}" = 1 ] && { echo "warning: $INSTALLED_LIBRARY/warp.wasm lags this checkout (built from $commit), taken anyway" >&2; return; }
	echo "error: $INSTALLED_LIBRARY/warp.wasm was built from $commit, whose core/ or lib/ differs from this checkout's: the page would run its lag. scripts/rebuild.sh pure $repository builds this checkout's own, which build.sh takes (or WARP_LAGGING_COMPILER=1)" >&2
	exit 1
}

# the compiler with only the COMPILER_EXPORTS, without what they never reach and without names, its functions optimized
# (fewer locals each: a compile takes less of Safari's stack)
slim_compiler() {
	command -v wasm-opt >/dev/null || { echo "error: no wasm-opt (brew install binaryen): $1 would stay a fifth larger and overflow Safari's stack" >&2; exit 1; }
	python3 -c 'import sys
module, keep = sys.argv[1], set(sys.argv[2:])
data = open(module, "rb").read()
def number(at):
	value = shift = 0
	while True:
		byte = data[at]; at += 1; value |= (byte & 0x7f) << shift; shift += 7
		if byte < 0x80: return value, at
def encoded(value):
	out = bytearray()
	while True:
		byte, value = value & 0x7f, value >> 7
		out.append(byte | (0x80 if value else 0))
		if not value: return bytes(out)
EXPORT_SECTION = 7
out, at = bytearray(data[:8]), 8
while at < len(data):
	section, (size, body) = data[at], number(at + 1)
	if section == EXPORT_SECTION:
		count, entry = number(body)
		kept = []
		for _ in range(count):
			length, name = number(entry)
			_, after = number(name + length + 1)
			if data[name:name + length].decode() in keep: kept.append(data[entry:after])
			entry = after
		exports = encoded(len(kept)) + b"".join(kept)
		out += bytes([section]) + encoded(len(exports)) + exports
	else:
		out += data[at:body + size]
	at = body + size
open(module, "wb").write(out)' "$1" "${COMPILER_EXPORTS[@]}"
	wasm-opt "${WASM_OPT_FEATURES[@]}" --remove-unused-module-elements --strip-debug -O2 "$1" -o "$1"
}

# <lib>/sources.json: {name: text} of the PRELOADED_SOURCES, each byte for byte: newline="" keeps a lone \r, which
# Python's universal newlines made \n, and the packed sugar rules (112 of them) then unpacked wrong: every tour example
# trapped 'illegal cast'
write_sources() {
	(cd "$1" && python3 -c 'import glob, json, sys
names = sorted(name for pattern in sys.argv[1:] for name in glob.glob(pattern, recursive=True))
json.dump({name: open(name, encoding="utf-8", newline="").read() for name in names}, open("sources.json", "w"), ensure_ascii=False)' "${PRELOADED_SOURCES[@]}")
}

# served-files.js: the files the server has, so the compiler's module and header searches ask only for those that exist
# (host-files.js; a missing one is a red 404 in the console). Paths are relative to the served root
write_served_files() {
	python3 -c 'import json, sys
names = sorted(line for line in sys.stdin.read().split("\n") if line)
print("// made by build.sh: the files the server has (host-files.js isUnserved)\nconst SERVED_FILES = new Set(" + json.dumps(names) + ");")' > "$1"
	echo "built $1"
}

# the repository's files, as the dev server and test_in_browser.py serve them from the repository root
write_repository_served_files() {
	# plus the compiler's lib/, which git ignores
	{ git -c core.quotepath=off ls-files --cached --others --exclude-standard; linked_folder_files; find -L web/playground/wax-lib -type f -not -name .DS_Store 2>/dev/null || true; sample_files; find web/playground/lib -name '*.wasm'; find web/playground/compiled web/playground/first-compile -type f 2>/dev/null || true; } | write_served_files "$page/served-files.js"
}

# the files under each tracked link to a folder, by the link's path: lib/compiler -> ../core serves
# lib/compiler/parsing/lexer.warp, which lib/fix/fix.warp uses (git lists the link alone)
linked_folder_files() {
	local link
	git -c core.quotepath=off ls-files -s | awk '$1 == "120000" { print $4 }' | while IFS= read -r link; do
		[ ! -d "$link" ] || find -L "$link" -type f -not -name .DS_Store
	done
	return 0
}

# the samples' tracked files at their paths here: samples/ is a repository of its own, linked or cloned in
# and the tree meshes and textures in SAMPLE_ASSETS, which its git ignores (pages.yml fetches them); none
# where a checkout has no samples
SAMPLE_ASSETS=samples/graphics/ez_trees
sample_files() {
	[ -d samples ] || return 0
	{ git -C samples -c core.quotepath=off ls-files | sed 's|^|samples/|'; find "$SAMPLE_ASSETS" -type f -not -name .DS_Store; } | sort -u
}

# the repository's tracked files of these paths copied into <site> at their paths; the regular ones, not the links
shipped_tracked() {
	local site=$1
	shift
	git -c core.quotepath=off ls-files -- "$@" | shipped "$site"
}

# the files named on stdin, one a line, copied into <site> at their paths; the regular ones, not the links
shipped() {
	local file
	while IFS= read -r file; do
		[ -L "$file" ] || { mkdir -p "$1/$(dirname "$file")" && cp "$file" "$1/$file"; }
	done
}

# the deployed site from a built playground (pages.yml, scripts/browser-dry-run.sh): a fresh <site> folder
collect_site() {
	local site build own files part
	rm -rf "$1" && mkdir -p "$1" && site=$(cd "$1" && pwd)
	# the build's folder mirrors the repository, the page's files at web/playground/ (host-files.js FILE_ROOT)
	build=$BUILDS_FOLDER/$(sed -nE 's/.* built: "([^"]+)".*/\1/p' "$page/version.js" | tr -d ':-')
	own=$site/$build files=$build/web/playground
	mkdir -p "$site/$files"
	(cd "$page" && cp -r ${SITE_FILES[@]} "$site/$files/") # unquoted: host-*.js expands in the page folder
	(cd "$page" && cp "${ROOT_FILES[@]}" "$site/")
	# the language primer for agents at the conventional path (llmstxt.org)
	cp "$page/primer.md" "$site/llms.txt"
	# the compiler at its repository path (driver.js COMPILER_LIBRARY)
	cp -r "$page/wax-lib" "$site/$files/"
	# every host part the worker imports (host.js HOST_PART_FILES) is shipped, else no deploy
	for part in $(grep -o '"host-[a-z]*\.js"' "$page/host.js" | tr -d '"'); do
		[ -f "$site/$files/$part" ] || { echo "::error::$part missing from the site" >&2; exit 1; }
	done
	# the samples' neighbours at their repository paths, as natively: `play "tune.mp3"` beside samples/sound/play_mp3.wax
	# (tune.mp3 is our own half-second C-E-G, mozart.mp3 left for its unclear copyright), the files a sample reads, writes over or includes; the regular ones, not the links
	# (samples/tests, samples/wasm/shapes.wasm)
	sample_files | shipped "$own"
	# the files the tour's examples read, at their repository paths too: `use wasm "test/fixtures/…/rust_demo.wasm"`,
	# `import test/fixtures/wasm/zlib` (its .wasm and .warp), else the page's compile meets an unknown name
	for named in $(grep -oE '(test|lib|data)/[A-Za-z0-9_./-]+' "$page/examples.js" | sort -u); do
		shipped_tracked "$own" "$named" "$named.*"
	done
	echo "$DOMAIN" > "$site/CNAME"
	# a page kept from before each build had its folder asks the root for its scripts: it is asked anew, once
	echo 'if (!sessionStorage.getItem("wax gone build")) { sessionStorage.setItem("wax gone build", "root"); location.reload(); }' > "$site/playground.js"
	# the files the site serves, so the compiler asks only for those (host-files.js): no 404 in the console
	(cd "$own" && find . -type f | sed 's|^\./||') | write_served_files "$site/$files/served-files.js"
	inline_worker_scripts "$site/$files"
	files_of_build "$site" "$files"
	echo "collected $site"
}

# the site's workers hold the scripts they import: importScripts asks for one file after the other, a round trip each,
# which was most of the wait for the first answer
inline_worker_scripts() {
	(cd "$1" && python3 -c 'import re, sys
text = lambda file: open(file, encoding="utf-8").read()
parts = re.search(r"^const HOST_PART_FILES = \[(.*)\]", text("host.js"), re.M)[1]
def imported(line):
	files = re.findall(r"\"([\w-]+\.js)\"", line[0].replace("HOST_PART_FILES", parts))
	return "\n".join(f"// {file}\n{text(file)}" for file in files)
for worker in sys.argv[1:]:
	whole = re.sub(r"^importScripts\(.*\);$", imported, text(worker), flags=re.M)
	open(worker, "w", encoding="utf-8").write(whole)' "${INLINED_WORKERS[@]}")
}

# the site's page names its files in the folder of its build, `builds/20261231T004500Z/web/playground/playground.js`
files_of_build() {
	SITE="$1" FOLDER="$2" perl -pi -e 's{((?:src|href)=")([^":?#]+)"}{-f "$ENV{SITE}/$ENV{FOLDER}/$2" ? "$1$ENV{FOLDER}/$2\"" : $&}ge' "$1/index.html"
}

case "${1:-all}" in
	served) write_repository_served_files; exit ;;
	site) collect_site "$2"; exit ;;
	compiler) build_compiler ;;
	all) build_compiler ;;
	*) echo "usage: $0 [compiler|served|site <site>]" >&2; exit 2 ;;
esac

# the compiled modules of test/fixtures/compiled (samples/wasm/import_compiled.wax links shapes.wasm, a link to it),
# compiled by the page's wax.wasm on the native wax
for fixture in test/fixtures/compiled/*.wax; do
	[ -f "$fixture" ] || continue
	wax "$COMPILER" "$fixture" "${fixture%.wax}.wasm" || echo "warning: no ${fixture%.wax}.wasm: the samples and tests importing it fail in the page" >&2
done

# a folder per guide chapter (notes/samples.md); golf/ and wit/ hold no menu samples, native/ only natively built ones,
# todo/<chapter>/ the ones that do not work
python3 - "$page/samples.js" $(ls samples/*/*.wax | grep -v '^samples/\(golf\|wit\|native\)/') <<'PYTHON'
import collections, glob, json, os, re, sys
# a sample a browser cannot run says so on a line of its own, `# host: native: <why>` (or none), and stays out of the
# menu (test_in_browser.py HOST_LINE)
NOT_IN_PAGE = re.compile(r"^# host: (native|none)\b", re.M)
# the authors' working notes stay in the source but not on the page: a comment holding TODO or DONE (or a `# todo`) is
# left out, the whole line when it is a comment, else from its `#` or `//` on; a comment line that starts with the
# marker opens a note block, which runs on through the comment lines after it, up to a blank line or code
WORK_NOTE = re.compile(r"(?:^|\s)(?:#|//)(?:(?!\s#|\s//).)*?(?:\b(?:TODO|DONE)\b|(?:(?<=#)|(?<=//))\s*todo\b).*$")
NOTE_BLOCK = re.compile(r"^\s*(?:#|//)\s*(?:TODO|DONE|todo)\b")
COMMENT_LINE = re.compile(r"^\s*(?:#|//)")
# and our card and decision keys, ``: a reader gets the rule, never our bookkeeping
KEY_ASIDE = re.compile(r"\s*\((?:card|decision)s? [a-z0-9]+(?:-[a-z0-9]+)+[^)]*\)")
def shown(source):
	if not any(WORK_NOTE.search(line) or KEY_ASIDE.search(line) for line in source.splitlines()): return source
	kept, in_block = [], False
	for line in map(lambda line: KEY_ASIDE.sub("", line), source.splitlines()):
		in_block = bool(NOTE_BLOCK.match(line)) or (in_block and bool(COMMENT_LINE.match(line)))
		if in_block: continue
		note = WORK_NOTE.search(line)
		before = line[:note.start()].rstrip() if note else line
		if before or not note: kept.append(before)
	return "\n".join(kept) + "\n"
files = collections.defaultdict(list)
for path in sys.argv[2:]: files[os.path.splitext(os.path.basename(path))[0]].append(path)
# the menu and the address (#fizzbuzz) name a sample by its file name: one name, one file
twins = {name: paths for name, paths in files.items() if len(paths) > 1}
if twins: sys.exit(f"samples sharing a name: {twins}")
names = {name: paths[0] for name, paths in sorted(files.items()) if not NOT_IN_PAGE.search(open(paths[0], encoding="utf-8").read())}
samples = {name: shown(open(path, encoding="utf-8").read()) for name, path in names.items()}
with open(sys.argv[1], "w", encoding="utf-8") as script:
	script.write("// made by build.sh from samples/<chapter>/*.wax\nconst SAMPLES = " + json.dumps(samples, ensure_ascii=False, indent="\t") + ";\n")
	script.write("// each sample's file, which its runs name their neighbours beside (playground.js programFile)\n")
	script.write("const SAMPLE_FILES = " + json.dumps(names, indent="\t") + ";\n")
	# a sample's <name>.args beside it, one argument a line, as `use os; args` gives them natively in the tests
	# (tests/common arguments_beside) and scripts/samples.sh, by its file: a song visualizer plays its first seconds
	# only, a golf sample gets its inputs though the menu leaves it out
	arguments = {sample: open(file, encoding="utf-8").read().splitlines() for file in sorted(glob.glob("samples/*/*.args")) for sample in glob.glob(file[:-len(".args")] + ".wa*p")}
	script.write("const SAMPLE_ARGUMENTS = " + json.dumps(arguments, ensure_ascii=False) + ";\n")
PYTHON
echo "built $page/samples.js"

# the editor colors the keywords of P165 (keywords.py)
python3 web/playground/keywords.py "$page/keywords.js"
echo "built $page/keywords.js and keywords.txt"
# the uniscript entities completion.js lists after \: and <:
cp lib/entities.tsv "$page/entities.tsv"

# compiled/: the tour's examples and the samples of SLOW_LIBRARIES compiled, each named by the hash of its file and code,
# and first-compile, the default one's, which a first visit answers with (driver.js takeCompile); one the compiler
# refuses is left to the page. A sample compiles as the menu shows it, among its neighbours: in a copy of samples/
rm -rf "$page/compiled" && mkdir -p "$page/compiled/tree.copy"
sample_files | grep -v "^$SAMPLE_ASSETS/" | shipped "$page/compiled/tree.copy"
node - "$page" "$SLOW_LIBRARIES" <<'JAVASCRIPT'
const { mkdirSync, readFileSync, writeFileSync } = require("node:fs"), { createHash } = require("node:crypto"), [, , page, slowLibraries] = process.argv;
const text = file => readFileSync(`${page}/${file}`, "utf8"), value = (file, name) => text(file).match(new RegExp(`^const ${name} = "(.*?)"`, "m"))[1];
const [examples, samples, files] = eval(`${text("samples.js")}; ${text("examples.js")}; [EXAMPLES, SAMPLES, SAMPLE_FILES]`);
const slow = new RegExp(`^use (${slowLibraries})\\b`, "m");
function toCompile(code, file, root, first) {
	const folder = `${page}/compiled/${createHash("sha256").update(`${file}\n${code}`).digest("hex")}.made`;
	mkdirSync(folder, { recursive: true });
	writeFileSync(`${root ?? folder}/${file}`, code);
	writeFileSync(`${folder}/file`, file);
	writeFileSync(`${folder}/root`, root ?? folder);
	if (first) writeFileSync(`${folder}/first`, "");
}
for (const [name, { code }] of Object.entries(examples)) toCompile(code, value("driver.js", "TYPED_FILE"), undefined, name === value("playground.js", "DEFAULT_EXAMPLE"));
for (const [name, code] of Object.entries(samples)) if (slow.test(code) && !(name in examples)) toCompile(code, files[name], `${page}/compiled/tree.copy`);
JAVASCRIPT
example_compiled() {
	local file=$(cat "$1/file")
	cd "$(cat "$1/root")"
	wax --heap-mb "$COMPILE_HEAP_MB" "$page/wax-lib/wax.wasm" "$file" "$1/program.wasm" 2>"$1/said" >&2 || { echo "left to the page: $file: $(head -n 2 "$file" | tr '\n' ' '): $(head -n 1 "$1/said")" >&2; return 0; }
	python3 -c 'import json, sys
file, said = sys.argv[1], open(sys.argv[2], encoding="utf-8").read()
print(json.dumps({"code": open(file, encoding="utf-8", newline="").read(), "file": file, "said": [[said, 2]] if said else []}, ensure_ascii=False))' "$file" "$1/said" >"$1/head"
	cat "$1/head" "$1/program.wasm" >"${1%.made}"
	[ ! -f "$1/first" ] || cp "${1%.made}" "$page/first-compile"
}
export -f example_compiled && export page COMPILE_HEAP_MB
printf '%s\0' "$page"/compiled/*.made | xargs -0 -n 1 -P "$COMPILES_AT_ONCE" bash -c 'example_compiled "$0"'
rm -r "$page"/compiled/*.made "$page/compiled/tree.copy"
echo "built $page/compiled ($(ls "$page/compiled" | wc -l | tr -d ' ') programs, $(du -sh "$page/compiled" | cut -f1)) and first-compile"
write_repository_served_files

# the ⋯ menu names the commit the page was built from and when, so a deployed page tells which version it is
# (cards version-commit, g_oMw8)
echo "// made by build.sh: the commit built
const PLAYGROUND_VERSION = { commit: \"$(git rev-parse HEAD)\", date: \"$(git log -1 --format=%cs)\", built: \"$(date -u +%Y-%m-%dT%H:%M:%SZ)\" };" > "$page/version.js"
echo "built $page/version.js"
