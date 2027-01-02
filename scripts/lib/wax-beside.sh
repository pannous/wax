# scripts/lib/wax-beside.sh: what a compiled wax compiler reads beside itself, from wax/: the types module, the Node it
# includes, the kernel, the extensions' rule files; and from the tree's root the standard library, where `use name` finds a module (sourced by
# test/wax/compile.sh and scripts/refresh-seed.sh, which copy and publish them)
source "$(dirname "${BASH_SOURCE[0]}")/wax-host.sh"
source "$(dirname "${BASH_SOURCE[0]}")/platform.sh"
source "$(dirname "${BASH_SOURCE[0]}")/slots.sh"
# this file by its real path, sourced again by functions that run after the caller changed folder
WAX_BESIDE_SCRIPT=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/wax-beside.sh
# the tree these scripts are of, whose sources the tools are compiled from, whatever folder they are to verify
WAX_SCRIPTS_TREE=${WAX_BESIDE_SCRIPT%/scripts/lib/wax-beside.sh}
# the GC heap a compile of wax or of a tool runs in, the default's, given whatever native wax is on PATH: the most a
# 32-bit heap holds (wax/extensions/native/run.wax heap_mb)
WAX_COMPILE_HEAP=(--heap-mb "$WASMTIME_HEAP_MB")
# the warm state a built compiler embeds (wax/compiler.wax WARM_STATE), written from the sources before each build
WAX_WARM=wax/warm.packed
# the library compiled once a built compiler holds (wax/compiler.wax LIBRARY), written before each build
WAX_LIBRARY_MODULE=wax/types.wasm
# everything in wax/ but what the compiled compiler holds, its own source and its warm state, and the modules compiled
# there and their machine code (its library, and the copy a compiler run from source writes beside itself): a new folder there goes along
# the compiler's own source in wax/, which a build copies into the folder it builds in (test/wax/compile.sh)
WAX_SOURCE=(core compiler.wax)
WAX_COMPILED=("${WAX_SOURCE[@]}" "${WAX_WARM##*/}")
WAX_BESIDE=($(cd "$(dirname "${BASH_SOURCE[0]}")/../../wax" && ls | grep -vxF "${WAX_COMPILED[@]/#/-e}" | grep -vE '\.c?wasm$'))
# the folders of source a seed holds beside its compiler, whose certificates scripts/certify.sh signs, by their path in
# the seed, in one list the native driver reads too (wax/certificates/sources): the library, at a tree's root, and the
# types module's laws and their proofs, in its wax/ (wiki/law.md)
WAX_CERTIFIED_FOLDERS=($(<"$(dirname "${BASH_SOURCE[0]}")/../../wax/certificates/sources"))
WAX_LIBRARY=${WAX_CERTIFIED_FOLDERS[0]}
# the source a compiler's folder holds beside the compiler from a tree's root, the rest coming from wax/ (WAX_BESIDE)
WAX_SOURCES=("$WAX_LIBRARY")
# a line stating a law, a proof or an axiom: a library file holding one is read by `wax verify` only, never compiled alone
WAX_LAW_LINE='^[[:space:]]*(law|theorem|axiom|proof)[[:space:]]'
# wax_library_laws <folder>: the library files there stating laws, the proof vocabulary and each module's laws and proofs
wax_library_laws() { (cd "$1" && grep -rlE "$WAX_LAW_LINE" "$WAX_LIBRARY" --include='*.wax' | LC_ALL=C sort); }
# the files of wax/ and the library a compiler build reads, by their endings, and how many hex digits of their hash name
# the compiler built (wax_compiler_key)
WAX_BUILD_INPUTS=(-name '*.wax' -o -name '*.warp' -o -name '*.c' -o -name '*.h' -o -name '*.sh' -o -name '*.awk')
WAX_KEY_DIGITS=16
WAX_BUILD_HELPERS=(test/wax/compile.sh test/native/checks.sh scripts/lib/wax-beside.sh scripts/lib/wax-host.sh scripts/lib/platform.sh scripts/lib/slots.sh scripts/job-slot.sh scripts/guarded.sh wax/certificates/{sources,allowed_signers})
# the library module `wax verify`'s trials use (prove/laws.wax TRIALS_USE), which the proofs read with the files stating
# laws; a red check of one that test/reds.txt does not know refuses the seed, any other library red is a check line only
WAX_LIBRARY_TRIALS=laws.wax
# the test whose check lines the library's are, by the name test/reds.txt gives it
WAX_LIBRARY_TEST=wax/test_library.sh
# the tools the native wax runs beside its compiler, each a program of wax/ compiled once wherever a seed folder is made:
# its module's name there, then its source (`wax verify`, wax/extensions/native/driver.wax)
WAX_TOOLS=(verify.wasm:wax/prove/verify.wax check.wasm:wax/prove/check.wax usage.wasm:wax/extensions/usage/usage.wax fix.wasm:wax/extensions/usage/fix.wax parse.wasm:wax/extensions/reading/parse.wax fetch.wasm:wax/extensions/packages/fetch.wax)
# the lock file beside a compiler that its tools build under, so runs at once wait for one build, never each make their own
WAX_TOOLS_LOCK=.tools.lock
# the ending of the file beside a compiler that holds a tool's failed compile, its error: the runs after it fail at once
# with that error instead of each compiling it again; a new compiler folder tries anew
WAX_TOOL_FAILED=.failed
# the library module a compiler writes beside itself, named by its hash, which the tools link (extensions/wasm/library.wax)
WAX_LIBRARY_LINKED='types-*.wasm'
# a seed folder's parts, by name: the compiler, what it reads beside itself, the tools, the second kernel of `wax proof` (its machine code *.cwasm is none)
WAX_PARTS=(wax.wasm "${WAX_BESIDE[@]}" "${WAX_SOURCES[@]}" "${WAX_TOOLS[@]%%:*}" second)
# the types module's certificates, their signature and the declarations kept beside them (typed_cache.wax), written
# into the installed seed's folder by scripts/certify.sh and published with the seed (scripts/refresh-seed.sh); a tree holds only the key that signs them
# (wax/certificates/allowed_signers), and a seed folder without them verifies by searching
WAX_CERTIFIED=(types/types.certs types/types.certs.sig types/types.certs.declarations)
# wax_certified_parts <seed folder or tree>: the certificate files it holds, by their path in a seed: the types module's
# and the modules' own, <module>.certs in each certified folder, signed together by lib/library.certs.sig (scripts/certify.sh)
WAX_LIBRARY_SIGNATURE=$WAX_LIBRARY/library.certs.sig
wax_certified_parts() {
	{ (cd "$1" && ls "${WAX_CERTIFIED[@]}" "$WAX_LIBRARY_SIGNATURE" 2>/dev/null); wax_modules_certified "$1"; } | LC_ALL=C sort
}
# wax_modules_certified <seed folder or tree>: the modules' certificate files, by their path in a seed, in the order
# their signature covers them, the one the native driver lists (driver.wax LIBRARY_CERTIFIED)
wax_modules_certified() {
	local folder
	for folder in "${WAX_CERTIFIED_FOLDERS[@]}"; do (cd "$(wax_part_at "$1" "$folder")/.." 2>/dev/null && find "$folder" -name '*.certs'); done | LC_ALL=C sort
}
# wax_part_at <seed folder or tree> <path in a seed>: where it is there, a tree holding in wax/ what a seed holds at its root
wax_part_at() { if [[ -e $1/$2 || ! -e $1/wax/$2 ]]; then echo "$1/$2"; else echo "$1/wax/$2"; fi; }
# wax_certified_copied <seed folder> <folder>: the certificates the seed folder has, copied into the other one, each
# put in place by a move, so a link standing there is replaced, never written through; one of a set whose signature
# the seed folder has, but which it no longer has itself, goes, said, as that signature fails with it there
wax_certified_copied() {
	local part
	for part in $(wax_certified_parts "$2"); do [[ -f $(wax_part_at "$1" "$part") || ! -f $1/$(wax_certified_signature "$part") ]] || { echo "certificates: $2/$part is no longer certified: removed" >&2; rm -f "$2/$part"; }; done
	for part in $(wax_certified_parts "$1"); do mkdir -p "$(dirname "$2/$part")" && cp "$(wax_part_at "$1" "$part")" "$2/$part.new" && mv -f "$2/$part.new" "$2/$part" || return 1; done
}
# wax_certified_signature <part>: the signature covering a certificate file's set, the library's or the types module's
wax_certified_signature() { if [[ $1 != types/* ]]; then echo "$WAX_LIBRARY_SIGNATURE"; else echo "${WAX_CERTIFIED[1]}"; fi; }
# wax_certified_digest <seed folder>: its certificates hashed, so what carries them is built again when they change
wax_certified_digest() { (cd "$1" && cat $(wax_certified_parts .) </dev/null) | shasum | cut -c1-$WAX_KEY_DIGITS; }
# wax_linked <folder>: the C compiler's arguments that link the native wax with wasmtime's library in <folder>/lib, which
# it finds beside itself wherever it moves (macOS names the executable's folder @executable_path, Linux $ORIGIN;
# Windows has no such path: it finds the DLL beside the executable or on the PATH, and loads it only for the functions
# imported from it, so all are, as the native wax finds each by name)
wax_linked() {
	case $(uname -s) in
		Darwin) WAX_LINKED=(-L"$1/lib" -lwarp_wasmtime -Wl,-rpath,@executable_path/lib) ;;
		MINGW* | MSYS*) WAX_LINKED=(-L"$1/lib" -Wl,--whole-archive -lwarp_wasmtime -Wl,--no-whole-archive) ;;
		# (its functions are found by name, so a gcc that links as needed, as Ubuntu's does, would leave the library out)
		*) WAX_LINKED=(-L"$1/lib" -Wl,--no-as-needed -lwarp_wasmtime -Wl,-rpath,'$ORIGIN/lib') ;;
	esac
}
# wax_seed_found: the seed the native wax on PATH starts from, wax.wasm in the wax-seed/ beside it (scripts/refresh-seed.sh)
wax_seed_found() { echo "$(dirname "$(readlink -f "$(command -v wax)")")/wax-seed/wax.wasm"; }
# wax_compiler_key <tree> <seed>: the name of the compiler the seed builds from the tree, the first digits of the hash of
# all the build reads: the seed, the build's steps (test/wax/compile.sh and this file) and the sources of wax/ and the
# library, in the bytes' order, so a compiler built on one system is the one another finds (scripts/compiler-build.sh)
wax_compiler_key() {
	perl -MDigest::SHA -MCwd=abs_path -MFile::Spec -MFile::Basename=dirname -e '
		use strict; use warnings;
		$SIG{__WARN__} = sub { die @_ };
		my ($tree, $seed, $digits, $runtime, $count) = splice @ARGV, 0, 5;
		my @patterns = grep /^\*/, splice @ARGV, 0, $count;
		my $suffix = join "|", map { quotemeta substr($_, 1) } @patterns;
		$runtime = quotemeta $runtime;
		$runtime =~ s/\\\*/.*/g;
		$seed = File::Spec->rel2abs($seed);
		my $seed_folder = dirname($seed);
		my %files = ("seed/wax.wasm" => $seed);
		opendir my $directory, $seed_folder or die "wax_compiler_key: $seed_folder: $!\n";
		for my $name (readdir $directory) {
			$files{"seed/$name"} = "$seed_folder/$name" if $name =~ /^$runtime$/;
		}
		closedir $directory or die "wax_compiler_key: $seed_folder: $!\n";
		chdir $tree or die "wax_compiler_key: $tree: $!\n";
		my $visit;
		$visit = sub {
			my ($path, $ancestors) = @_;
			if (!-d $path) { $files{"tree/$path"} = $path if $path =~ /(?:$suffix)$/; return }
			my $real = abs_path($path);
			defined $real && -r $path && -x $path or die "wax_compiler_key: cannot read directory $path\n";
			!$ancestors->{$real} or die "wax_compiler_key: directory cycle at $path\n";
			local $ancestors->{$real} = 1;
			opendir my $entries, $path or die "wax_compiler_key: $path: $!\n";
			my @names = sort grep { $_ ne "." && $_ ne ".." } readdir $entries;
			closedir $entries or die "wax_compiler_key: $path: $!\n";
			$visit->("$path/$_", $ancestors) for @names;
		};
		for my $input (@ARGV) {
			if (-d $input) { $visit->($input, {}) } else { $files{"tree/$input"} = $input }
		}
		my $manifest = Digest::SHA->new(256);
		for my $name (sort keys %files) {
			my $file = $files{$name};
			-f $file && -r $file or die "wax_compiler_key: cannot read file $file\n";
			open my $bytes, "<:raw", $file or die "wax_compiler_key: $file: $!\n";
			my $digest = Digest::SHA->new(256)->addfile($bytes)->digest;
			close $bytes or die "wax_compiler_key: $file: $!\n";
			$manifest->add(pack("N", length $name), $name, $digest);
		}
		print substr($manifest->hexdigest, 0, $digits), "\n";
	' "$1" "$2" "$WAX_KEY_DIGITS" "$WAX_LIBRARY_LINKED" "${#WAX_BUILD_INPUTS[@]}" "${WAX_BUILD_INPUTS[@]}" wax "${WAX_SOURCES[@]}" "${WAX_BUILD_HELPERS[@]}"
}
# wax_tools_built <tree> <compiler>: each tool not yet beside that compiler compiled by it, by the native wax on PATH,
# in its folder, so the tool links the library module by its name beside it and the folder can move; each put in place
# whole, so two runs building at once never read half a tool. Each tool compiles under a lock of its own, so runs
# asking at once build different tools side by side: a run first takes each tool no one builds, then waits for the
# rest. A lock is taken inside a job slot (in place in a run that holds one), so its holder's compile runs in that slot:
# a run holding a slot never waits on a lock whose holder waits for a slot
wax_tools_built() {
	local kind lock tool status
	for kind in TRY_LOCK QUEUE_LOCK; do
		lock="$kind[@]"
		for tool in "${WAX_TOOLS[@]}"; do
			[ -f "$(dirname "$2")/${tool%%:*}" ] && continue
			"$JOB_SLOT" "${!lock}" "$(dirname "$2")/$WAX_TOOLS_LOCK.${tool%%:*}" bash -c 'source "$0" && wax_tool_compiled "$@"' "$WAX_BESIDE_SCRIPT" "$@" "$tool"
			status=$?
			[ $status = 0 ] || [ $kind = TRY_LOCK -a $status = "$LOCK_HELD_ELSEWHERE" ] || return 1
		done
	done
	"$WAX_SCRIPTS_TREE/scripts/second-kernel.sh" "$(dirname "$2")"
}
# wax_tool_compiled <tree> <compiler> <tool>: the tool compiled beside the compiler, unless a run before put it there or
# failed to: a failed compile leaves its error beside the compiler, which the runs after it print and fail with. It links no
# ready library module, so the `wax verify` that ships is the one test_checker_proof.sh proves, whenever the library was made ready
wax_tool_compiled() {
	local tool=$3 tree module=${3%%:*} building=${3%%.wasm:*}.$$.wasm folder failed errors
	tree=$(cd "$1" && pwd -P) || return 1
	folder=$(dirname "$2")
	failed=$folder/$module$WAX_TOOL_FAILED errors=$folder/$building$WAX_TOOL_FAILED
	[ -f "$folder/$module" ] && return 0
	[ -f "$failed" ] && { cat "$failed" >&2; return 1; }
	if (cd "$folder" && wax_ran "${WAX_COMPILE_HEAP[@]}" "${2##*/}" --whole-library "$tree/${tool#*:}" "$building" 2>"$errors" && mv -f "$building" "$module"); then
		cat "$errors" >&2
		rm -f "$errors"
		return 0
	fi
	rm -f "$folder/$building"
	echo "wax-beside: ${tool#*:} did not compile beside $2 (kept in $failed: the runs after this one fail at once)" >> "$errors"
	mv -f "$errors" "$failed"
	cat "$failed" >&2
	return 1
}
# wax_seed_linked <seed> <folder>: the seed linked into the folder as its wax.wasm, its machine code beside it, so run
# from there it reads the library and anything its warm state lacks in that folder, the tree's copy, never the seed
# folder, which holds no source; prints the link's path
wax_seed_linked() {
	local code
	ln -sf "$1" "$2/wax.wasm" || return 1
	for code in "$(dirname "$1")"/wax-*.cwasm; do [ ! -e "$code" ] || ln -sf "$code" "$2/"; done
	echo "$(cd "$2" && pwd)/wax.wasm"
}
# wax_library_compiled <compiler>: each module of the library beside the compiler compiled once by it, by its full path,
# beside its source (`use name` finds name.wasm, core/analyze/declarations.wax MODULE_ENDINGS), a check line each:
# `✓ <module> compiles alone`, or ✗ with its error. An example (examples/) is no module; lib's unported warp files
# compile in no wax, and the proof vocabulary is verified instead (wax_library_verified). The modules compile side by
# side, as many at once as the slot's memory holds (slot_compiles), their lines in the order of their paths
wax_library_compiled() {
	local folder
	folder=$(cd "$(dirname "$1")" && pwd -P)
	export -f library_module_compiled library_checked
	(cd "$folder" && wax_library_modules | tr '\n' '\0' |
		xargs -0 -n 1 -P "$(slot_compiles)" bash -c 'library_module_compiled "$0" "$1"' "${1##*/}") | LC_ALL=C sort -k 2,2
}
# wax_library_modules: the library's modules below the current folder, examples and the files stating laws aside
wax_library_modules() { find "$WAX_LIBRARY" -name '*.wax' -not -path '*/examples/*' | LC_ALL=C sort | LC_ALL=C comm -23 - <(wax_library_laws .); }
# wax_library_ready <compiler>: each library module beside the compiler made ready beside its source, those it uses first
# (wax/extensions/wasm/modules.wax sources_ready), so a program using it compiles none of it again; one
# that is not is said, and the function fails
wax_library_ready() {
	local folder module WAX_MADE_READY=" " WAX_NOT_READY=" "
	folder=$(cd "$(dirname "$1")" && pwd -P)
	for module in $(cd "$folder" && wax_library_modules); do module_made_ready "$folder/${1##*/}" "$folder/$module" " " || true; done
	echo "wax-beside: $(wc -w <<<"$WAX_MADE_READY" | tr -d ' ') library modules made ready"
	[ "$WAX_NOT_READY" = " " ]
}
# module_made_ready <compiler> <module> <the modules waiting for it>: one module made ready once, after each the compiler says it uses
module_made_ready() {
	local said used ready=${2%.wax}.wasm
	[[ $WAX_MADE_READY != *" $2 "* ]] || return 0
	[[ $WAX_NOT_READY != *" $2 "* ]] || return 1
	rm -f "$ready"
	until said=$(wax "$1" --ready "$2" "$ready" 2>&1); do
		used=$(sed -n 's/.* is not made ready before \(.*\), which it uses.*/\1/p' <<<"$said" | head -1)
		if [ -z "$used" ] || [[ $3$2\  == *" $used "* ]] || ! module_made_ready "$1" "$used" "$3$2 "; then
			echo "wax-beside: $2 is not made ready: $(grep -v '^hint: ' <<<"$said" | head -1)" >&2
			WAX_NOT_READY="$WAX_NOT_READY$2 "
			return 1
		fi
	done
	WAX_MADE_READY="$WAX_MADE_READY$2 "
}
# library_module_compiled <compiler> <module>: one module compiled alone by the compiler of the folder it runs in, its
# check line
library_module_compiled() {
	local error
	error=$(wax "$1" "$PWD/$2" "$PWD/${2%.wax}.wasm" 2>&1 >/dev/null)
	library_checked $? "$2 compiles alone" "$(echo "$error" | head -1)"
}
# wax_tools_beside <native wax>: the tools `wax verify` reads, present beside that wax's compiler before it
# runs one. A build of them may hold their locks (compile.sh tools_built) in the compiler's seed folder, the parent of
# bin/; this waits for that build and copies them, with the library module they link, beside this wax. A wax whose seed is the only one builds them there.
# A path that is no wax is left alone, so a missing verifier still reports itself
wax_tools_beside() {
	local beside seed module
	beside=$(dirname "$1")/wax-seed
	seed=$(dirname "$(dirname "$1")")/wax-seed
	if [ -f "$seed/wax.wasm" ] && [ ! "$seed/wax.wasm" -ef "$beside/wax.wasm" ]; then
		wax_tools_built "$WAX_SCRIPTS_TREE" "$seed/wax.wasm" || return 1
		mkdir -p "$beside"
		for module in "${WAX_TOOLS[@]%%:*}" $(cd "$seed" && echo $WAX_LIBRARY_LINKED); do
			[ -f "$seed/$module" ] || { echo "wax-beside: no $module in $seed" >&2; return 1; }
			cmp -s "$seed/$module" "$beside/$module" || { cp "$seed/$module" "$beside/$module.$$" && mv -f "$beside/$module.$$" "$beside/$module"; } || return 1
		done
		"$WAX_SCRIPTS_TREE/scripts/second-kernel.sh" "$beside"
	elif [ -f "$beside/wax.wasm" ]; then
		wax_tools_built "$WAX_SCRIPTS_TREE" "$beside/wax.wasm" || return 1
	fi
}
# wax_library_verified <native wax> <tree>: each library file stating laws, the proof vocabulary and each module's laws
# and proofs, verified by that wax as `wax verify` reads a program's `use logic`, a check line each: ✗ with the first
# refusal it names; a verdict, an Axiom or an Untested law, is no refusal. The tools are waited for first, so a fresh
# compiler folder verifies when their build holds the lock, never before the module exists
wax_library_verified() {
	local module refusal output status fatal=0
	wax_tools_beside "$1" || return 1
	for module in $(wax_library_laws "$2"); do
		status=0
		output=$("$1" verify "$2/$module" 2>&1) || status=$?
		refusal=$(printf '%s\n' "$output" | grep -m1 -E "$module line [0-9]+:[0-9]+: ")
		if [ "$status" != 0 ] && { [ "$status" != 1 ] || [ -z "$refusal" ]; }; then
			refusal="verifier exited $status: $output"
			fatal=1
			printf '%s\n' "$refusal" >&2
		fi
		[ -z "$refusal" ]
		library_checked $? "$module verifies" "$refusal"
	done
	return "$fatal"
}
# library_checked <status> <check> <error>: one check line, as test/wax/run.sh reads them
library_checked() { [ "$1" = 0 ] && echo "✓ $2" || echo "✗ $2: got ${3:0:300}"; }
# wax_library_refused <tree>: of the check lines read, each red one of a module the proofs read (WAX_LIBRARY_TRIALS and
# wax_library_laws)
# that the tree's test/reds.txt does not know, named; status 1 when there is one
wax_library_refused() {
	local line check module refused=""
	while IFS= read -r line; do
		check=${line#✗ } && check=${check%%: got *} && module=${check%% *}
		# grep -q stops reading at its match, which under pipefail turns a pipe's status into its writer's broken pipe
		[[ $line == ✗* ]] && grep -qxF "$module" <(echo "$WAX_LIBRARY/$WAX_LIBRARY_TRIALS"; wax_library_laws "$1") || continue
		grep -qxF "$WAX_LIBRARY_TEST: $check" <(sed 's/^\[[^]]*\] //' "$1/test/reds.txt") || refused="$refused $check;"
	done
	echo "$refused"
	[ -z "$refused" ]
}
# wax_beside_copied <tree> <folder>: all of it copied from the tree into the folder
wax_beside_copied() {
	(cd "$1/wax" && cp -R "${WAX_BESIDE[@]}" "$2/") && (cd "$1" && cp -R "${WAX_SOURCES[@]}" "$2/") && wax_site_copied "$1" "$2"
}
# wax_site_copied <tree> <folder>: the page scripts a built site runs on, its C library and the browser's own modules, copied into the
# folder's lib/site, where lib/site/command.wax finds them
WAX_SITE_SCRIPTS=(site.js site-worker.js task-worker.js task-workers.js coi-serviceworker.js dev.js markup.js markup-transitions.js markup-forms.js canvas.js js-members.js host.js 'host-*.js' kept-database.js values.js wasi.js driver.js components.js imports.js std.js)
wax_site_copied() { (cd "$1/web/playground" && cp ${WAX_SITE_SCRIPTS[@]} "$2/$WAX_LIBRARY/site/" && mkdir -p "$2/$WAX_LIBRARY/site/"{native,lib} && cp native/*.wax "$2/$WAX_LIBRARY/site/native/" && cp lib/libc.wasm "$2/$WAX_LIBRARY/site/lib/"); }
# wax_beside_mirrored <tree> <folder>: the folder holds exactly that beside its compiler, wax.wasm, the machine code
# *.cwasm and the used modules kept *.shaped (refresh-seed's to remove): copied, whatever the tree no longer has removed, one line naming it
wax_beside_mirrored() {
	local kept=" ${WAX_PARTS[*]} " entry removed="" synced
	for entry in "$2"/*; do
		case "$kept" in *" ${entry##*/} "*) continue ;; esac
		case "${entry##*/}" in *.cwasm | *.shaped) continue ;; esac
		rm -rf "$entry" && removed="$removed ${entry##*/}"
	done
	synced=$(cd "$1/wax" && rsync -a --delete -i "${WAX_BESIDE[@]}" "$2/" && cd .. && rsync -a --delete -i --exclude "/$WAX_LIBRARY/site/*.js" --exclude "/$WAX_LIBRARY/site/native" --exclude "/$WAX_LIBRARY/site/lib" "${WAX_SOURCES[@]}" "$2/") && wax_site_copied "$1" "$2" || return 1
	removed="$removed $(echo "$synced" | sed -n 's/^\*deleting *//p' | tr '\n' ' ')"
	[ -z "${removed// /}" ] || echo "wax-beside: removed from $2:${removed% }"
}

# One stage of wax's bootstrap (test/wax/compile.sh and scripts/refresh-seed.sh): a compiler building wax's compiler
# from the source in a wax folder, which holds compiler.wax, core/ and types/, and beside them what the compiler built
# holds. A file in the wax folder, named as written there, relative where the folder is the current one ("."), so two
# builds of one source are the same bytes wherever they ran
wax_file() { if [ "$1" = . ]; then echo "$2"; else echo "$1/$2"; fi; }
# wax_stage_prepared <compiler> <seed> <wax folder>: what the compiler built holds, written beside its source first:
# the warm state, written by its full path so the state's paths are marked as the wax folder's (extensions/warm.wax
# marked), and once, by the first compiler built from the tree, the library: compiled by it beside itself from the types
# module there, on the paths its build reads. A later compiler holds that library already and keeps it, as its own
# words would be declared twice; the seed writes neither (it may write older ones) and its compiler holds none
wax_stage_prepared() {
	local folder library own warm
	folder=$(dirname "$1") library=$(wax_file "$3" "${WAX_LIBRARY_MODULE##*/}") warm=$(wax_file "$3" "${WAX_WARM##*/}")
	own=$(wax_file "$folder" "${WAX_LIBRARY_MODULE##*/}")
	[ "$1" != "$2" ] || { : >"$library" && : >"$warm"; return; }
	if [ ! -s "$library" ]; then wax_ran "$1" --sources "$(wax_file "$folder" types/types.wax)" "$own" && { [ "$own" -ef "$library" ] || cp "$own" "$library"; } || return 1; fi
	wax_ran "$(cd "$folder" && pwd -P)/${1##*/}" --sources warm "$warm" "$(wax_build_mark "$3")"
}
# wax_build_mark <wax folder>: the hash of the sources a compiler is built from, by which a module it made ready is known
wax_build_mark() { (cd "$1" && find . -name '*.wax' -type f | LC_ALL=C sort | tr '\n' '\0' | xargs -0 cat | shasum -a 256 | cut -c "1-$WAX_KEY_DIGITS"); }
# wax_stage_compiled <compiler> <seed> <wax folder> <output>: wax's compiler compiled from the folder's source, which a
# compiler built from the tree reads as sources, built fast, its ints wrapping i64s (wiki/fast.md), and the seed as a program
wax_stage_compiled() {
	local sources=(--sources --fast)
	[ "$1" != "$2" ] || sources=()
	wax_ran "$1" ${sources[@]+"${sources[@]}"} "$(wax_file "$3" compiler.wax)" "$4"
}
# wax_staged_checked <wax> <tree> <scratch>: a native wax checked as it will be used, run in the scratch folder: an
# expression, a program using the host's files, and the tree's test_hello with the seed beside it (wax-seed/ in its
# folder); prints what failed (scripts/refresh-seed.sh, scripts/install.sh)
wax_staged_checked() {
	local wax=$1 tree=$2 scratch=$3 files
	printf 'use os\nuse file\npath = temp_file()\nappend_file(path, "kept")\nprint read(path)\ndelete_file(path)\n' >"$scratch/files.wax"
	[ "$(cd "$scratch" && "$wax" '1+1' 2>&1)" = 2 ] || { echo "fails to run 1+1"; return 1; }
	files=$(cd "$scratch" && "$wax" files.wax 2>&1)
	[ "$(echo "$files" | head -1)" = kept ] || { echo "runs no program using files ($(echo "$files" | tail -1 | cut -c1-200))"; return 1; }
	PATH="$(dirname "$wax"):$PATH" bash "$tree/test/wax/test_hello.sh" >"$scratch/hello.log" 2>&1 && ! grep -q '✗' "$scratch/hello.log" || { echo "fails test_hello: $(grep -m1 '✗' "$scratch/hello.log")"; return 1; }
}
