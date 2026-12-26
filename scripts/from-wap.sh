#!/usr/bin/env bash
# scripts/from-wap.sh: Wax made of wap, run again after each landing there. It takes what wap, its samples and its wiki
# track on their origin's main branch (as those folders last fetched it: they are only read), gives files, folders and
# text the new name, puts the result in place of what the run before made, and commits it as "update from wap <sha8>".
# What only Wax has (WAX_ONLY) stays. No renamed file is edited by hand: what comes out wrong is mended here.
# With --branch, an unfinished branch of wap comes over as a branch here of the same name: the commit it left main at
# and its tip are renamed alike, and what lies between them is put on Wax's main as one commit. Where main has changed
# the same lines, the branch holds both with conflict marks, the files are named, and the exit is 1.
# usage: scripts/from-wap.sh [--no-commit] <wap folder> <wax folder>
#        scripts/from-wap.sh --branch [samples:|wiki:]<branch of origin> <wap folder> <wax folder>
set -euo pipefail

# files only Wax has, by their path here; the run leaves them alone, and wap's file of the same new name stays out
WAX_ONLY=(
	scripts/from-wap.sh
	notes/from-wap.md                    # what still stands under the old name, and why
	wax-seed.lock                        # Wax's own seed
	.github/workflows/suite.yml          # the full suite in the cloud
	.github/workflows/wiki.yml           # wiki/ shown as the GitHub wiki
	wiki/certificate.md
	wiki/README.md                       # a link to README.md
	LICENSE
	LICENSE-EXCEPTION.md                 # programs built with Wax are free of it
	CONTRIBUTING.md
	wax/certificates/allowed_signers     # the key Wax's certificates are signed with
	web/playground/candle.svg            # the icon, and the pictures drawn from it
	web/playground/apple-touch-icon.png
	probes/reset/                        # the modules test_modules.wax runs
	editors/                             # Sublime Text's package
)
# each repository: its folder in wap, its main branch, the folder it becomes here
REPOSITORIES=(".:origin/main:." "samples:origin/main:samples" "wiki:origin/master:wiki")
# what stays behind, by the old paths: work folders, warp's old files, the task of the move, the action cloning samples,
# strays of the wiki
LEFT_BEHIND='^(data|probes|OLD|notes/OLD|\.github/actions/samples)/|^notes/wax-move\.md$|^wiki/(test\.wasm|git_commit\.sh|wasp_wiki\.sublime-project)$|\.warp(\.bak)?$|\.log$'
# names that say warp but are wap's own programs, in use: they come along under Wax's ending
WAP_PROGRAMS='scripts/wap-(census|size)\.warp'
# a file whose name ends in a quote is a stray of a shell mishap: left behind, said
STRAY="[\"']\$"

commit=1 branch=
case ${1-} in
	--no-commit) commit=; shift ;;
	--branch) branch=${2-}; shift 2 ;;
esac
[ $# = 2 ] || { sed -n '2,/^set /p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 2; }
wap=$(cd "$1" && pwd) wax=$(cd "$2" && pwd)
[ "$wap" != "$wax" ] || { echo "from-wap: wap and Wax are the same folder" >&2; exit 2; }
[ -e "$wax/.git" ] || git -C "$wax" init -q -b main
# a worktree's own git folder, where its .git is a file
git_folder=$(git -C "$wax" rev-parse --absolute-git-dir)
[ -z "$commit$branch" ] || [ -n "$branch" ] || [ -z "$(git -C "$wax" diff --name-only HEAD 2>/dev/null)" ] || { echo "from-wap: $wax has uncommitted changes; commit them first" >&2; exit 1; }

work=$(mktemp -d "$git_folder/from-wap.XXXXXX")
trap 'rm -rf "$work"' EXIT

# unpacked <folder in wap> <commit> <staging folder>: what the commit tracks
unpacked() { mkdir -p "$3" && git -C "$wap/$1" archive "$2" | tar -xf - -C "$3"; }
# mended <staging folder> <strict: 1 or "">: what stays behind removed, the rest given the new name; strict: a text a
# mend looks for and does not find stops the run, else (an older commit's text) it is said
mended() {
	left_behind "$1"
	named_anew "$1" "$2"
	# the line endings the commit hook gives Markdown, given before the comparison, so a run changing nothing commits nothing
	! command -v md-line-breaks >/dev/null || find "$1" -name '*.md' -type f -exec md-line-breaks {} + >/dev/null
}
left_behind() {
	(cd "$1" && find . \( -type f -o -type l \) | sed 's|^\./||' | LC_ALL=C sort) | while IFS= read -r file; do
		if [[ $file =~ $STRAY ]]; then echo "from-wap: stray left behind: $file" >&2; rm "$1/$file"
		elif [[ $file =~ $LEFT_BEHIND && ! $file =~ ^$WAP_PROGRAMS$ ]]; then rm "$1/$file"; fi
	done
	find "$1" -mindepth 1 -type d -empty -delete
}
# the new name in every path and text of the folder; a file holding a zero byte is no text: said when it names wap
named_anew() { perl -CS -Mutf8 -MFile::Find -e '
	use strict; use warnings; use Encode;
	my ($root, $strict) = @ARGV;
	sub unmended { $strict ? die @_ : warn @_ }
	# wap as a word, or a part of a name between _ - . / digits and capitals (wap1, WAP_SEED, WapValues); a letter before
	# it makes another word (swap), but for an escape in a text (\nwap) and a C definition (-DWAP_SEED)
	my $starts = qr/(?:(?<![A-Za-z])|(?<=\\[nrt]))/;
	sub renamed {
		local $_ = shift;
		s/$starts wap (?![a-z])/wax/gx;
		s/(?:$starts|(?<=-D)) WAP (?![A-Z])/WAX/gx;
		s/(?<![A-Z]) Wap (?![a-z])/Wax/gx;
		s/\bWaps\b/Wax\x{27}s/g;
		return $_;
	}
	# addresses that exist under the old name only, kept until the new one works (notes/from-wap.md lists them)
	my @kept = ("https://wap.pannous.com", "pannous/tap/wap", "pannous/wap-packages", "[wap-packages]");
	my $kept = join "|", map quotemeta, @kept;
	sub text_renamed {
		my ($path, $text) = @_;
		# wap programs with an old ending
		$text =~ s/\bwap-(census|size)\.warp\b/wap-$1.wap/g;
		# the samples and the wiki are folders of this repository
		$text =~ s{github\.com/pannous/samples/blob/main/}{github.com/pannous/wap/blob/main/samples/}g;
		$text =~ s{github\.com/pannous/samples\b(?!\.git)}{github.com/pannous/wap/tree/main/samples}g;
		$text =~ s{github\.com/pannous/wap/wiki/([\w.-]*\w)}{github.com/pannous/wap/blob/main/wiki/$1.md}g;
		$text =~ s{github\.com/pannous/wap/wiki\b}{github.com/pannous/wap/tree/main/wiki}g;
		# the candle is the icon
		$text =~ s/\x{1F300} ?(?=Wap\b)/\x{1F56F} /g;
		if ($path eq "README.md") {
			$text =~ s{^# 𖣲 Wap *$}{# <img src="web/playground/candle.svg" alt="" height="40"> Wap  }m or unmended "from-wap: README.md has no title line to put the candle in\n";
			$text =~ s{the runtime `crates/wap-runtime`, which goes into every program built with wap, under the \[MIT license\]\(crates/wap-runtime/LICENSE\)}{what goes into every program built with wap, the folders `lib/`, `wap/types/` and `wap/extensions/native/`, with [an exception](LICENSE-EXCEPTION.md)} or unmended "from-wap: README.md names no crates/wap-runtime\n";
			$text =~ s/^\*\*WebAssembly Programming language\*\* *\n//m;   # Wax is a plain name
		}
		$text =~ s/𖣲 (?=Wap\b)//g if $path eq "wiki/Home.md";
		if ($path eq "web/playground/index.html") {
			$text =~ s{<!-- inline, so no favicon.ico request fails in the console -->}{<!-- named, so no favicon.ico request fails in the console -->};
			$text =~ s{<link rel="icon" href="data:image/svg[^\n]*">}{<link rel="icon" type="image/svg+xml" href="candle.svg">} or unmended "from-wap: index.html has no page icon to replace\n";
			$text =~ s{the same \x{1F300} as a picture}{the same candle as a picture};
			$text =~ s{<h1>\x{1F300}}{<h1><img src="candle.svg" alt="" class="candle">} or unmended "from-wap: index.html has no title icon to replace\n";
		}
		if ($path eq "web/playground/build.sh") {
			$text =~ s{\bapple-touch-icon\.png\b}{candle.svg apple-touch-icon.png} or unmended "from-wap: build.sh ships no icon\n";
			$text =~ s{^DOMAIN=wap\.}{DOMAIN=wax.}m;
		}
		if ($path eq "web/playground/playground.css") { $text .= "h1 .candle { height: 1.1em; vertical-align: -0.15em; }\n" }
		if ($path =~ m{^\.github/workflows/}) {
			# samples/ comes with the checkout; the new page has an address of its own
			$text =~ s{^ *- uses: \./\.github/actions/samples\n}{}mg;
			$text =~ s{\.github/actions/samples/\*\*}{samples/**}g;
			$text =~ s{https://wap\.pannous\.com}{https://wax.pannous.com}g;
		}
		$text =~ s{^# wap.s GitHub wiki.*\nwiki/\n}{}m if $path eq ".gitignore";   # the wiki is a folder here
		return join "", map { /^(?:$kept)$/ ? $_ : renamed($_) } split /($kept)/, $text;
	}
	# what a file says of this one machine, said in general or read from the machine'\''s own file (scripts/lib/platform.sh)
	my $samples_cloned = [qr{ The samples, a repository of their own that test/wap/test_samples\.sh compiles and runs, go into the checkout: `\[ -d samples \] \|\| git clone [^`]*`; if the clone fails, go on without them(?:, and[^`]*`[^`]*`)?\.}, " The samples are in the checkout."];
	my %general = (
		"scripts/lib/platform.sh" => [
			[qq{if [ "\$(uname)" = Darwin ]; then slot_store=\${WARP_COMPILER_STORE:-/Volumes/Build/compilers}\n},
				qq{# what is so on this machine only, set in its own file, where there is one: MACHINE_SLOT_STORE, the folder of the job\n# slots; MACHINE_BUILD_VOLUME, the volume of the trees and the compilers they share; MACHINE_LANDING_TREES=(…)\nMACHINE_FILE=\$HOME/.config/wap/machine.sh\n[ ! -f "\$MACHINE_FILE" ] || source "\$MACHINE_FILE"\nif [ -n "\${MACHINE_SLOT_STORE:-}" ]; then slot_store=\${WARP_COMPILER_STORE:-\$MACHINE_SLOT_STORE}\n}],
			[qr{^INTEGRATION_TREES=\(.*\)$}m, q{INTEGRATION_TREES=(${MACHINE_LANDING_TREES[@]+"${MACHINE_LANDING_TREES[@]}"})}],
			[q{for tree in "${INTEGRATION_TREES[@]}"}, q{for tree in ${INTEGRATION_TREES[@]+"${INTEGRATION_TREES[@]}"}}],
			["WAP_STORE_VOLUME=/Volumes/Worktrees\n", "WAP_STORE_VOLUME=\${MACHINE_BUILD_VOLUME:-}\n"],
			# Its own folder, and at least one job on a machine of two cores, as the runner of a private repository is
			[q{$HOME/.cache/warp/compilers}, q{$HOME/.cache/wap/compilers}],
			["else echo \$(( \$(getconf _NPROCESSORS_ONLN) - FREE_CORES )); fi", "else job_cores; fi"],
			["FREE_CORES=2\n", qq{FREE_CORES=2\n# the cores jobs may take: all but FREE_CORES, at least one; 0 where their number cannot be read\njob_cores() { local cores=\$(getconf _NPROCESSORS_ONLN); echo \$(( cores > FREE_CORES ? cores - FREE_CORES : cores > 0 )); }\n}],
			[q{local by_cores=$(( $(getconf _NPROCESSORS_ONLN) - FREE_CORES )) by_memory}, q{local by_cores=$(job_cores) by_memory}],
			[q{[ "$(uname)" = Darwin ] || return 1}, q{[ "$(uname)" = Darwin ] && [ -n "$WAP_STORE_VOLUME" ] || return 1}],
		],
		"scripts/install.sh" => [
			[q{INSTALLED=$HOME/dev/bin/wap}, q{INSTALLED=$(command -v wap) || { echo "install: no native wap on PATH to replace" >&2; exit 2; }}],
			[q{MAIN_CHECKOUT=$HOME/dev/angles/wap}, q{MAIN_CHECKOUT=$(git -C "$(dirname "$0")" worktree list --porcelain | sed -n "1s/^worktree //p")}],
			["TREE=/Volumes/Worktrees/wap-install\nSTATE=\$MAIN_CHECKOUT/data/install\n", "STATE=\$MAIN_CHECKOUT/data/install\nTREE=\$STATE/tree\n"],
		],
		"scripts/branches.sh" => [
			["# trees that are never removed: the shared checkout and cowtree\x{27}s donor\n", "# the tree that is never removed: the shared checkout\n"],
			[q{ /Volumes/Worktrees/wap)}, ")"],
		],
		"scripts/vitals.py" => [
			[q{NATIVE = os.path.expanduser("~/dev/bin/wap")}, q{NATIVE = shutil.which("wap") or "wap"}],
			[q{os.path.expanduser("~/dev/bin/wap-seed/program-*.cwasm")}, q{os.path.join(os.path.dirname(os.path.realpath(NATIVE)), "wap-seed/program-*.cwasm")}],
		],
		# the releases of a private repository are read with the token gh has
		"scripts/cloud-toolchain.sh" => [
			[q{fetched() { curl -fsSL --retry 3 "$1" -o "$2" || fail "the download of $1 failed"; }},
				qq{# fetched <address of a release\x{27}s asset> <file>: by gh where it is signed in, which reads a private repository\x{27}s too\nfetched() {\n\tlocal asset=\${1##*/} release=\${1%/*}\n\tif gh auth status >/dev/null 2>&1; then gh release download "\${release##*/}" --repo "\$REPOSITORY" --pattern "\$asset" --output "\$2" --clobber\n\telse curl -fsSL --retry 3 "\$1" -o "\$2"; fi || fail "the download of \$1 failed"\n}}],
		],
		".github/workflows/cloud-toolchain.yml" => [["sudo bash scripts/cloud-toolchain.sh", "sudo -E bash scripts/cloud-toolchain.sh"]],
		# a run that failed is a report by itself: its error stands for a comment left empty
		"web/playground/playground.js" => [
			[qq~function bugReport() {\n~, qq~function bugReport() {\n\tconst sourceIncluded = \$("bug-source").checked;\n~],
			[q{const source = $("bug-source").checked ?}, q{const source = sourceIncluded ?}],
			[q{comment: $("bug-comment").value, express}, q{comment: $("bug-comment").value.trim() || (sourceIncluded ? errorShown() : ""), express}],
			["// unticked \"include source\" sends the comment alone", qq~// the error the last run shows, its value or its first diagnostic; empty where it shows none\nconst errorShown = () => \$("output").querySelector("#value.error, .diagnostics li.error")?.innerText.trim() ?? "";\n\n// unticked "include source" sends the comment alone~],
			["if (!report.comment.trim()) return showBugStatus(\"write what went wrong first\", true);", "if (!report.comment) return showBugStatus(\"the program shows no error: write what went wrong\", true);"],
		],
		"web/playground/test_in_browser.py" => [
			["REPORT_PRINTED = \"reported\"\n", "REPORT_PRINTED = \"reported\"\nFAILING_REPORT_CODE = \x{27}raise \"broken on purpose\"\x{27}\nFAILING_REPORT_ERROR = \"broken on purpose\"\n"],
			["	open_page(page_url)\n	wait_for_isolation()\n	report = shown[\"report\"]\n", qq~	uncommented = \{\}\n	for name, program in (("failing", FAILING_REPORT_CODE), ("sound", REPORT_CODE)):\n		run_code(program)\n		said = browser("eval", """(() => \{ document.getElementById("bug-comment").value = ""; document.getElementById("bug-source").checked = true; return playground.bugReport().comment; \})()""")\n		uncommented[name] = json.loads(said) if said.startswith(\x{27}"\x{27}) else said\n	open_page(page_url)\n	wait_for_isolation()\n	report = shown["report"]\n~],
			["	wrong += [] if \"refused\" in shown[\"status\"]", qq~	wrong += [] if FAILING_REPORT_ERROR in uncommented["failing"] else [f"a failed run is no report by itself: \{uncommented[\x{27}failing\x{27}]!r\}"]\n	wrong += [] if uncommented["sound"] == "" else [f"a sound run reports an error: \{uncommented[\x{27}sound\x{27}]!r\}"]\n	wrong += [] if "refused" in shown["status"]~],
		],
		# samples/ and wiki/ come with the checkout
		"notes/cloud/landing-suite.md" => [$samples_cloned],
		"notes/cloud/full-suite.md" => [$samples_cloned],
		"notes/cloud/fix-faults.md" => [["The wiki is its own repository, for reading: https://github.com/pannous/wap.wiki.git.", "The wiki is the folder wiki/."]],
		"notes/cloud/triage-reds.md" => [
			["The wiki, the specification, is its own repository: clone https://github.com/pannous/wap.wiki.git beside it, for reading.", "The wiki, the specification, is the folder wiki/."],
			["The samples are pannous/samples.", "The samples are the folder samples/."],
		],
		"notes/agents/procedure.md" => [
			["examples in the samples repository", "examples in samples/"],
			[qr{ Respect the samples repository boundary and use its own cowtree when changing it\.}, ""],
		],
		"notes/agents/handbook.md" => [[qr{\(`wiki/` in the main checkout, its own repo pannous/warp\.wiki, branch master only: `git push origin\s+HEAD:master`\)}, "(`wiki/`, in the tree like all else)"]],
		"AGENTS.md" => [["`samples/` (its own repository)", "`samples/`"], ["wap\x{27}s successor", "warp\x{27}s successor"]],
		"scripts/compiler-growth.sh" => [
			[qr{# the wiki is its own clone in the main checkout only.*?\n(?=\[ "\$used_by")}s, qq{[ -n "\$spec" ] && git cat-file -e "\$tip:\$spec" 2>/dev/null && exit 0\n}],
			[q{is no page of $wiki_home/wiki (its own clone, pannous/wap.wiki)}, q{is no page of the wiki}],
		],
		"test/wap/test_samples.sh" => [
			["the samples repository\x{27}s .wap files", "the .wap files of samples/"],
			["the folder defaults to the checkout\x{27}s samples link", "the folder defaults to the checkout\x{27}s samples/"],
			["link the samples repository there or pass", "pass"],
		],
		# the checksum of a text that holds the name
		"samples/expected/apps/checksum_inventory.txt" => [["sha256 81f53fa1e9f4…  crc32 4110198690", "sha256 d27e20485c70…  crc32 4075868508"]],
		"samples/graphics/gallery/render.sh" => [
			["WAP_TREE=\${WAP_TREE:-\$HOME/dev/angles/wap}\ncd \"\$(dirname \"\$0\")\"\n", "cd \"\$(dirname \"\$0\")\"\nWAP_TREE=\$(git rev-parse --show-toplevel)\n"],
		],
	);
	# files keeping this machine'\''s paths: the working rules of the sessions here
	my $own_paths = qr{^(?:notes/|AGENTS\.md$)};
	sub generalized {
		my ($path, $text) = @_;
		for my $change (@{$general{$path} // []}) {
			my ($from, $to) = @$change;
			$from = quotemeta $from unless ref $from;
			$text =~ s/$from/$to/ or unmended "from-wap: $path no longer says $from: mend %general\n";
		}
		$text =~ s{(?:(?:~|/Users/\w+)/(?:dev/(?:(?:bin|apps|script|angles)/)?|Documents/notes/|(?=wasp/))|/Volumes/Worktrees/)(?=\w)}{}g unless $path =~ $own_paths;
		return $text;
	}
	my @paths;
	finddepth({ no_chdir => 1, wanted => sub { push @paths, $File::Find::name if $_ ne $root } }, $root);
	for my $path (@paths) {
		my $inside = substr $path, 1 + length $root;
		if (-f $path && !-l $path) {
			open my $in, "<:raw", $path or die "$path: $!"; my $bytes = do { local $/; <$in> }; close $in;
			$bytes //= "";
			my $text = $bytes =~ /\0/ ? undef : eval { decode("UTF-8", $bytes, Encode::FB_CROAK | Encode::LEAVE_SRC) };
			if (defined $text) {
				my $new = encode("UTF-8", text_renamed($inside, generalized($inside, $text)));
				if ($new ne $bytes) { open my $out, ">:raw", $path or die "$path: $!"; print $out $new; close $out }
			} elsif ($bytes =~ /(?<![a-z])wap(?![a-z])/) { print STDERR "from-wap: $inside is no UTF-8 text and names wap: unchanged\n" }
		}
		my ($folder, $name) = $path =~ m{^(.*)/([^/]+)$};
		(my $wanted = $name) =~ s/^(wap-(?:census|size))\.warp$/$1.wap/;
		$wanted = renamed($wanted);
		$wanted eq $name or rename $path, "$folder/$wanted" or die "$path: $!";
	}
' "$1" "$2"; }

# listed: the files of a list standing on its input, but Wax's own, a folder's files too
listed() { awk -v only="${WAX_ONLY[*]}" 'BEGIN { count = split(only, own, " ") } { for (i = 1; i <= count; i++) if ($0 == own[i] || (own[i] ~ /\/$/ && index($0, own[i]) == 1)) next; print }'; }
# files <staging folder>: its files but Wax's own, sorted
files() { (cd "$1" && find . \( -type f -o -type l \) | sed 's|^\./||' | listed | LC_ALL=C sort); }

if [ -n "$branch" ]; then
	folder=.
	case $branch in samples:* | wiki:*) folder=${branch%%:*} ;; esac
	name=${branch#"$folder":}
	for repository in "${REPOSITORIES[@]}"; do [ "${repository%%:*}" != "$folder" ] || IFS=: read -r _ main place <<<"$repository"; done
	tip=$(git -C "$wap/$folder" rev-parse --verify -q "origin/$name^{commit}") || { echo "from-wap: no branch origin/$name in $wap/$folder" >&2; exit 2; }
	! git -C "$wax" rev-parse --verify -q "refs/heads/$name" >/dev/null || { echo "from-wap: $wax has a branch $name already" >&2; exit 2; }
	left=$(git -C "$wap/$folder" merge-base "$main" "$tip")
	# renamed_commit <commit of wap> <parent option…>: a commit here of its renamed files
	renamed_commit() {
		local staging=$work/$1 at=$1
		shift
		unpacked "$folder" "$at" "$staging/$place" && mended "$staging" "" || return 1
		export GIT_INDEX_FILE=$work/index
		rm -f "$GIT_INDEX_FILE"
		files "$staging" | git --git-dir="$git_folder" --work-tree="$staging" add -f --pathspec-from-file=- || return 1
		git -C "$wax" commit-tree "$(git --git-dir="$git_folder" write-tree)" "$@" -m "$at"
		unset GIT_INDEX_FILE
	}
	base=$(renamed_commit "$left") && head=$(renamed_commit "$tip" -p "$base")
	conflicts=
	merged=$(git -C "$wax" merge-tree --write-tree --name-only --no-messages --merge-base="$base" main "$head") || conflicts=$(tail -n +2 <<<"$merged")
	subjects=$(git -C "$wap/$folder" log --reverse --no-merges --format='- %s' "$left..$tip" | perl -pe 's/(?<![A-Za-z])wap(?![a-z])/wax/g')
	made=$(git -C "$wax" commit-tree "$(head -1 <<<"$merged")" -p main -m "chore: unfinished work of the branch $name" -m "$subjects" ${conflicts:+-m "Conflicts with main to settle:
$conflicts"})
	git -C "$wax" branch "$name" "$made"
	git -C "$wax" --no-pager log --oneline --stat -1 "$name"
	[ -z "$conflicts" ] || { printf 'from-wap: %s conflicts with main in:\n%s\n' "$name" "$conflicts" >&2; exit 1; }
	exit 0
fi

staging=$work/all
from=()
for repository in "${REPOSITORIES[@]}"; do
	IFS=: read -r folder main place <<<"$repository"
	unpacked "$folder" "$main" "$staging/$place"
	from+=("$(basename "$(cd -P "$wap/$folder" && pwd)") $(git -C "$wap/$folder" rev-parse --short=8 "$main")")
done
mended "$staging" 1
files "$staging" >"$staging.new"
git -C "$wax" -c core.quotepath=off ls-files | listed | LC_ALL=C sort >"$staging.old"
(cd "$wax" && LC_ALL=C comm -13 "$staging.new" "$staging.old" | tr '\n' '\0' | xargs -0 rm -f)
rsync -a --checksum --no-times --files-from="$staging.new" "$staging/" "$wax/"
echo "from-wap: $(wc -l <"$staging.new" | tr -d ' ') files of ${from[*]}"
[ -n "$commit" ] || exit 0
# (the ignore rules, wap's own, ignore modules that are tracked, so each file is added by name)
cd "$wax"
git add -u
{ cat "$staging.new"; for file in "${WAX_ONLY[@]}"; do [ ! -e "$file" ] || echo "$file"; done; } | git add -f --pathspec-from-file=-
if git diff --cached --quiet; then echo "from-wap: nothing changed"; exit 0; fi
git commit -q -m "chore: update from wap $(cut -d' ' -f2 <<<"${from[0]}")" -m "of $(IFS=,; echo "${from[*]}" | sed 's/,/, /g')"
git log --oneline -1
