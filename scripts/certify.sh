#!/bin/bash
# certify.sh [--install] [<program.wax|folder>…]: the types module's certificates written and signed
# (wax/prove/certificates.wax) into the tree's built wax's seed folder, with --install also into the installed
# seed's, which publishes them (scripts/refresh-seed.sh); then each library module's own, lib/<module>.certs (laws/ and proofs/ alike), signed
# together by lib/library.certs.sig. Each program is verified once by the tree's verify tool, given the certificates so
# far and adding one for each question its provers answer, so a question the types module asks of any of the programs
# is proved once; each library module is verified after the ones it uses, given theirs, so its file holds only the
# questions it asks itself. The files are signed with the Mac's certificate key, which never leaves it, and wax verify
# reads them only where the signature holds against wax/certificates/allowed_signers. The programs are the wiki pages'
# tests by default.
# certify.sh --library: the library modules' only, given the tree's built wax's types certificates.
# certify.sh --check [<program.wax|folder>…]: no key needed, nothing installed. Each given program, by default each with a
# law, a theorem or an axiom and each such program a test/wax script writes (--wax <native wax> uses the tools beside that
# wax and takes no slot), is verified twice by the tree's verify tool: trusting
# no certificate and writing its own afresh (cold, --again), and with the types module's and the ones the cold run wrote
# (warm), each in a copy that holds no certificates an earlier run left beside a source, which wax verify would read:
# the folders and files left out are named. The verdict of every law must be the same cold and warm, as a proof read back is the proof a search finds; a
# line that differs is printed with its program and the exit is 1. A run that ends at its heap or time limit has no
# verdict: its program and limit are printed and the exit is 1, also where both runs end alike. A program refused before
# any law has a verdict is printed as `none` with what it said.
set -eo pipefail
KEY=~/.ssh/wax_certificates
SIGNER=wax
NAMESPACE=wax-certificate
tree=$(cd "$(dirname "$0")/.." && pwd)
source "$tree/scripts/lib/wax-beside.sh"
# the ending of the declarations a certificates file keeps beside it, signed with it
KEPT_ENDING=${WAX_CERTIFIED[2]#"${WAX_CERTIFIED[0]}"}
installed=$(dirname "$(wax_seed_found)")
signers=$tree/wax/certificates/allowed_signers
DEFAULT_PROGRAMS=("$tree"/test/test_*_page.wax)
# a program whose verify runs past this cap gets no certificates here: its slow verify is a cloud probe, never the landing's
VERIFY_SECONDS=120
# the certified folders where the tree holds them (scripts/lib/wax-beside.sh WAX_CERTIFIED_FOLDERS)
sources=($(for folder in "${WAX_CERTIFIED_FOLDERS[@]}"; do at=$(wax_part_at "$tree" "$folder"); [[ -d $at ]] && echo "$at"; done))
# the words a law's verdict is, and how the native wax says that a run ended at a limit, naming the option that sets it
VERDICT_WORDS=$(sed -nE 's/^[A-Z]+ := "([A-Za-z]+)"$/\1/p' "$tree/wax/prove/verdicts.wax" | paste -sd'|' -)
LIMIT_ENDED='^wax: .*\(--(seconds|heap-mb|memory-gb) <n>'
# the programs a script writes between <<'EOF' and EOF, one file each in <folder>, where a line states a law
heredoc_programs() {
	local script=$1 folder=$2
	awk -v dir="$folder" -v base="$(basename "$script" .sh)" '/<<.?EOF.?$/ {n++; out=sprintf("%s/%s-%d.wax", dir, base, n); next} /^EOF$/ {out=""; next} out {print > out}' "$script"
}
# the laws' verdicts in what a verify run said: each law with its verdict's word, never what it rests on
verdicts() { { grep -oE "^[^:]+: ($VERDICT_WORDS|refused by .*)" || true; } <<<"$1"; }
# the line saying that a verify run ended at a limit, none where it ran to its end
limit_of() { grep -E "$LIMIT_ENDED" <<<"$1" || true; }
indented() { sed 's/^/    /'; }
# the certificates in a folder, by name
leftovers() { find "$1" -maxdepth 1 -name '*.certs*' | sed 's,.*/,,' | LC_ALL=C sort; }
# clean_copy <program>: the program in a copy of its sources that holds no certificates: of the tree, else, where git
# tracks it not, of its own folder; the program itself where that folder holds none
clean_copy() {
	local folder name part copy
	folder=$(cd "$(dirname "$1")" && pwd) name=$(basename "$1")
	copy=$work/tree/${folder#"$tree"/}
	[[ $folder == "$tree"/* && -f $copy/$name ]] && { echo "$copy/$name"; return; }
	[[ -n $(leftovers "$folder") ]] || { echo "$1"; return; }
	copy=$work/beside$folder
	if [[ ! -d $copy ]]; then
		mkdir -p "$copy"
		find "$folder" -mindepth 1 -maxdepth 1 -not -name '*.certs*' | while IFS= read -r part; do if [[ -d $part ]]; then ln -s "$part" "$copy/"; else cp "$part" "$copy/"; fi; done
	fi
	echo "$copy/$name"
}

check= library_only= install= given_wax=
while [[ ${1-} == -* ]]; do
	case $1 in
		--check) check=1 ;;
		--library) library_only=1 ;;
		--install) install=1 ;;
		# --wax <native wax>: with the tools beside it (a test's own tools_built), so a test takes no second job slot
		--wax) given_wax=$2; shift ;;
		--help | -h) sed -n '2,/^set /s/^# //p' "$0"; exit 0 ;;
		*) echo "certify: no option $1 (--check, --library, --install, --wax, --help)" >&2; exit 2 ;;
	esac
	shift
done
[[ -n $check ]] || [[ -f $KEY ]] || { echo "certify: no certificate key $KEY: certificates are signed on the Mac only" >&2; exit 1; }
programs=()
check_all=
[[ -n $check && $# == 0 ]] && check_all=1 && set -- $(grep -rlE "$WAX_LAW_LINE" "$tree/test" "${sources[@]}" | grep '\.wax$')
for program in "${@:-${DEFAULT_PROGRAMS[@]}}"; do
	if [[ -d $program ]]; then programs+=("$program"/*.wax); elif [[ -f $program ]]; then programs+=("$program"); else echo "certify: no program or folder $program" >&2; exit 2; fi
done
# the tree's native wax with its tools beside it (test/wax/compile.sh), sourced in a function so it reads none of these arguments
tree_wax() { source "$tree/test/wax/compile.sh" >/dev/null && tools_built; }
wax=${given_wax:-$(set +e; tree_wax)}
seed=$(dirname "$wax")/wax-seed
mkdir -p "$tree/data"
if [[ -n $check ]]; then
	work=$tree/data/certify-check; rm -rf "$work"; mkdir -p "$work/tree" "$work/own"
	# what git tracks or would take: the certificates are ignored
	(cd "$tree" && git ls-files -z -co --exclude-standard | while IFS= read -r -d '' part; do [[ ! -e $part ]] || printf '%s\0' "$part"; done | tar --null -T - -cf -) | tar -xf - -C "$work/tree"
	if [[ -n $check_all ]]; then
		for script in $(grep -lE "$WAX_LAW_LINE" "$tree"/test/wax/*.sh); do heredoc_programs "$script" "$work"; done
		programs+=($(grep -lE "$WAX_LAW_LINE" "$work"/*.wax 2>/dev/null || true))
	fi
	for program in "${programs[@]}"; do dirname "$program"; done | sort -u | while IFS= read -r folder; do
		left=$(leftovers "$folder" | paste -sd' ' -)
		[[ -z $left ]] || echo "left over, not read: $folder: $left" >&2
	done
	mismatches=0
	for program in "${programs[@]}"; do
		own=$work/own/$(basename "$program" .wax).certs; rm -f "$own"
		source=$(clean_copy "$program")
		verify() { "$wax" "$seed/verify.wasm" --seed "$seed" --certificates --certify "$own" "$@" "$source" 2>&1 || true; }
		cold=$(verify --again)
		warm=$(verify --signed "$seed/${WAX_CERTIFIED[0]}")
		if [[ -n $(limit_of "$cold")$(limit_of "$warm") ]]; then
			mismatches=1; echo "no verdict  $program"
			{ echo "search: $(limit_of "$cold")"; echo "with certificates: $(limit_of "$warm")"; } | indented
		elif [[ $(verdicts "$cold") != "$(verdicts "$warm")" ]]; then
			mismatches=1; echo "DIFF  $program"
			{ diff <(verdicts "$cold") <(verdicts "$warm") || true; } | indented
		elif [[ -z $(verdicts "$cold") ]]; then
			echo "none  $program"; tail -n 1 <<<"$cold" | indented
		else echo "same  $program"; fi
	done
	exit $mismatches
fi

given=()
# certified <file> <program>…: the programs verified in turn into the file, each given the ones the file holds so far;
# where none answered a question, the first failure is said
certified() {
	local file=$1 program said failure=; shift
	rm -f "$file" "$file$KEPT_ENDING"
	for program; do said=$("$wax" --seconds "$VERIFY_SECONDS" "$seed/verify.wasm" --seed "$seed" --certificates "${given[@]}" --certify "$file" "$program" 2>&1) || failure=${failure:-$program: $(tail -n 3 <<<"$said")}; done
	[[ -f $file ]] || { echo "$failure" | indented >&2; return 1; }
}
# signed <signature> <file>…: the files, one after the other, signed by one signature, checked as wax verify checks it
signed() {
	local signature=$1; shift
	cat "$@" | ssh-keygen -Y sign -q -f "$KEY" -n "$NAMESPACE" >"$signature.new" &&
		cat "$@" | ssh-keygen -Y verify -f "$signers" -I "$SIGNER" -n "$NAMESPACE" -s "$signature.new" >/dev/null &&
		mv -f "$signature.new" "$signature"
}
# ordered <module>: the library modules it uses (`use a.b` is lib/a/b.wax), each before the modules using it, then itself
ordered=() visiting=()
ordered() {
	[[ " ${ordered[*]} ${visiting[*]} " == *" $1 "* ]] && return
	visiting+=("$1")
	local used
	for used in $(grep -oE '^use [A-Za-z_][A-Za-z0-9_.]*' "$1" | cut -c5-); do
		used=${used#lib.}
		[[ -f $tree/lib/${used//.//}.wax ]] && ordered "$tree/lib/${used//.//}.wax"
	done
	ordered+=("$1")
}

if [[ -z $library_only ]]; then
	types=$tree/data/types.certs.so-far
	certified "$types" "${programs[@]}" || { echo "certify: no program answered a question" >&2; exit 1; }
	kept=(); [[ -f $types$KEPT_ENDING ]] && kept=("$types$KEPT_ENDING")
	signed "$types.sig" "$types" "${kept[@]}"
	mv -f "$types" "$seed/${WAX_CERTIFIED[0]}" && mv -f "$types.sig" "$seed/${WAX_CERTIFIED[1]}"
	rm -f "$seed/${WAX_CERTIFIED[2]}"; [[ -z ${kept[*]} ]] || mv -f "${kept[0]}" "$seed/${WAX_CERTIFIED[2]}"
	[[ -z $install ]] || wax_certified_copied "$seed" "$installed"
	echo "certify: the types module's certificates from ${#programs[@]} programs, $(wc -c <"$seed/${WAX_CERTIFIED[0]}" | tr -d ' ') bytes, signed, in $seed${install:+ and $installed}"
fi
given=(); [[ -f $seed/${WAX_CERTIFIED[0]} ]] && given=(--signed "$seed/${WAX_CERTIFIED[0]}")

find "${sources[@]}" -name '*.certs' -delete
while IFS= read -r module; do ordered "$module"; done < <(find "${sources[@]}" -name '*.wax' -not -path '*/examples/*' | LC_ALL=C sort)
for module in "${ordered[@]}"; do
	certified "${module%.wax}.certs" "$module" || echo "certify: ${module#"$tree"/} was not verified to its end: no certificates" >&2
done
cd "$tree"
library=($(wax_modules_certified .))
signed "$WAX_LIBRARY_SIGNATURE" $(for part in "${library[@]}"; do wax_part_at . "$part"; done)
# the library's certificates go where the types module's went: the tree's built seed, with --install the installed one
wax_certified_copied "$tree" "$seed" && { [[ -z $install ]] || wax_certified_copied "$tree" "$installed"; }
echo "certify: ${#library[@]} library modules certified, signed by $WAX_LIBRARY_SIGNATURE, in $seed${install:+ and $installed}"
