#!/bin/bash
# scripts/library-page.sh [--help] [--lib <folder>] [--page <file>]: writes the generated part of wiki/standard-library.md
# from the header comments of lib/*.wax: a heading per module, its name, and its header text, in file name order; the
# files of a module's laws and proofs are left out.
# The page above the marker is kept unchanged; without a marker the whole page is the intro and the marker is added.
set -euo pipefail

MARKER='<!-- generated below by scripts/library-page.sh -->'
HEADING='## Module headers'
LIBRARY_FOLDER="$(cd "$(dirname "$0")/.." && pwd)/lib"
PAGE="$(cd "$(dirname "$0")/.." && pwd)/wiki/standard-library.md"

usage() {
	sed -n '2,5p' "$0" | sed 's/^# \{0,1\}//'
	printf 'options:\n  --lib <folder>   the folder of the modules (default: lib/ of this tree)\n  --page <file>    the page to write (default: wiki/standard-library.md of this tree)\n  --help           this text\n'
}

while [ $# -gt 0 ]; do
	case "$1" in
		--help|-h) usage; exit 0 ;;
		--lib) LIBRARY_FOLDER="${2:?--lib needs a folder}"; shift 2 ;;
		--page) PAGE="${2:?--page needs a file}"; shift 2 ;;
		*) echo "library-page: unknown option $1 (see --help)" >&2; exit 2 ;;
	esac
done
[ -d "$LIBRARY_FOLDER" ] || { echo "library-page: no folder $LIBRARY_FOLDER" >&2; exit 1; }
[ -f "$PAGE" ] || { echo "library-page: no page $PAGE" >&2; exit 1; }

# the module's header: its first comment (after a shebang), lines of # or one /* … */, without the comment marks and the
# indentation they bring
header_of() {
	awk '
		NR == 1 && /^#!/ { next }
		!form && /^#/ { form = "lines" }
		!form && sub(/^\/\* ?/, "") { form = "block" }
		form == "lines" && sub(/^# ?/, "") { if ($0 !~ /^TODO/) print; next }
		form == "block" { closed = sub(/ *\*\/ *$/, ""); sub(/^   /, ""); print; if (!closed) next }
		{ exit }' "$1"
}
# every line of a wiki page ends with two spaces, so its line breaks show
with_line_breaks() { sed -E 's/[[:space:]]+$//; s/.$/&  /'; }

intro="$(awk -v marker="$MARKER" 'index($0, marker) == 1 { exit } { print }' "$PAGE")"
{
	printf '%s\n' "$intro"
	printf '\n%s\n\n%s\n' "$MARKER" "$HEADING"
	for module in "$LIBRARY_FOLDER"/*.wax; do
		case "$module" in *.laws.wax|*.proof.wax) continue ;; esac
		printf '\n### %s\n\n' "$(basename "$module" .wax)"
		header_of "$module"
	done
} | with_line_breaks > "$PAGE.tmp"
mv "$PAGE.tmp" "$PAGE"
