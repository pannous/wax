#!/bin/bash
# reads_compared.sh <list file> <new build> <old build> <folder>: each program named in the list compiled by both
# compilers; one line each: same (one module or one error), DIFFERS (what each says), late (over the time on either)
SECONDS_EACH=200
AT_ONCE=${5:-2}
one() {
	local program=$1 new=$2 old=$3 modules status_new status_old said_new said_old
	modules=$(mktemp -d "$4/XXXXXX")
	cd "$(dirname "$program")" || exit 1
	said_new=$(timeout "$5" "$new/bin/wax" "$new/wax1.wasm" "$(basename "$program")" "$modules/new.wasm" 2>&1); status_new=$?
	said_old=$(timeout "$5" "$old/bin/wax" "$old/wax1.wasm" "$(basename "$program")" "$modules/old.wasm" 2>&1); status_old=$?
	# a compiler names its own folder in what it says
	said_new=${said_new//"$new"/BUILD} said_old=${said_old//"$old"/BUILD}
	said_new=${said_new//"${new#"$6/"}"/BUILD} said_old=${said_old//"${old#"$6/"}"/BUILD}
	if [ $status_new = 124 ] || [ $status_old = 124 ]; then echo "late $program: new $status_new, old $status_old"
	elif [ "$status_new $said_new" != "$status_old $said_old" ]; then echo "DIFFERS $program: new: $(echo "$said_new" | head -1 | cut -c1-240) | old: $(echo "$said_old" | head -1 | cut -c1-240)"
	elif [ $status_new = 0 ] && ! same_module "$modules/new.wasm" "$modules/old.wasm"; then echo "DIFFERS $program: both compile, the modules differ"
	elif [ $status_new = 0 ]; then echo "same $program"
	else echo "same error $program"; fi
	command rm -f "$modules/new.wasm" "$modules/old.wasm"; rmdir "$modules" 2>/dev/null
}
# same_module <a> <b>: the same bytes, the sections naming the folder of the compiler that made them left out
same_module() {
	python3 - "$1" "$2" <<'PYTHON'
import sys
NAMING_SECTIONS = [b"wax.library", b"wax", b"wax.declared"]
def number(code, at):
    value = shift = 0
    while True:
        byte = code[at]; at += 1
        value |= (byte & 127) << shift; shift += 7
        if byte < 128: return value, at
def sections(path):
    code, at, kept = open(path, "rb").read(), 8, []
    while at < len(code):
        start = at
        kind, (size, body) = code[at], number(code, at + 1)
        at = body + size
        if kind == 0:
            length, name = number(code, body)
            if code[name:name + length] in NAMING_SECTIONS: continue
        kept.append(code[start:at])
    return kept
sys.exit(sections(sys.argv[1]) != sections(sys.argv[2]))
PYTHON
}
export -f one same_module
mkdir -p "$4"
xargs -P "$AT_ONCE" -I{} bash -c 'one "$@"' _ {} "$2" "$3" "$4" "$SECONDS_EACH" "$(cd "$(dirname "$0")/../.." && pwd)" <"$1"
