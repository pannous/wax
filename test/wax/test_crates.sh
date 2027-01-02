#!/usr/bin/env bash
# Rust crates from crates.io (wiki/cargo.md): `use cargo strsim` builds the crate once and calls its functions
source "$(dirname "$0")/compile.sh"
CRATE_TARGET=wasm32-unknown-unknown
CRATES_INDEX=https://index.crates.io/st/rs/strsim
missing=
rustup target list --installed 2>/dev/null | grep -qx "$CRATE_TARGET" || missing="no cargo with $CRATE_TARGET"
[ -n "$missing" ] || curl -sfo /dev/null -m 20 "$CRATES_INDEX" || missing="no answer from crates.io"
[ -z "$missing" ] || { skipped "crates from crates.io" "$missing"; exit "$failures"; }
tools_built >/dev/null
# crates <words>: wax run with a home of the test's own, so each crate is built anew, by the cargo that is installed
home="$stage/home"
crates() { CARGO_HOME="${CARGO_HOME:-$HOME/.cargo}" RUSTUP_HOME="${RUSTUP_HOME:-$HOME/.rustup}" HOME="$home" wax "$@"; }
project="$stage/crates"
mkdir -p "$home" "$project" && cd "$project" || exit 1
built() { grep -c '^wax: building the crate'; }
cat >unbuilt.wax <<'W'
use cargo strsim
law alike(t: text): strsim.levenshtein(t, t) == 0
W
check "wax verify builds no crate and says so" "$(crates verify unbuilt.wax 2>&1 | grep -oE 'this crate is not built here: .*|building the crate' | head -1; ls)" "this crate is not built here: running the program with wax builds it, once: use cargo strsim
unbuilt.wax"
cat >alike.wax <<'W'
use cargo strsim
print strsim.levenshtein("kitten", "sitting")
print strsim.jaro_winkler("martha", "marhta") > 0.96
print strsim.levenshtein("größe", "grösse")
W
check "wax --sandbox builds no crate and says so" "$(crates --sandbox alike.wax 2>&1 | grep -oE 'wax --sandbox builds none|building the crate' | head -1)" "wax --sandbox builds none"
check "the first run builds the crate and calls it" "$(crates alike.wax 2>&1)" "wax: building the crate strsim 0.11.1 with cargo, once on this machine
3
yes
2"
check "wax --sandbox runs with a crate already built" "$(crates --sandbox alike.wax 2>/dev/null)" "3
yes
2"
mv packages packages_before
check "a crate deleted beside its program is taken again" "$(crates alike.wax 2>&1; ls packages/cargo | grep -v "[.]cwasm$")" "3
yes
2
strsim.lock
strsim.wasm
strsim.wax"
mkdir other && cp alike.wax other/again.wax
check "another program takes the crate built before" "$(crates other/again.wax 2>&1 | tee again.txt | tail -3; built <again.txt)" "3
yes
2
0"
check "the program keeps the crate's version with its checksum" "$(grep -cE '^(version = "0.11.1"|checksum = "[0-9a-f]{64}")$' other/packages/cargo/strsim.lock)" "2"
mkdir spelled named
cat >spelled/crate.wax <<'W'
use crate "strsim"
print strsim.levenshtein("kitten", "sitting")
W
check "use crate with the name in quotes is the same crate" "$(crates spelled/crate.wax 2>&1)" "3"
cat >named/short.wax <<'W'
use cargo strsim as s
print s.levenshtein("kitten", "sitting")
print s.levenshtein("größe", "grösse")
W
check "a crate is called by the name its use picks" "$(crates named/short.wax 2>&1; crates named/short.wax 2>&1)" "3
2
3
2"
cat >named/both.wax <<'W'
use cargo strsim
use crate "strsim" as alike
print alike.levenshtein("kitten", "sitting") + strsim.levenshtein("ab", "c")
W
check "a crate is called by its own name and a picked one" "$(crates named/both.wax 2>&1)" "5"
printf 'use cargo strsim as s\nprint strsim.levenshtein("ab", "c")\n' >named/other.wax
check "a crate called by a picked name is not called by its own" "$(crates named/other.wax >/dev/null 2>&1 && echo ran || echo refused)" "refused"
printf 'use cargo strsim as s\nlaw alike(t: text): s.levenshtein(t, t) == 0\n' >spelled/unbuilt.wax
mv spelled/packages spelled/packages_before
check "wax verify says of a crate under a picked name that it is not built" "$(crates verify spelled/unbuilt.wax 2>&1 | grep -oE 'this crate is not built here' | head -1)" "this crate is not built here"
cat >kinds.wax <<'W'
use cargo edit_distance
use cargo deunicode
use cargo libm
print edit_distance.edit_distance("kitten", "sitting")
print deunicode.deunicode("Æneid, 北京")
print libm.ldexp(0.75, 4)
print try "${libm.ldexp(1.0, 3000000000)}" catch e { e.message }
W
check "a name with a dash, a text given back, and a whole number too large for the crate" "$(crates kinds.wax 2>/dev/null)" "3
AEneid, Bei Jing
12
libm: 3000000000 is no i32, which holds -2147483648 to 2147483647"
echo 'use cargo sha2' >traits.wax
check "a crate of traits alone is refused" "$(crates traits.wax 2>&1 | grep -oE 'offers no function of numbers and texts alone')" "offers no function of numbers and texts alone"
echo 'use cargo no_such_crate_of_wax' >unknown.wax
check "a crate crates.io has not is refused, and nothing of it is left" "$(crates unknown.wax 2>&1 | grep -oE 'no matching package' | head -1; find "$home/.cache/wax/crates" -name ".building*" | wc -l | tr -d " ")" "no matching package
0"
mkdir pinned && echo 'cargo strsim: 0.10.0' >pinned/packages.wax && cp alike.wax pinned/
check "packages.wax pins a crate's version" "$(crates pinned/alike.wax 2>&1 | grep -oE 'the crate strsim [0-9.]+')" "the crate strsim 0.10.0"
exit "$failures"
