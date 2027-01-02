#!/usr/bin/env bash
# packages, the folders packages/<name>/ of a project (wiki/use.md "packages")
source "$(dirname "$0")/compile.sh"

# while it is compiled a fetched package reads only the files of its own folder, `reads` the line of the package's file
project="$stage/project"
mkdir -p "$project/packages/colors" "$project/tools"
touch "$project/packages/colors/.fetched"
echo 'word := "outside"' | tee "$project/outside.wax" >"$project/tools/secrets.wax"
echo 'word := "own"' >"$project/packages/colors/own.wax"
reads() {
	printf '%s\n' "$1" >"$project/packages/colors/colors.wax"
	ran project/program "use \"packages/colors/colors.wax\"
print $2" | grep -oE '^own|^word := "[a-z]*"|outside$|a package reads only|cannot read|nothing defines' | head -1
}
check "a package reads only its own files while it is compiled" "$(
	reads 'use "own.wax"
found := word' found
	reads 'rule found => embedded("own.wax")' found
	reads 'use "../../outside.wax"
found := word' found
	reads 'include "../../outside.wax"
found := word' found
	reads 'found := embedded("../../outside.wax")' found
	reads "found := embedded(\"$project/outside.wax\")" found
	reads 'rule found => embedded("../../outside.wax")' found
	reads 'use tools.secrets
found := word' found)" 'own
word := "own"
a package reads only
a package reads only
a package reads only
a package reads only
a package reads only
cannot read'
# a project's own code in packages/ is no fetched package, and its folders use each other
mkdir -p "$project/packages/a" "$project/packages/b"
echo 'word := "b"' >"$project/packages/b/b.wax"
printf 'use "../b/b.wax"\nfound := word\n' >"$project/packages/a/a.wax"
check "a project's own folders in packages/ use each other" "$(ran project/own 'use "packages/a/a.wax"
print found')" "b"

# a registry of the test's own, served by git over https on this machine in the place of github.com/pannous/wax-packages
registry="$stage/registry" served="$stage/served" certificate="$stage/certificate.pem"
in_registry() { git -C "$registry" -c commit.gpgSign=false -c tag.gpgSign=false "$@"; }
# released <package> <version>: the registry as it stands committed, the version's tag on it
released() { in_registry add -A && in_registry commit -qm "$1" && in_registry tag "$1@$2"; }
mkdir -p "$registry"/{colors,shades,geometry,linked,compiled,proxied,embedding} "$served" && in_registry init -q
for name in linked compiled proxied embedding; do echo 'word := 1' >"$registry/$name/$name.wax"; done
echo 'perimeter(polygon: list) := "the package"' >"$registry/geometry/geometry.wax"
echo 'shade := "shade"' >"$registry/shades/shades.wax"
ln -s /etc/hosts "$registry/linked/data.txt"
: >"$registry/compiled/part.wasm"
echo 'repository: owner/repo' >"$registry/proxied/package.wax"
for version in 1.2.0 1.10.0 1.9.0; do
	printf 'use shades\ncolor := "%s " + shade\n' "$version" >"$registry/colors/colors.wax"
	echo 'tag: colors@0.0.0' >"$registry/colors/.fetched"
	echo "$version" >"$registry/colors/version.txt"
	released colors "$version"
done
for name in shades geometry linked compiled proxied embedding; do in_registry tag "$name@1.0.0"; done
in_registry update-index --add --cacheinfo "160000,$(in_registry rev-parse HEAD),embedding/other" && in_registry commit -qm embedding && in_registry tag -f embedding@1.0.0 >/dev/null
git clone -q --bare "$registry" "$served/wax-packages"
openssl req -x509 -newkey rsa:2048 -nodes -days 2 -subj /CN=127.0.0.1 -addext subjectAltName=IP:127.0.0.1 -keyout "$certificate" -out "$certificate.public" 2>/dev/null && cat "$certificate.public" >>"$certificate"
python3 "$tree/test/wax/registry_server.py" "$served" "$certificate" >"$stage/port" &
server=$!
trap 'kill $server; rm -rf "$stage"' EXIT
for _ in $(seq 100); do [ -s "$stage/port" ] && break; sleep 0.1; done
export no_proxy=127.0.0.1 GIT_SSL_CAINFO="$certificate.public" GIT_CONFIG_COUNT=1 GIT_CONFIG_VALUE_0=https://github.com/pannous/wax-packages
export GIT_CONFIG_KEY_0="url.https://127.0.0.1:$(cat "$stage/port")/wax-packages.insteadOf"

tools_built >/dev/null
fetching="$stage/fetching"
mkdir -p "$fetching" && cd "$fetching" || exit 1
# said <pattern> <command>…: what the command says that fits the pattern
said() { "${@:2}" 2>&1 | grep -oE "$1"; }
echo 'use colors
print color' >program.wax
check "a run fetches its packages and theirs, the highest version" "$(said '^1.*|^fetched [a-z]+: [^ ]+' wax program.wax)" "fetched colors: colors@1.10.0
fetched shades: shades@1.0.0
1.10.0 shade"
check "a run again fetches nothing" "$(wax program.wax 2>&1)" "1.10.0 shade"
check "the record is the fetch's own, with the commit" "$(sed -n 's/^tag: //p' packages/colors/.fetched) $(sed -n 's/^commit: //p' packages/colors/.fetched)" "colors@1.10.0 $(in_registry rev-parse colors@1.10.0)"
echo 'colors: 1.2.0' >packages.wax
check "a pin of another version than the one there is refused" "$(said 'pins colors 1.2.0, .* holds colors@1.10.0' wax program.wax | sed 's/, .* holds/ holds/')" "pins colors 1.2.0 holds colors@1.10.0"
mv packages/colors "$stage/colors_before"
check "a pinned version is fetched" "$(said '^1.*' wax program.wax)" "1.2.0 shade"
# asking <what follows `use colors`>…: a program of those lines, run in a project of its own; what is said of versions; pin is its packages.wax
asking() {
	rm -rf "$stage/asking" && mkdir -p "$stage/asking" && cd "$stage/asking" || return
	[ -z "${pin:-}" ] || echo "$pin" >packages.wax
	printf 'use colors %s\n' "$@" >program.wax && echo 'print color' >>program.wax
	said '^1[.0-9]* shade|no version of colors|write version, from, >=|names no version|`use colors[^`]*`|pins colors [0-9.]+' wax program.wax
	cd "$fetching" || return
}
check "version in the use line takes exactly that one, from and >= that one or later" "$(asking 'version 1.2.0'; asking 'version 1.9'; asking 'from 1.2'; asking '>= 1.10'; asking 'version v1.9.0 // old')" "1.2.0 shade
1.9.0 shade
1.10.0 shade
1.10.0 shade
1.9.0 shade"
check "use lines and the pin hold together" "$(asking 'from 1.2' 'version 1.9.0'; pin='colors: 1.2.0' asking 'from 1.1')" "1.9.0 shade
1.2.0 shade"
check "versions that do not fit are refused, naming each" "$(asking 'version 1.2.0' 'version 1.9.0'; pin='colors: 1.2.0' asking 'from 1.9'; asking 'version 3.0.0')" 'no version of colors
`use colors version 1.2.0`
`use colors version 1.9.0`
no version of colors
pins colors 1.2.0
`use colors from 1.9`
no version of colors
`use colors version 3.0.0`'
check "other comparisons and what is no version are refused" "$(asking '< 2.0'; asking 'version new'; printf 'use math >= 9\nprint 1\n' >"$stage/math.wax"; said 'only a package has versions' wax "$stage/math.wax")" '`use colors < 2.0`
write version, from, >=
`use colors version new`
names no version
only a package has versions'
# a package that asks for a version of another, released to the registry served
mkdir -p "$registry/older" && echo 'use colors version 1.2.0' >"$registry/older/older.wax" && released older 1.0.0 && git -C "$registry" push -q "$served/wax-packages" older@1.0.0 2>/dev/null
check "a package's own use line asks too, and a program's pin settles it" "$(asking 'from 1.0
use older'; pin='colors: 1.2.0' asking 'from 1.0
use older')" '`use colors from 1.0`
`use colors version 1.2.0`
1.2.0 shade'
echo 'use colors of mine' >"$stage/asking/words.wax"
check "a use line going on with other words fetches nothing" "$(cd "$stage/asking" && rm -rf packages && wax words.wax 2>&1 | grep -c '^fetched'; ls "$stage/asking")" "0
packages.wax
program.wax
words.wax"
echo 'use colors version 1.9.0' >version.wax
check "a package there of another version than the use line's is refused, not replaced" "$(said '`use colors [^`]*`|holds colors@1.2.0' wax version.wax; cat packages/colors/version.txt)" '`use colors version 1.9.0`
holds colors@1.2.0
1.2.0'
echo 'use nosuchpackage' >unknown.wax
check "a name the registry has not is refused at its line" "$(said 'no package nosuchpackage|line 1:1: no module nosuchpackage' wax unknown.wax)" "no package nosuchpackage
line 1:1: no module nosuchpackage"
echo 'use geometry
print perimeter([[0, 0], [1, 0]])' >library.wax
check "a library module wins over a package of its name" "$(wax library.wax 2>&1 | grep -c 'the package\|fetched')" "0"
check "links, submodules, compiled modules and proxies are refused" "$(for name in linked embedding compiled proxied; do said 'holds a link|holds a compiled module|stands for a repository' wax fetch "$name"; done)" "holds a link
holds a link
holds a compiled module
stands for a repository"
check "what is refused leaves nothing behind" "$(ls -A packages | tr '\n' ' ')" "colors shades "
echo 'evil: "ext::sh -c ls x/y"' >packages.wax
check "a repository of another protocol is refused" "$(said 'is no repository' wax fetch evil)" "is no repository"
# pins as packages.wax writes them, each with the fetch's answer
pinned() { printf '%s\n' "$1" >packages.wax; said 'colors is in|is no version|is no repository|is no line' wax fetch colors | head -1; }
check "a pin is a version, a repository, an address or fields, and nothing else" "$(
	pinned '# ours
colors: "1.2.0"  # the version there'
	pinned 'colors: 1.10'
	pinned 'colors: other'
	pinned 'colors: {repository: ../elsewhere, version: 1.0.0}'
	pinned 'colors')" "colors is in
is no version
is no version
is no repository
is no line"
# a fresh checkout: what names the packages is there, packages/ is not
fresh() { rm -rf "$stage/fresh" && mkdir -p "$stage/fresh" && cd "$stage/fresh" && echo 'colors: 1.2.0' >packages.wax && printf 'use colors\nlaw two: 1 + 1 == 2\nprint color\n' >program.wax; }
fresh
check "a build fetches the packages as a run does" "$(wax build --wasm program.wax 2>&1 | grep -oE '^fetched [a-z]+: [^ ]+|no module [a-z]+'; wax program.wasm 2>/dev/null)" "fetched colors: colors@1.2.0
fetched shades: shades@1.0.0
1.2.0 shade"
fresh
check "so does the proved build mode" "$(said '^1.*|^fetched [a-z]+' wax proved program.wax)" "fetched colors
fetched shades
1.2.0 shade"
fresh
check "a command that only reads the program fetches nothing and says how to" "$(for command in verify format "usage color"; do said 'wax fetch colors fetches it|^fetched' wax $command program.wax; done; ls)" "wax fetch colors fetches it
wax fetch colors fetches it
wax fetch colors fetches it
packages.wax
program.wax"
fresh
check "a package that cannot be fetched ends the build" "$(echo 'colors: 7.0.0' >packages.wax; wax build --wasm program.wax >/dev/null 2>&1; echo $?; ls)" "1
packages.wax
program.wax"
fresh
printf 'use cargo strsim\nlaw two: 1 + 1 == 2\n' >crate.wax
check "of a crate that is not built only the compile speaks, not as of a package" "$(wax verify crate.wax 2>&1 | grep -oE 'no module [a-z ]+|this crate is not built here' | sort -u)" "this crate is not built here"
exit $((failures > 0))
