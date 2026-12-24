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
exit $((failures > 0))
