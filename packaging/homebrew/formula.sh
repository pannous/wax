#!/usr/bin/env bash
# packaging/homebrew/formula.sh <version> <folder of the release's archives> [<url of that folder>]: the Homebrew formula
# of the release, wax.rb.in beside this script with its version, address and each archive's SHA-256 written in. The
# address is the GitHub release's unless one is given (a dry run's archives lie in a folder)
set -euo pipefail
[ $# -ge 2 ] || { sed -n '2,4s/^# \{0,1\}//p' "$0" >&2; exit 2; }
version=$1 archives=$2 url=${3:-https://github.com/pannous/wax/releases/download/v$1}
formula=$(sed -e "s|@VERSION@|$version|" -e "s|@URL@|$url|" "$(dirname "$0")/wax.rb.in")
for target in $(grep -o '@[a-z0-9_]*-[a-z-]*@' <<<"$formula" | tr -d @); do
	formula=${formula//@$target@/$(shasum -a 256 "$archives/wax-v$version-$target.tar.xz" | cut -d' ' -f1)}
done
echo "$formula"
