#!/usr/bin/env bash
set -uo pipefail
tree=$(cd "$(dirname "$0")/../.." && pwd -P)
source "$tree/test/native/checks.sh"
source "$tree/scripts/lib/wax-beside.sh"
mkdir -p "$tree/data/build-identity"
scratch=$(mktemp -d "$tree/data/build-identity/run.XXXXXX") || exit 1
first="$scratch/first tree"
second="$scratch/second tree"
helpers=("${WAX_BUILD_HELPERS[@]}")
mkdir -p "$first/wax" "$scratch/seed" "$first/lib" "$first/laws" "$first/proofs"
for file in "${helpers[@]}"; do mkdir -p "$first/$(dirname "$file")"; cp "$tree/$file" "$first/$file"; done
printf 'print 1\n' >"$first/wax/one.wax"
printf 'print 2\n' >"$first/wax/two.wax"
cp "$(wax_seed_found)" "$scratch/seed/wax.wasm"
cp -R "$first" "$second"
key() {
	local output
	output=$(wax_compiler_key "$1" "$scratch/seed/wax.wasm") || return 1
	[[ $output =~ ^[0-9a-f]{16}$ ]] || return 1
	printf '%s\n' "$output"
}
baseline=$(key "$first") || exit 1
different_key() { local output; output=$(key "$1") && [ "$output" != "$2" ] && echo changed; }
changed() { check "$1" "$(different_key "$first" "$baseline")" changed; }
refused() {
	local output status
	output=$(wax_compiler_key "$first" "$scratch/seed/wax.wasm" 2>"$scratch/refusal.log"); status=$?
	check "$1" "$([ "$status" != 0 ] && [ -z "$output" ] && [ -s "$scratch/refusal.log" ] && echo refused)" refused
}
# root reads every file, whatever its mode
unreadable_refused() { if [ "$(id -u)" = 0 ]; then skipped "$1" "root reads every file"; else refused "$1"; fi; }
check "identical relocated source trees share a key" "$(key "$second")" "$baseline"
mv "$first/wax/one.wax" "$first/wax/renamed.wax"
changed "a source rename changes build identity"
mv "$first/wax/renamed.wax" "$first/wax/one.wax"
printf 'print 1\nprint ' >"$first/wax/one.wax"
printf '2\n' >"$first/wax/two.wax"
changed "file boundaries participate in build identity"
cp "$second/wax/one.wax" "$first/wax/one.wax"
cp "$second/wax/two.wax" "$first/wax/two.wax"
printf '\n' >>"$first/scripts/lib/wax-host.sh"
changed "a sourced build helper changes build identity"
cp "$second/scripts/lib/wax-host.sh" "$first/scripts/lib/wax-host.sh"
printf 'new namespaces="wean-certificate" ssh-ed25519 AAAA\n' >>"$first/wax/certificates/allowed_signers"
changed "a signer Wax newly knows changes build identity"
cp "$second/wax/certificates/allowed_signers" "$first/wax/certificates/allowed_signers"
printf '\n' >>"$scratch/seed/wax.wasm"
changed "seed bytes participate in build identity"
cp "$(wax_seed_found)" "$scratch/seed/wax.wasm"
cp "$scratch/seed/wax.wasm" "$scratch/seed/types-example.wasm"
changed "seed runtime modules participate in build identity"
mv "$scratch/seed/types-example.wasm" "$scratch/types-example.wasm"
printf 'certificate\n' >"$scratch/seed/own.certs"
printf 'machine code\n' >"$scratch/seed/own.cwasm"
check "seed certificates and machine code do not change source identity" "$(key "$first")" "$baseline"
mv "$first/lib" "$first/lib-held"
refused "a missing source root produces no key"
mv "$first/lib-held" "$first/lib"
mv "$first/scripts/lib/wax-host.sh" "$scratch/wax-host.sh"
refused "a missing build helper produces no key"
mv "$scratch/wax-host.sh" "$first/scripts/lib/wax-host.sh"
mv "$scratch/seed/wax.wasm" "$scratch/seed-held.wasm"
refused "a missing seed produces no key"
mv "$scratch/seed-held.wasm" "$scratch/seed/wax.wasm"
chmod 000 "$first/wax/one.wax"
unreadable_refused "an unreadable source produces no key"
chmod 644 "$first/wax/one.wax"
cp "$scratch/seed/wax.wasm" "$scratch/seed/types-example.wasm"
chmod 000 "$scratch/seed/types-example.wasm"
unreadable_refused "an unreadable seed runtime module produces no key"
chmod 644 "$scratch/seed/types-example.wasm"
mv "$scratch/seed/types-example.wasm" "$scratch/types-example.wasm"
mv "$first/wax/one.wax" "$first/wax/a source.wax"
changed "source filenames with spaces participate in build identity"
mv "$first/wax/a source.wax" "$first/wax/one.wax"
ln -s one.wax "$first/wax/alias.wax"
changed "a source file symlink participates by its logical name"
mv "$first/wax/alias.wax" "$scratch/alias.wax"
mkdir "$scratch/external"
cp "$first/wax/one.wax" "$scratch/external/dependency.wax"
ln -s "$scratch/external" "$first/wax/linked"
linked=$(key "$first") || exit 1
printf '\n' >>"$scratch/external/dependency.wax"
check "a source directory symlink includes its file contents" "$(different_key "$first" "$linked")" changed
third="$scratch/third tree"
fourth="$scratch/fourth tree"
cp -R "$second" "$third"
cp -R "$second" "$fourth"
mkdir "$third/wax/z-target"
ln -s z-target "$third/wax/a-alias"
ln -s z-target "$fourth/wax/a-alias"
mkdir "$fourth/wax/z-target"
for copy in "$third" "$fourth"; do cp "$second/wax/one.wax" "$copy/wax/z-target/dependency.wax"; done
expected=$(key "$fourth") || exit 1
check "directory aliases have creation-order-independent identity" "$(key "$third")" "$expected"
before_alias=$(key "$third") || exit 1
ln -s z-target "$third/wax/zz-alias"
check "each directory alias contributes its logical path" "$(different_key "$third" "$before_alias")" changed
chmod 000 "$first/lib"
unreadable_refused "an unreadable source directory produces no key"
chmod 755 "$first/lib"
exit "$failures"
