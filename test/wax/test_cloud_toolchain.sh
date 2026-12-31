#!/usr/bin/env bash
# scripts/cloud-toolchain.sh --fetch: a download that breaks off is tried again, each failed try said, and after the
# last one it fails with the address and the bytes received. Run it with bash test/wax/test_cloud_toolchain.sh
source "$(dirname "$0")/compile.sh"
SERVER_WAIT_SECONDS=10
server_script=$(cd "$(dirname "$0")" && pwd)/cut_off_server.py
script=${server_script%/test/wax/*}/scripts/cloud-toolchain.sh
cd "$stage" || exit 1
python3 "$server_script" port & server=$!
trap 'kill "$server"; rm -rf "$stage"' EXIT
for ((waited = 0; waited < SERVER_WAIT_SECONDS * 10; waited++)); do [ -s port ] && break; sleep 0.1; done
address=http://127.0.0.1:$(cat port)
# fetching <times cut off>: what --fetch says on stderr, its exit status, then the file
fetching() {
	FETCH_PAUSE=0 bash "$script" --fetch "$address/$1/file" file 2>&1 | grep '^cloud-toolchain'
	echo "exit ${PIPESTATUS[0]}"
	[ ! -f file ] || cat file
}
failed_try() { echo "cloud-toolchain: try $2 of 4 to download $address/$1/file failed, 5 bytes received"; }

check "a whole download says nothing" "$(fetching 0)" "exit 0
whole content of the file"
check "a download cut off twice is tried again, loudly" "$(fetching 2)" "$(failed_try 2 1)
$(failed_try 2 2)
exit 0
whole content of the file"
check "a download always cut off fails after the last try and leaves no file" "$(fetching 9)" "$(for try in 1 2 3 4; do failed_try 9 $try; done)
exit 1"
exit $failures
