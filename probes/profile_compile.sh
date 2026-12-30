#!/usr/bin/env bash
# probes/profile_compile.sh <compiler folder> <program> <out folder> [<function>…]: a compile sampled under wasmtime,
# self and inclusive shares by wax function (scripts/profile_self.py), as scripts/profile-pair.sh samples the self compile
set -o pipefail
folder=$(cd "$1" && pwd -P); program=$2; out=$3; shift 3
mkdir -p "$out"; out=$(cd "$out" && pwd -P); here=$(cd "$(dirname "$0")/.." && pwd -P)
cd "$folder" || exit 1
wasmtime run -W gc=y,function-references=y,exceptions=y,tail-call=y -C collector=copying -O gc-heap-initial-size=3221225472 --profile perfmap \
	--dir=".::$folder" --dir=/ --argv0 "$folder/wax1.wasm" --invoke main "$folder/wax1.wasm" "$program" "$out/profiled.wasm" >"$out/run.txt" 2>&1 &
pid=$!
/usr/bin/sample "$pid" 600 1 -mayDie -file "$out/sample.txt" >/dev/null 2>&1
wait "$pid"; echo "exit $?" >>"$out/run.txt"
mv -f "/tmp/perf-$pid.map" "$out/perf.map"
python3 -I "$here/scripts/profile_self.py" "$out/sample.txt" "$out/perf.map" "$@" >"$out/self.txt"
tail -3 "$out/run.txt"
