#!/usr/bin/env bash
# probes/objects/tried.sh <name> [--entry] -- <wasm-opt pass>…: points, cloud, areas and rows2 (rows on branch json-speed's
# library) built with those passes and measured, a second build counting the objects made; a changed output is told
here=$(cd "$(dirname "$0")" && pwd); cd "$here/../../data/objects" || exit 1
name=$1; shift; kept=(); [ "$1" != --entry ] || { kept=(--entry); shift; }; shift
for program in ${PROGRAMS:-points points_in cloud cloud_in areas rows2}; do
	begun=$SECONDS
	"$here/native.sh" ${kept[@]+"${kept[@]}"} "$program.full.wasm" "$program.$name" "$@" 2>&1 | tail -3
	took=$((SECONDS - begun))
	"$here/native.sh" ${kept[@]+"${kept[@]}"} --count "$program.full.wasm" "$program.$name.count" "$@" 2>&1 | tail -3
	"$here/measured.sh" "./$program.$name.count" >/dev/null
	echo "$("$here/measured.sh" "./$program.$name") $(grep ^made "$program.$name.count.err"), built in $took s"
	[ -f "$program.base.out" ] && ! cmp "$program.$name.out" "$program.base.out"
done
exit 0
