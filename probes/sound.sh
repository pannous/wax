#!/usr/bin/env bash
# probes/sound.sh <compiler folder> <folder>: programs using small modules, compiled ready-made and from source: the two print the same
cd "$2" || exit 1
for lib in shapes middle count left right; do wax "$1/wax1.wasm" --ready ${lib}_lib.wax ${lib}_lib.wasm || echo "FAILS $lib"; done
for name in one_class own_any generic state; do
	for way in "" .source; do
		wax "$1/wax1.wasm" $name$way.wax $name$way.wasm >$name$way.out 2>&1 && wax --seconds 20 $name$way.wasm >$name$way.out 2>&1
	done
	if cmp -s $name.out $name.source.out; then echo "same $name"; else echo "DIFFERS $name"; diff $name.out $name.source.out; fi
	cat $name.source.out
done
