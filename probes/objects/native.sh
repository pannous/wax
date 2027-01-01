#!/usr/bin/env bash
# probes/objects/native.sh [--entry] [--count | --apart] <program.full.wasm> <executable> [<wasm-opt pass>…]
# a linked module (wax build --wasm) trimmed, written as C and compiled as wax build does, with other passes to try
# (default: linking.wax TRIMMED). --entry: only what the C entry calls is kept, not the program's own exports
# --count: the executable tells at its end the objects and bytes it made, its collections, and the places (the function
# and the size of a record, 0 for an array) that made most
# --apart: making an object is a call of its own, so a profiler sees it; symbols are kept
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); tree=$here/../..; native=$tree/wax/extensions/native
source "$native/wabt.sh"
FEATURES="--all-features --disable-compact-imports --disable-custom-descriptors"
UNREAD_DROPPED="--ignore-implicit-traps --vacuum --remove-unused-module-elements"
INLINED_SIZE=700 # branch native-written-in-place, build.sh
ENTRY_NAMES='main memory finished() host_word'
entry="" variant=""
while [[ ${1-} == --entry || ${1-} == --count || ${1-} == --apart ]]; do case $1 in --entry) entry=1 ;; *) variant=$1 ;; esac; shift; done
full=$1 executable=$2; shift 2
[ $# -gt 0 ] || set -- -O2 --closed-world
wabt=$KEPT_FOLDER/$WABT_RELEASE
building=$executable.build; rm -rf "$building"; mkdir -p "$building/include"; building=$(cd "$building" && pwd)
python3 - "$full" "${full%.full.wasm}.mod.wasm" "$building/kept.json" "${entry:+$ENTRY_NAMES}" <<'P'
import json, subprocess, sys, re
def exports(path):
	text = subprocess.run(["wasm-dis", "--all-features", path, "-o", "-"], capture_output=True, text=True).stdout
	return re.findall(r'^ \(export "((?:[^"\\]|\\.)*)"', text, re.M)
full, module, kept, entry = sys.argv[1:]
decode = lambda name: re.sub(rb'\\([0-9a-f]{2})', lambda m: bytes([int(m[1], 16)]), name.encode()).decode()
present = [decode(n) for n in exports(full)]
wanted = entry.split(" ") if entry else [decode(n) for n in exports(module)] + ["finished()"]
json.dump([{"name": n, "export": n, "root": True} for n in present if n in wanted], open(kept, "w"))
P
wasm-metadce $FEATURES -g "$full" --graph-file "$building/kept.json" -o "$building/p.wasm" >/dev/null
wasm-opt $FEATURES -g "$@" "$building/p.wasm" -o "$building/p.wasm"
wasm-opt $FEATURES -g $UNREAD_DROPPED "$building/p.wasm" -o "$building/p.wasm"
cp "$building/p.wasm" "$executable.wasm"
"$wabt/bin/wasm2c" --enable-gc "$building/p.wasm" -n program -o "$building/program.c"
awk -f "$native/glue.awk" "$building/program.h" >"$building/glue.c"
runtime=$wabt/share/wabt/wasm2c
flags="-O2 -std=gnu2x -ffunction-sections -fdata-sections -I$building -I$building/include -I$runtime -I$wabt/include -I$tree/lib"
trap 'rm -rf "$building"' EXIT
link="-Wl,-dead_strip -Wl,-stack_size,0x10000000 -rdynamic"
[ "$variant" != --apart ] || sed 's/^static inline void\* wasm_rt_gc_allocate(/__attribute__((noinline)) static void* wasm_rt_gc_allocate(/' "$wabt/include/wasm-rt-gc.h" >"$building/include/wasm-rt-gc.h"
[ "$variant" != --count ] || {
	cat "$wabt/include/wasm-rt-gc.h" - >"$building/include/wasm-rt-gc.h" <<'C'
#ifndef MADE_SITES
#define MADE_SITES
typedef struct made_site { const char* function; uint64_t size, count, bytes; struct made_site* next; } made_site;
extern made_site* made_sites;
#define MADE(record_size, all) static made_site site; if (!site.count++) { site.function = __func__; site.size = record_size; site.next = made_sites; made_sites = &site; } site.bytes += all;
#define wasm_rt_gc_allocate(heap, size, type) ({ MADE(size, size) wasm_rt_gc_allocate(heap, size, type); })
#define wasm_rt_gc_allocate_array(heap, length, element, type) ({ uint32_t made_length = length; MADE(0, 9 + (uint64_t)made_length * (element)) wasm_rt_gc_allocate_array(heap, made_length, element, type); })
#endif
C
	cat >"$building/counted.c" <<'C'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef struct made_site { const char* function; uint64_t size, count, bytes; struct made_site* next; } made_site;
made_site* made_sites;
uint64_t collections_count;
enum { SITES_TOLD = 1000 };
__attribute__((destructor)) static void told(void) {
	uint64_t count = 0, bytes = 0;
	for (made_site* at = made_sites; at; at = at->next) count += at->count, bytes += at->bytes;
	fprintf(stderr, "made %llu objects, %llu bytes, %llu collections\n", count, bytes, collections_count);
	for (int told = 0; told < SITES_TOLD; told++) {
		made_site* most = made_sites;
		for (made_site* at = made_sites; at; at = at->next) if (at->count > most->count) most = at;
		if (!most || !most->count) return;
		fprintf(stderr, "site %llu objects of %llu bytes in %s\n", most->count, most->size, most->function);
		most->count = 0;
	}
}
C
	}
flags="$flags -fvisibility=hidden"; [ -n "$variant" ] || link="$link -Wl,-x"
cp "$runtime/wasm-rt-gc-impl.c" "$building/gc.c"
[ "$variant" != --count ] || { sed 's/^static void clear_marks(heap_t\* heap) {/extern uint64_t collections_count;\n&\n  collections_count++;/; s/^  heap->budget = (int64_t)(live_bytes.*/&\n  fprintf(stderr, "live %llu MB after a collection\\n", (unsigned long long)live_bytes >> 20);/' "$runtime/wasm-rt-gc-impl.c" >"$building/gc.c"; }
for part in impl mem-impl exceptions-impl; do cc $flags -c "$runtime/wasm-rt-$part.c" -o "$building/$part.o"; done
cc $flags -c "$building/gc.c" -o "$building/gc.o"
cc $flags -mllvm -inline-threshold=$INLINED_SIZE -c "$building/program.c" -o "$building/program.o"
cc ${flags/-fvisibility=hidden/} -c "$native/program.c" -o "$building/entry.o"
[ "$variant" != --count ] || cc -c "$building/counted.c" -o "$building/counted.o"
cc -O2 $link -o "$executable" "$building"/*.o -lm
rm -rf "$building"
