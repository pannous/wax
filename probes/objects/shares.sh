#!/usr/bin/env bash
# probes/objects/shares.sh <executable built --apart>…: the share of a run's samples in making objects, in collecting
# and in everything else, and the functions most samples are in
for run in "$@"; do
	"$run" >/dev/null & pid=$!
	sleep 0.3
	sample $pid 4 1 -mayDie -file "$run.sample" >/dev/null 2>&1
	kill $pid 2>/dev/null; wait $pid 2>/dev/null
	echo "--- $(basename "$run")"
	awk '/^Sort by top of stack/{on=1; next} /^$/{if(on==2) exit} on && NF>1{on=2; n=$NF; name=$0; sub(/^ +/,"",name); sub(/  .*/,"",name); all+=n;
		if (name ~ /^wasm_rt_gc_allocate/) made+=n; else if (name ~ /^(mark|push|find_object|wasm_rt_gc_|take_run|clear_marks|prepare_sweep|allocate_blocks|find_free|add_|collect|overwrite|is_)|madvise|memset|bzero/) gc+=n;
		top[++k]=n " " substr(name,1,110)} END{printf "samples %d: making %.1f%%, collecting %.1f%%, rest %.1f%%\n", all, 100*made/all, 100*gc/all, 100*(all-made-gc)/all; for(i=1;i<=12&&i<=k;i++) print "  " top[i]}' "$run.sample"
done
