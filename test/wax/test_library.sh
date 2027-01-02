#!/usr/bin/env bash
# every library module compiles alone and the proof vocabulary verifies, as the seed refresh checks them
# (scripts/lib/wax-beside.sh wax_library_compiled, wax_library_verified), by the compiler under test in this test's own
# folder, beside the tree's library
source "$(dirname "$0")/compile.sh"
wax_beside_copied "$tree" "$stage" && wax_seed_linked "$compiler" "$stage" >/dev/null || exit 1
wax_library_compiled "$stage/wax.wasm"
# a library module made ready starts a function it is given as a task (lib/sound.wax live_loop)
printf '%s\n' 'use tasks' 'started(act: () -> any): Task := go(() => { act() })' >"$stage/lib/starting.wax"
WAX_MADE_READY=" " WAX_NOT_READY=" "
module_made_ready "$stage/wax.wasm" "$stage/lib/starting.wax" " "
compiler="$stage/wax.wasm"
check "a library module made ready starts the function it is given as a task" "$(ran started $'use starting\nuse tasks\njob = started(() => print("a"))\nawait job\nprint "b"')" $'a\nb'
wax_library_verified "$(tools_built)" "$tree"
