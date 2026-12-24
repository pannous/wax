#!/usr/bin/env bash
# every library module compiles alone and the proof vocabulary verifies, as the seed refresh checks them
# (scripts/lib/wax-beside.sh wax_library_compiled, wax_library_verified), by the compiler under test in this test's own
# folder, beside the tree's library
source "$(dirname "$0")/compile.sh"
wax_beside_copied "$tree" "$stage" && wax_seed_linked "$compiler" "$stage" >/dev/null || exit 1
wax_library_compiled "$stage/wax.wasm"
wax_library_verified "$(tools_built)" "$tree"
