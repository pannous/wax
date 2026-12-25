#!/bin/bash
# the wax files of core, read by both compilers
exec bash "$(dirname "$0")/reads_part.sh" core 'wax/core/*.wax' ':!wax/core/analyze'
