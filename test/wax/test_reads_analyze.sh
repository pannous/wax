#!/bin/bash
# the wax files of analyze, read by both compilers
exec bash "$(dirname "$0")/reads_part.sh" analyze 'wax/core/analyze/*.wax'
