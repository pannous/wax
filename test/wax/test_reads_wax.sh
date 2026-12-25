#!/bin/bash
# the wax files of wax, read by both compilers
exec bash "$(dirname "$0")/reads_part.sh" wax 'wax/*.wax'
