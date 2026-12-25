#!/bin/bash
# the wax files of lib, read by both compilers
exec bash "$(dirname "$0")/reads_part.sh" lib 'lib/*.wax'
