#!/bin/bash
# the wax files of extensions, read by both compilers
exec bash "$(dirname "$0")/reads_part.sh" extensions 'wax/extensions/*.wax'
