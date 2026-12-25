#!/bin/bash
# the wax files of prove, read by both compilers
exec bash "$(dirname "$0")/reads_part.sh" prove 'wax/prove/*.wax' 'wax/laws/*.wax'
