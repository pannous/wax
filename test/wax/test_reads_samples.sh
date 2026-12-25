#!/bin/bash
# the wax files of samples, read by both compilers
exec bash "$(dirname "$0")/reads_part.sh" samples 'samples/*.wax'
