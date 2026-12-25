#!/bin/bash
# the wax files of tests, read by both compilers
exec bash "$(dirname "$0")/reads_part.sh" tests ':(glob)test/*.wax'
