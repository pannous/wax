#!/bin/bash
# the wax files of testfolders, read by both compilers
exec bash "$(dirname "$0")/reads_part.sh" testfolders ':(glob)test/*/**/*.wax'
