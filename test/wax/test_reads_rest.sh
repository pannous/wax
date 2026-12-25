#!/bin/bash
# the wax files of rest, read by both compilers
exec bash "$(dirname "$0")/reads_part.sh" rest 'wax/*.wax' ':!wax/core' ':!wax/extensions' ':!wax/prove' ':!wax/laws'
