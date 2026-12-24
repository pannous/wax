#!/usr/bin/env bash
# the given command's output without the traces and the reads known
"$@" 2>&1 | grep -vE 'DBG|known yes$' | cut -c1-1600
