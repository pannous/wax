#!/usr/bin/env bash
# m.sh without the panics' backtraces and hints
bash "$(dirname "$0")/m.sh" "$@" | awk '/error/ || !/^[0-9]+ +lib|^backtrace|^$|Hint|\[apply\]|linter/' | cut -c1-300
