#!/usr/bin/env bash
# the errors and traced goals of a draft module, their contexts left out: g.sh <module> [lines of each goal]
timeout 300 bash "$(dirname "$0")/l.sh" "$1" 400000 | awk -v n="${2:-30}" '/error/{left=7} /not made/{print} left>0{print; left--} /⊢/{print; more=n; next} /^[a-z_]*\.lean:/{more=0} more>0{print; more--}' | cut -c1-260
