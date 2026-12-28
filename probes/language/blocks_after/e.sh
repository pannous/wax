#!/usr/bin/env bash
# the errors of a draft module in short: each with its first lines and its goal; e.sh <module>
bash "$(dirname "$0")/l.sh" "$1" 400000 | awk '/error/{left=9} /rests on|not made/{print} left>0{print; left--} /⊢/{print; more=4; next} more>0{print; more--}' | cut -c1-330
