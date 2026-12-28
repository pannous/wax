# compile one draft module; its errors after the known-good head: go1.sh <module> [chars]
bash l.sh "$1" 300000 >"w_$1.txt"; python3 errs.py <"w_$1.txt" | /usr/bin/grep -av "rests on Classical.choice, Quot.sound, propext$\|not explicitly referenced" | head -c "${2:-3500}"
