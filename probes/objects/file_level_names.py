"""The bound of making file-level names locals: file_level_names.py <module.wasm> <out.wasm>: each global that only the
start function reads or writes, and that is no import, becomes a local of it, holding at first what the global held."""
import re, subprocess, sys
FEATURES = ["--all-features", "--disable-compact-imports", "--disable-custom-descriptors"]
START = "$warp/start"
given, out = sys.argv[1:]
wat = subprocess.run(["wasm-opt", *FEATURES, "-g", "-S", given, "-o", "-"], capture_output=True, text=True, check=True).stdout
parts = re.split(r"(?m)^(?= \()", wat)
NAME = r'(\$"(?:[^"\\]|\\.)*"|\$[^\s()]+)'
name_of = lambda part: (re.match(r" \(\w+ " + NAME, part) or [None, None])[1]
uses = lambda part: set(m[1] for m in re.finditer(r"\(global\.[gs]et " + NAME, part))
start = next(at for at, part in enumerate(parts) if part.startswith(" (func") and name_of(part) == START)
elsewhere = set().union(*(uses(part) for at, part in enumerate(parts) if at != start))
held = {}
for part in parts:
	if part.startswith(" (global") and name_of(part) in uses(parts[start]) - elsewhere:
		declared = re.match(r" \(global " + NAME + r" \(mut ((?:\([^()]*(?:\([^()]*\))?[^()]*\)|\S+))\) ([\s\S]*)\)\s*$", part)
		if declared: held[declared[1]] = (declared[2], declared[3])
parts = [p for p in parts if not (p.startswith(" (global") and name_of(p) in held)]
parts = [p for p in parts if not (p.startswith(" (export") and any(f"(global {n})" in p for n in held))]
start = next(at for at, part in enumerate(parts) if part.startswith(" (func") and name_of(part) == START)
body = re.sub(r"\(global\.([gs]et) " + NAME, lambda m: f"(local.{m[1]} {m[2]}" if m[2] in held else m[0], parts[start])
lines = body.split("\n")
at = 1
while lines[at].lstrip().startswith("(local "): at += 1
lines[at:at] = [f"  (local {n} {t})" for n, (t, _) in held.items()] + [f"  (local.set {n} {v})" for n, (_, v) in held.items()]
parts[start] = "\n".join(lines)
open(out + ".wat", "w").write("".join(parts))
subprocess.run(["wasm-opt", *FEATURES, "-g", out + ".wat", "-o", out], check=True)
print(f"{len(held)} of {sum(p.startswith(' (global') for p in parts) + len(held)} globals became locals")
