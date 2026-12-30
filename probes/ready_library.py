"""ready_library.py <lib folder>: a scratch library made fit to be compiled module by module: a C function gpu.wax
declares as c.wax or foreign.wax does is left to theirs, and window_state.wax, which window.wax and it use each other, is
joined into window.wax"""
import re, sys
from pathlib import Path
library = Path(sys.argv[1])
DECLARED = re.compile(r"^(\w+)\(.*\).* from '\w+'$")
native = library / "host/native"
def declared(file): return {m[1] for m in map(DECLARED.match, file.read_text().splitlines()) if m}
gpu = native / "gpu.wax"
theirs = declared(library / "c.wax") | declared(library / "foreign.wax")
lines = gpu.read_text().splitlines()
twice = [l for l in lines if (m := DECLARED.match(l)) and m[1] in theirs]
print("left to c.wax:", twice)
gpu.write_text("\n".join(l for l in lines if l not in twice) + "\n")
window, state = native / "window.wax", library / "host/window_state.wax"
kept = lambda file, use: "\n".join(l for l in file.read_text().splitlines() if l.strip() != use)
window.write_text(kept(window, "use lib.host.window_state") + "\n" + kept(state, "use lib.host.native.window") + "\n")
state.write_text("use lib.host.native.window\n")
