# scripts/lib/stamp.sh: the build stamp a compiler carries (sourced by scripts/refresh-seed.sh, scripts/install.sh and packaging/release.sh)
# stamped <compiler> <commit>: the custom section wax.build appended to it, of lines: the tree's commit, when it was built
# (`wax version` shows it, wax/extensions/native/commands.wax; as warp's stamp, core/native/warp.warp stamped)
stamped() {
	python3 - "$1" "$2" "$(date '+%Y-%m-%d %H:%M')" <<'PY'
import sys
path, commit, built = sys.argv[1:]
name = b"wax.build"
payload = bytes([len(name)]) + name + f"{commit}\n{built}".encode()
size, leb = len(payload), bytearray()
while True:
    byte, size = size & 127, size >> 7
    leb.append(byte | (128 if size else 0))
    if not size:
        break
open(path, "ab").write(b"\0" + bytes(leb) + payload)
PY
}
