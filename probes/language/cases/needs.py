#!/usr/bin/env python3
"""The modules between a changed one and the ones wanted, in the order they import: needs.py <changed> <wanted>..."""
import re, sys
from pathlib import Path

FOLDER = Path(__file__).parent / "wasm"


def imports(module):
    path = FOLDER / f"{module}.lean"
    return re.findall(r"^import (\S+)", path.read_text(), re.M) if path.exists() else []


def main():
    changed, *wanted = sys.argv[1:]
    order, touched = [], {changed: True}

    def visit(module):
        if module not in touched:
            touched[module] = any([visit(needed) for needed in imports(module)])
            if touched[module]:
                order.append(module)
        return touched[module]

    for module in wanted:
        visit(module)
    print(changed, *order)


main()
