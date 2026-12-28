#!/usr/bin/env python3
"""Which globals two sets of functions of a module reach, by calls and by the functions the module's table holds."""
import re

INNER = [70, 71, 72, 73, 65, 66, 67, 68, 69]
OUTER = [191, 189, 190, 193]


def functions(text):
    """Each function's name and code by its index."""
    found, at = {}, None
    for line in text.splitlines():
        head = re.match(r"  \((?:func|import .*\(func) (\$\"[^\"]*\"|\$\S+)? ?\(;(\d+);\)", line)
        if head:
            at = int(head[2])
            found[at] = [head[1], ""]
        elif re.match(r"  \(", line):
            at = None
        elif at is not None:
            found[at][1] += line + "\n"
    return found


def main():
    text = open("split.wat").read()
    all_ = functions(text)
    index = {name: i for i, (name, _) in all_.items() if name}
    index.update({str(i): i for i in all_})
    names = lambda code, word: re.findall(word + r" (\$\"[^\"]*\"|\S+)", code)
    globals_by = {}
    halves = []
    for start in INNER, OUTER:
        reached, todo, indirect = set(), list(start), False
        while todo:
            i = todo.pop()
            if i in reached or i not in all_ or (start is OUTER and "carried_" in (all_[i][0] or "")):
                continue
            reached.add(i)
            code = all_[i][1]
            todo += [index[n] for n in names(code, r"\b(?:return_)?call") if n in index]
            if "call_indirect" in code:
                indirect = True
                print("indirect in", all_[i][0])
        used = {g for i in reached for g in names(all_[i][1], r"global\.(?:get|set)")}
        halves.append((reached, used))
        print(len(reached), "functions;", len(used), "globals", sorted(used, key=str)[:80])
    print("inner:", [all_[i][0][2:24] for i in sorted(halves[0][0])])
    print("both reach functions:", [all_[i][0] for i in sorted(halves[0][0] & halves[1][0])])
    print("both use globals:", sorted(halves[0][1] & halves[1][1]))


main()
