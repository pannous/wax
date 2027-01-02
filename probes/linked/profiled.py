"""profiled.py <file.cpuprofile> [<count>]: of the compiles an edit waits for (below given_compiled), the share of the time
spent in each function and what it calls, a function calling itself counted once, and in itself alone"""
import json, sys, collections
profile = json.load(open(sys.argv[1])); shown = int(sys.argv[2]) if len(sys.argv) > 2 else 60
nodes = {n["id"]: n for n in profile["nodes"]}
spent = collections.Counter()
for sample, delta in zip(profile["samples"], profile["timeDeltas"]): spent[sample] += delta
inside, own, total = collections.Counter(), collections.Counter(), 0
stack = [(profile["nodes"][0]["id"], (), False)]
while stack:
    at, above, edited = stack.pop()
    name = nodes[at]["callFrame"]["functionName"]
    edited = edited or name.startswith("given_compiled")
    if edited:
        total += spent[at]; own[name] += spent[at]
        above = above if name in above else above + (name,)
        for each in above: inside[each] += spent[at]
    stack += [(child, above, edited) for child in nodes[at].get("children", [])]
print(f"{total/1e3:.0f} ms in all")
for table in (inside, own):
    print("---", "with what it calls" if table is inside else "itself")
    for name, value in table.most_common(shown if table is inside else 15): print(f"{100*value/total:5.1f} %  {name[:130]}")
