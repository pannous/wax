"""shares.py <program.costs>: what the functions a compile typed and wrote cost, by why the library could not give them
compiled: their file, their written parameter types and what they call (counted.sh writes the costs)"""
import sys, re, collections
def rows(path):
    for line in open(path, errors="replace"):
        if line.startswith("F\t"):
            parts = line.rstrip("\n").split("\t")[1:] + [""] * 4
            yield (int(parts[0]), *parts[1:6])
LETTER = re.compile(r"\b[A-Z]\b")
def kind(file, key, written, given, program):
    if "programs/" in file: return "the program's own"
    name = key.split(" ", 1)[-1]
    if "(" in name.split(":")[0] and not written.strip("[]"): return "dispatcher"
    if file == "": return "written by typing"
    if "->" in written or "block" in written: return "takes a function or block"
    if LETTER.search(written): return "has a letter"
    if "?" in re.sub(r"\w\?", "", written): return "a parameter without a type"
    if "any" in written: return "takes an any"
    return "every type settled"
if __name__ == "__main__":
    total = collections.Counter(); count = collections.Counter(); each = []
    emits = collections.Counter()
    for cost, stage, file, key, written, given in rows(sys.argv[1]):
        if stage == "type":
            k = kind(file, key, written, given, 0); total[k] += cost; count[k] += 1; each.append((cost, k, file.split("/")[-1], key, written[:60], given[:90]))
        elif stage == "emit": emits["program" if "programs/" in file else "library"] += cost; count["emit " + ("program" if "programs/" in file else "library")] += 1
        else: total["outside any function: " + stage] += cost
    for k, v in total.most_common(): print(f"{v/1e6:9.0f} M {count[k]:5d}  {k}")
    for k, v in emits.items(): print(f"{v/1e6:9.0f} M {count['emit '+k]:5d}  written: {k}")
    for row in sorted(each, reverse=True)[:int(sys.argv[2]) if len(sys.argv) > 2 else 25]: print(f"{row[0]/1e6:8.1f} M", *row[1:], sep=" | ")
