"""instances.py <program.costs> [<class>...]: what typing the library's functions cost, by what an instance depends on:
only library types (one copy serves every program), a class of the program, an unboxed item, a function given"""
import collections, re, sys
from shares import rows, LETTER
classes = re.compile(r"\b(" + "|".join(sys.argv[2:] or ["NoClassNamed"]) + r")\b")
UNBOXED = re.compile(r"list<(int|float|f32|i32|i64|f64|bool)\b|map<[^>]*\b(int|float)\b")
cost, count = collections.Counter(), collections.Counter()
for spent, stage, file, key, written, given in rows(sys.argv[1]):
    if stage != "type" or "programs/" in file: continue
    takes_function = "->" in written or "block" in written or "->" in given
    generic = bool(LETTER.search(written)) or "?" in re.sub(r"\w\?", "", written) or takes_function
    why = ("names the program's class" if classes.search(given) or classes.search(key)
           else "takes a function" if takes_function
           else "one copy for an unboxed item" if generic and UNBOXED.search(given)
           else "generic, library types only" if generic
           else "not generic")
    cost[why] += spent; count[why] += 1
for why, spent in cost.most_common(): print(f"{spent/1e6:8.0f} M {count[why]:5d}  {why}")
