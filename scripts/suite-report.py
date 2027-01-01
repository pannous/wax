"""The report of a cloud run of wax's tests (.github/workflows/suite.yml), from what its runners left behind:
suite-report.py <outputs> <planned> <absent> <baseline> <known reds> <commit line> <results> <report>

outputs: the folder of the tests' outputs; planned: the tests meant to run, a path per line; absent: what run.sh said of
areas without a test; baseline: main's test/results.txt; known reds: the tree's test/reds.txt.
Writes all outputs in one file, its sum last, and the report; prints the sum."""
import pathlib
import re
import sys

ENDED = "— ran to its end"  # the last line of a test's output once it ran through (test/wax/run.sh)
MARKS = {"✓": "✓", "✗": "✗", "⊘": "⊘ skipped"}
LINE_LENGTH = 300
PASSING_SHOWN = 20


def key(test):
    """A test's name in the outputs: a script folder's under wax/ (test_key in test/wax/run.sh)."""
    path = pathlib.PurePath(test)
    return ("wax/" if path.parent.name == "wax" else "") + path.name


def check(line):
    """A check's name without its mark, the system it is red on, and the values got and expected."""
    return re.sub(r": got .*|, expected.*|\[[A-Za-z]+\] ?", "", line.removeprefix("✗ ").removeprefix("✓ "))


def read(path):
    return pathlib.Path(path).read_text(errors="replace").splitlines() if pathlib.Path(path).is_file() else []


def checks(lines, mark):
    return {check(line): line for line in lines if line.startswith(mark)}


def section(title, lines):
    return [f"\n## {title} ({len(lines)})"] + [line[:LINE_LENGTH] for line in lines or ["none"]]


outputs, planned, absent, baseline, known_reds, commit, results, report = sys.argv[1:]
tests = sorted(map(key, read(planned)), key=lambda name: (name.startswith("wax/"), name))
output = {name: read(f"{outputs}/{name}.txt") for name in tests}
lines = [line for name in tests for line in output[name]]
unrun = [name for name in tests if not any(line[:1] in MARKS for line in output[name])]
cut = [name for name in tests if name not in unrun and ENDED not in output[name] and "⊘" not in output[name][0]]
summary = "wax tests: " + ", ".join(f"{sum(line.startswith(mark) for line in lines)} {shown}" for mark, shown in MARKS.items()) + f" in {len(tests)} tests"

red, green = checks(lines, "✗"), checks(lines, "✓")
base = read(baseline)
base_red, known = checks(base, "✗"), {re.sub(r"^(\[\w+\] )?[^:]*: ", "", line) for line in read(known_reds)}
failing = [red[name] + (" [listed in test/reds.txt]" if name in known else "") for name in sorted(red.keys() - base_red.keys())]
passing = [green[name] for name in sorted(green.keys() & base_red.keys() - red.keys())]

missing = read(absent)
verdict = ["UNFINISHED: no verdict"] if not tests or len(unrun) == len(tests) else \
    ["INCOMPLETE: " + "; ".join(missing + unrun + cut)] if missing or unrun or cut else []
pathlib.Path(results).write_text("\n".join(lines + [summary]) + "\n")
pathlib.Path(report).write_text("\n".join(
    verdict + ["# Cloud tests", f"- Branch: {commit}", f"- Summary: {summary}",
               f"- Baseline, main's test/results.txt: {next((line for line in reversed(base) if line.startswith('wax tests: ')), 'none')[:LINE_LENGTH]}"]
    + section("Newly failing", failing) + section("Newly passing", passing[:PASSING_SHOWN])
    + section("Not run", missing + unrun) + section("Cut short", cut) + section("Tests run", [name for name in tests if name not in unrun])) + "\n")
print(summary)
