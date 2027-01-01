"""medians over the measuring jobs' logs, in ms: sum.py <log>…  Per page and sample the edit to its picture (or its report),
the compile in it and whether a waiting compiler made it, the preparing, the repeats in one worker and the memory"""
import re, statistics, sys
values = {}
def add(*key, value): values.setdefault(key, []).append(value)
for log in sys.argv[1:]:
	site = sample = None
	edited = False
	for line in open(log):
		if found := re.search(r"split-site (\w+)$", line.rstrip()): site = found[1]
		elif found := re.search(r"split: chromium \S+ (.*)$", line.rstrip()): sample, edited = found[1], False
		elif not site: continue
		elif "split: edited" in line: edited, ended = True, False
		elif found := re.search(r"split: repeated in one worker: ([\d ]+) ms", line):
			for each in found[1].split()[1:]: add(sample, "repeated", site, value=int(each))
		elif found := re.search(r"split: memory (\d+) MB", line): add(sample, "memory MB", site, value=int(found[1])); edited = False
		elif edited and (found := re.search(r"\s(-?\d+) w\w+ (.*?)(?: \((\d+) ms\))?(?: (\{.*))?$", line.rstrip())):
			at, name, took, more = found.groups()
			if name == "next compiler waits": add(sample, "preparing", site, value=int(took))
			elif name == "compile": add(sample, "compile by a waiting compiler" if '"waited":true' in more else "compile", site, value=int(took))
			elif not ended and name in ("gpu done 1", "page hears report") and ("julia" not in sample or name == "gpu done 1"): ended = True; add(sample, "edit to " + ("picture" if "julia" in sample else "report"), site, value=int(at))
for (sample, step, site), all in sorted(values.items()):
	print(f"{sample:22} {step:32} {site:7} {statistics.median(all):7.0f}  {min(all)}-{max(all)}  of {len(all)}")
