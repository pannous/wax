"""each edit by its own compile and picture, in ms: per_edit.py <log>…"""
import re, statistics as st, sys
rows = {}
for log in sys.argv[1:]:
	site = sample = None; edits = []; order = 0
	def close(e):
		if not e: return
		key, steps = e
		mine = [s for s in steps if s[1] == "compile" and s[0] > min((x[0] for x in steps if x[1] == "evaluating"), default=0)]
		seen = next((s for s in steps if s[1] == "evaluating"), None)
		if not mine: rows.setdefault(key, []).append(None); return
		c = mine[-1]; end = next((s for s in steps if s[1] in ("gpu done 1", "page hears gpu canvas", "page hears report") and s[0] >= c[0]), None)
		done = next((s for s in steps if s[1] == "gpu done 1" and s[0] >= c[0]), None)
		rows.setdefault(key, []).append((seen[0] if seen else None, c[0], (done or end or (None,))[0], c[2], '"waited":true' in (c[3] or "")))
	e = None
	for l in open(log):
		l = l.rstrip()
		if m := re.search(r"split-site (\w+)$", l): close(e); e = None; site = m[1]
		elif m := re.search(r"split: chromium \S+ (.*)$", l): close(e); e = None; sample = m[1]; order = 0
		elif not site: continue
		elif "split: edited" in l: close(e); order += 1; e = ((sample, order, site), [])
		elif l.startswith("split"): close(e); e = None
		elif e and (m := re.match(r"\s*(-?\d+) w\w+ (.*?)(?: \((\d+) ms\))?(?: (\{.*))?$", l)): e[1].append((int(m[1]), m[2], m[3] and int(m[3]), m[4]))
	close(e)
med = lambda v: f"{st.median(v):5.0f}" if v else "    -"
for (sample, order, site), v in sorted(rows.items()):
	g = [x for x in v if x]
	print(f"{sample:15} edit {order} {site:6} n {len(g)}/{len(v)} seen {med([x[0] for x in g if x[0] is not None])} compiled at {med([x[1] for x in g])} picture {med([x[2] for x in g if x[2]])} compile {med([x[3] for x in g])} waited {sum(x[4] for x in g)}")
