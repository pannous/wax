"""an edit's time to its result on the live playground and on this branch's, in turns: live.py [--safari]. Each page load: the first run of
the program, then two edits of it; each site's own sample of the name"""
import json, statistics, sys, time
sys.path.insert(0, "web/playground")
import test_in_browser as t
SITES = {"live": "https://wax.pannous.com", "next": "http://127.0.0.1:8702"}
PROGRAMS = ["one line", "mandelbrot_canvas", "julia", "counter", "html"]
LOADS, EDITS, LONGEST_MS = 5, 2, 25000
safari = "--safari" in sys.argv
if safari: t.webdriver = t.WEBDRIVERS["--safari"]()
EDIT = """(async () => {
	const code = %s, before = playground.state().stages.length, started = performance.now();
	const done = await Promise.race([Promise.resolve(playground.runCode(code)).then(() => true), new Promise(end => setTimeout(end, %d))]);
	const shown = performance.now() - started, stages = playground.state().stages.slice(before);
	const from = stages.findLast(({stage}) => stage.startsWith("evaluating run ")), to = stages.findLast(({stage}) => stage === "running the compiled program");
	const text = (document.getElementById("result")?.textContent || document.getElementById("rendered")?.shadowRoot?.textContent || document.getElementById("diagnostics")?.textContent || "").trim().slice(0, 60);
	return JSON.stringify([done ? shown : null, from && to ? to.at - from.at : null, stages.some(({stage}) => stage.includes("page's compile")), text]);
})()"""
times = {}
for load in range(LOADS):
	for program in PROGRAMS:
		for site, address in SITES.items():
			t.open_page(f"{address}/?no_stale_reload=1&load={load}"); t.wait_for_isolation()
			for _ in range(60):
				if t.browser("eval", "Boolean(window.playground && playground.state().ready === 'ready' && !playground.state().showing)") == "true": break
				time.sleep(0.5)
			time.sleep(6)  # the page's own first program and its warm-up are through
			source = None if program == "one line" else json.loads(t.browser("eval", f"playground.exampleSource({json.dumps(program)})"))
			for edit in range(1 + EDITS):
				code = f'print "hello {load}{edit}"' if source is None else f"{source}\n# {load}{edit}\n"
				said = t.browser("eval", EDIT % (json.dumps(code), LONGEST_MS))
				try: shown, compiled, on_page, text = json.loads(json.loads(said))
				except Exception: print("no answer", site, program, edit, said); continue
				times.setdefault((program, "first" if edit == 0 else "later", site), []).append((shown, compiled, on_page))
				print(site, program, edit, shown and round(shown), compiled, "on the page" if on_page else "", repr(text), flush=True)
				t.browser("eval", "playground.stopAnimation?.(); 1")
				time.sleep(1.5)
median = lambda values: round(statistics.median(values)) if values else None
for (program, which, site), runs in sorted(times.items()):
	print(f"RESULT {program:8} {which} {site:4} to the result {median([r[0] for r in runs if r[0] is not None])} ms, compile {median([r[1] for r in runs if r[1] is not None])} ms, n {sum(r[0] is not None for r in runs)}/{len(runs)}, on the page {sum(r[2] for r in runs)}")
print("VERSIONS", t.browser("eval", "JSON.stringify(PLAYGROUND_VERSION)"))
if safari: t.webdriver.command("close")
