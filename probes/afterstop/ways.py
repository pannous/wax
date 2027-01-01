#!/usr/bin/env python3
"""After which steps a picture painted once stays blank in Firefox: ways.py <page> <times> <sample>…"""
import sys, time
from selenium import webdriver

page, times, *samples = sys.argv[1:]
options = webdriver.FirefoxOptions()
options.add_argument("--headless")
for name in ("dom.webgpu.enabled", "gfx.webgpu.ignore-blocklist"): options.set_preference(name, True)
browser = webdriver.Firefox(options=options)
browser.set_window_size(1440, 900)
browser.set_script_timeout(120)
CANVAS = '[...document.querySelectorAll("#paintings canvas")].at(-1)'


def choose(sample): browser.execute_async_script('const done = arguments[1]; playground.chooseExample(arguments[0]).then(() => done(1))', sample)
def plays(sample, seconds=4): browser.execute_script("playground.chooseExample(arguments[0])", sample); time.sleep(seconds)
def stops(wait=0.5): browser.execute_script("playground.stopAnimation()"); time.sleep(wait)
def colors():
	return browser.execute_script(f"""const c = {CANVAS}; if (!c) return "none"; const k = document.createElement("canvas"); k.width = c.width; k.height = c.height; const g = k.getContext("2d");
		g.drawImage(c, 0, 0); return new Set(new Uint32Array(g.getImageData(0, 0, k.width, k.height).data.buffer)).size""")
def watched(sample):
	"""the colors right after the run, 2 s later and after the canvas is put into the page anew"""
	choose(sample)
	seen = [colors()]; time.sleep(2); seen.append(colors())
	browser.execute_script(f"const c = {CANVAS}, home = c?.parentNode; if (c) {{ c.remove(); home.append(c); }}"); time.sleep(0.5)
	return "/".join(map(str, [*seen, colors()]))


WAYS = {
	"after hello": lambda sample: (choose("hello"), watched(sample))[-1],
	"again after itself": lambda sample: (choose(sample), watched(sample))[-1],
	"after julia, which ends itself": lambda sample: (choose("julia"), watched(sample))[-1],
	"rings stopped, at once": lambda sample: (plays("rings"), stops(0), watched(sample))[-1],
	"rings stopped, 6 s later": lambda sample: (plays("rings"), stops(6), watched(sample))[-1],
	"rings playing, not stopped": lambda sample: (plays("rings"), watched(sample))[-1],
	"rings stopped, twice": lambda sample: (plays("rings"), stops(), watched(sample), watched(sample))[-1],
	"raylib_circle stopped (no GPU)": lambda sample: (plays("raylib_circle"), stops(), watched(sample))[-1],
}
for sample in samples:
	for way, seen in WAYS.items():
		answers = []
		for _ in range(int(times)):
			browser.get("about:blank"); browser.get(page); time.sleep(3)
			try: answers.append(seen(sample))
			except Exception as failure: answers.append(type(failure).__name__)
		print(f"{sample} {way}:", *answers, flush=True)
browser.quit()
