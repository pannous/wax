#!/usr/bin/env python3
"""How often a picture painted once stays blank on Firefox's screen: once.py <page> <times> <folder> <before> <sample>…
each time opened fresh, then chosen again after the sample <before>"""
import io, pathlib, sys, time
from PIL import Image
from selenium import webdriver

page, times, folder, before, *samples = sys.argv[1:]
out = pathlib.Path(folder); out.mkdir(parents=True, exist_ok=True)
options = webdriver.FirefoxOptions()
options.add_argument("--headless")
for name in ("dom.webgpu.enabled", "gfx.webgpu.ignore-blocklist"): options.set_preference(name, True)
browser = webdriver.Firefox(options=options)
browser.set_window_size(1440, 900)
browser.set_script_timeout(120)
CHOOSE = 'const done = arguments[1]; playground.chooseExample(arguments[0]).then(() => done(1))'


def colors(sample, way, turn):
	"""how many colors the canvas shows on the screen and when copied"""
	time.sleep(1.5)
	canvas = browser.execute_script('return [...document.querySelectorAll("#paintings canvas")].at(-1)')
	if not canvas: return "no canvas"
	shot = canvas.screenshot_as_png
	(out / f"{sample}-{way}-{turn}.png").write_bytes(shot)
	copied = browser.execute_script("""const c = arguments[0], k = document.createElement("canvas"); k.width = c.width; k.height = c.height; const g = k.getContext("2d");
		g.drawImage(c, 0, 0); return new Set(new Uint32Array(g.getImageData(0, 0, k.width, k.height).data.buffer)).size""", canvas)
	return f"{len(Image.open(io.BytesIO(shot)).convert('RGB').getcolors(1 << 24))}/{copied}"


for sample in samples:
	fresh, switched = [], []
	for turn in range(int(times)):
		browser.get("about:blank"); browser.get(f"{page}#{sample}")
		started = time.time()
		while time.time() - started < 60 and not browser.execute_script('return !!document.querySelector("#paintings canvas") && document.getElementById("status").textContent !== "running…"'): time.sleep(0.3)
		fresh.append(colors(sample, "fresh", turn))
		browser.execute_script("playground.chooseExample(arguments[0])", before); time.sleep(4)
		browser.execute_script("playground.stopAnimation()"); time.sleep(0.5)
		browser.execute_async_script(CHOOSE, sample)
		switched.append(colors(sample, "switched", turn))
	print(sample, "fresh (screen/copied colors):", *fresh, "| switched:", *switched, flush=True)
browser.quit()
