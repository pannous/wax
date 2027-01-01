#!/usr/bin/env python3
"""What Firefox's screen shows of a sample before and after Stop on the live page: afterstop.py <page> <folder> <sample>…"""
import pathlib, sys, time
from selenium import webdriver

page, folder, *samples = sys.argv[1:]
out = pathlib.Path(folder); out.mkdir(parents=True, exist_ok=True)
options = webdriver.FirefoxOptions()
options.add_argument("--headless")
for name in ("dom.webgpu.enabled", "gfx.webgpu.ignore-blocklist"): options.set_preference(name, True)
browser = webdriver.Firefox(options=options)
browser.set_window_size(1440, 900)
CANVAS = '[...document.querySelectorAll("#paintings canvas"), ...(document.getElementById("rendered").shadowRoot?.querySelectorAll("canvas") ?? [])].at(-1)'
for sample in samples:
	browser.get("about:blank"); browser.get(f"{page}#{sample}")
	started = time.time()
	while time.time() - started < 120 and not browser.execute_script(f"return !!{CANVAS}"): time.sleep(0.5)
	time.sleep(8)
	for moment in ("running", "stopped", "later"):
		if moment == "stopped": print(sample, "button:", browser.execute_script('const run = document.getElementById("run"), said = run.textContent; run.click(); return said'))
		if moment != "running": time.sleep(2)
		browser.save_screenshot(str(out / f"{sample}-{moment}.png"))
		print(sample, moment, browser.execute_script('return document.getElementById("value").textContent.slice(0, 80) + " | " + document.getElementById("status").textContent'), flush=True)
browser.quit()
