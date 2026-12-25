// whether the assistant's Turnstile widget accepts a host: its error code there (110200: host not allowed) or a token
import { chromium } from "playwright";
const SITE_KEY = "0x4AAAAAAFTFLP50fgWUgeS0", WAIT_MS = 20_000;
const browser = await chromium.launch();
for (const url of ["https://wax.pannous.com/candle.svg", "https://wap.pannous.com/candle.svg", "https://example.com/"]) {
	const page = await browser.newPage();
	await page.route(url, route => route.fulfill({ contentType: "text/html", body: "<body><div id=check></div></body>" })); // the host's name, an empty page
	await page.goto(url);
	await page.addScriptTag({ url: "https://challenges.cloudflare.com/turnstile/v0/api.js?render=explicit" });
	const said = await page.evaluate(([sitekey, wait]) => new Promise(done => {
		setTimeout(() => done("nothing said"), wait);
		turnstile.render("#check", { sitekey, callback: () => done("a token"), "error-callback": code => { done(`error ${code}`); return true; } });
	}), [SITE_KEY, WAIT_MS]);
	console.log(`answer of Turnstile on ${new URL(url).host}: ${said}`);
}
await browser.close();
