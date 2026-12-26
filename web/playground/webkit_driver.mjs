// Headless WebKit, Safari's engine, for test_in_browser.py --webkit, as an iPad in landscape: `node webkit_driver.mjs`, its
// commands and answers the lines of driver_lines.mjs. Needs Playwright (pages.yml: `npm install playwright@…`,
// `npx playwright install webkit`)
import { devices, webkit } from "playwright";
import { answerLines } from "./driver_lines.mjs";

const DEVICE = "iPad Pro 11 landscape";
const COMMAND_SECONDS = 120; // a command not answered by then fails the run loudly
const REPORTED_LEVELS = new Set(["error", "warning", "assert"]);
const FAILED_STATUS = 400;

const browser = await webkit.launch();
const page = await (await browser.newContext(devices[DEVICE])).newPage();
const messages = [];
page.on("console", message => REPORTED_LEVELS.has(message.type()) && messages.push({ level: message.type(), text: message.text(), url: message.location().url }));
page.on("pageerror", error => messages.push({ level: "error", text: error.stack ?? String(error), url: "" }));
page.on("response", response => response.status() >= FAILED_STATUS && messages.push({ level: "error", text: `${response.status()} ${response.statusText()}`, url: response.url() }));

const failing = work => work.catch(failure => `✗ ${failure.message}`);
await answerLines({
	open: url => page.goto(url).then(() => true, () => false),
	eval: expression => failing(page.evaluate(expression).then(value => value === undefined ? "" : JSON.stringify(value))),
	click: selector => failing(page.click(selector).then(() => "")),
	messages: async () => messages.splice(0),
	close: async () => {
		await browser.close();
		process.exit(0);
	},
}, messages, COMMAND_SECONDS);
