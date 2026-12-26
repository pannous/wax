// The commands test_in_browser.py gives a browser driver (firefox_driver.mjs, webkit_driver.mjs): one JSON5 command per
// line on stdin (single quotes, comments, trailing commas; a line of only a comment is skipped), one JSON answer per
// line on stdout:
//   ["open", url] → true once loaded · ["eval", js] → the value as agent-browser prints it (JSON text)
//   ["click", selector] → "" once clicked, a real pointer click (the user's gesture)
//   ["messages"] → the console errors and warnings and failed requests since the last ask, workers included
//   ["close"] → quits
// A command still unanswered after `commandSeconds` answers {"timeout": what, the page's state and console}
import { createInterface } from "node:readline";

const STATE_SECONDS = 10; // for the page's state, asked after such a timeout
const sleep = milliseconds => new Promise(done => setTimeout(done, milliseconds));

// what the page was doing when a command got no answer: where it is, whether it is isolated, the playground's status
const PAGE_STATE = `({ address: location.href, loaded: document.readyState, isolated: self.crossOriginIsolated,
	controlled: !!navigator.serviceWorker?.controller, status: document.getElementById("status")?.textContent,
	loading: document.getElementById("loading")?.hidden === false ? document.getElementById("loading").textContent : "",
	playground: window.playground?.state?.() })`;
const unanswered = seconds => sleep(seconds * 1000).then(() => `no answer in ${seconds} s`);

// a JSON5 value (user: no more JSON's quoting and missing comments for what people write): JSON5 is a subset of
// JavaScript's literals, so the line is read as one; stdin is the driver's own caller, trusted like its scripts
const json5Value = text => new Function(`"use strict"; return (${text}\n);`)();
const isBlank = line => /^\s*(\/\/.*)?$/.test(line);

// the driver's `commands` answer stdin's lines until it ends; `messages` is the console kept so far
export async function answerLines(commands, messages, commandSeconds) {
	// the command's answer, or {timeout} naming it, the page's state and its console when none came in time
	// (a cold runner's first example once waited forever)
	const answeredInTime = (answer, line) => Promise.race([answer, sleep(commandSeconds * 1000).then(async () => {
		const state = await Promise.race([commands.eval(PAGE_STATE), unanswered(STATE_SECONDS)]);
		const logged = messages.splice(0).map(({ level, text, url }) => `${level}: ${text}${url ? ` (${url})` : ""}`);
		return { timeout: `no answer to ${line.slice(0, 200)} in ${commandSeconds} s; the page: ${state}; its console: ${JSON.stringify(logged)}` };
	})]);
	console.log(JSON.stringify("ready"));
	for await (const line of createInterface({ input: process.stdin })) {
		if (isBlank(line)) continue;
		const [command, ...arguments_] = json5Value(line);
		console.log(JSON.stringify(await answeredInTime(commands[command](...arguments_), line)));
	}
	await commands.close();
}
