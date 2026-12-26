// Headless Firefox for test_in_browser.py --firefox, over WebDriver BiDi: `node firefox_driver.mjs`, its commands and
// answers the lines of driver_lines.mjs. A Firefox that went away ends the driver
// with exit code 1 and the reason on stderr (test_in_browser.py stops loudly on either).
// FIREFOX names the binary (default `firefox`; on macOS the app, default /Applications/Firefox.app, started by `open`:
// a terminal's child may not read ~/Library/Application Support/Firefox, which Firefox needs even with --profile).
// A fresh profile per run, so the user's own Firefox is never touched.
import { spawn } from "node:child_process";
import { createServer } from "node:net";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { answerLines } from "./driver_lines.mjs";

const MAC = process.platform === "darwin";
const FIREFOX = process.env.FIREFOX ?? (MAC ? "/Applications/Firefox.app" : "firefox");
const START_SECONDS = 60;
// a command not answered by then (a page that never finishes loading, an example that never ends) fails the run loudly
// (FIREFOX_COMMAND_SECONDS: shorter, for a probe of that path)
const COMMAND_SECONDS = Number(process.env.FIREFOX_COMMAND_SECONDS ?? 120);
// Firefox writes its profile until it has quit (ENOTEMPTY removing it right after the socket closed)
const QUIT_SECONDS = 30;
const REPORTED_LEVELS = new Set(["error", "warn", "warning", "assert"]);
const FAILED_STATUS = 400;
// api.github.com answers 60 unauthenticated requests an hour per address, which a shared CI runner's address has often
// used up (samples/web/live_region): with GITHUB_TOKEN set, its requests carry the token, added here
// so the page never sees it
const GITHUB_API = "api.github.com";
const GITHUB_TOKEN = process.env.GITHUB_TOKEN;

const freePort = () => new Promise(found => {
	const server = createServer().listen(0, "127.0.0.1", () => {
		const { port } = server.address();
		server.close(() => found(port));
	});
});
const sleep = milliseconds => new Promise(done => setTimeout(done, milliseconds));

// the BiDi socket of a Firefox started now, once it listens, and a promise of its exit (`open -W` waits for the app)
async function startFirefox(profile) {
	const port = await freePort();
	const options = ["--headless", "--no-remote", "--profile", profile, "--remote-debugging-port", String(port)];
	const firefox = spawn(MAC ? "open" : FIREFOX, MAC ? ["-n", "-g", "-W", "-a", FIREFOX, "--args", ...options] : options, { stdio: "ignore" });
	const exited = new Promise(done => firefox.on("exit", done));
	for (const deadline = Date.now() + START_SECONDS * 1000; Date.now() < deadline; await sleep(250)) {
		const socket = new WebSocket(`ws://127.0.0.1:${port}/session`);
		const opened = await new Promise(settled => { socket.onopen = () => settled(true); socket.onerror = () => settled(false); });
		if (opened) return { socket, exited };
	}
	throw new Error(`Firefox (${FIREFOX}) did not listen for WebDriver BiDi in ${START_SECONDS} s`);
}

// FIREFOX_PREFS: a JSON5 map of preferences for the fresh profile (its user.js), e.g. WebGPU on a runner without it
const preferences = Object.entries(process.env.FIREFOX_PREFS ? new Function(`"use strict"; return (${process.env.FIREFOX_PREFS});`)() : {});
const profile = mkdtempSync(join(tmpdir(), "warp-firefox-"));
writeFileSync(join(profile, "user.js"), preferences.map(([name, value]) => `user_pref(${JSON.stringify(name)}, ${JSON.stringify(value)});\n`).join(""));
const { socket, exited } = await startFirefox(profile);
let nextId = 1;
const pending = new Map();
const messages = [];
const realms = new Map();
// what happened last (Workers started and ended, requests), told with an error that has no stack, which says no more
const RECENT_EVENTS = 15;
const recent = [];
const remember = what => recent.splice(0, recent.push(`${(performance.now() / 1000).toFixed(2)} s ${what}`) - RECENT_EVENTS);
const withRecent = entry => entry.stackTrace?.callFrames?.length ? "" : ` [before it: ${recent.join("; ")}]`;
const report = (level, text, url = "") => REPORTED_LEVELS.has(level) && messages.push({ level: level === "warn" ? "warning" : level, text, url });
const events = {
	// an error without a stack (Firefox's bare "uncaught exception: undefined") still says the realm it came from: the
	// page ("window") or which kind of Worker
	"log.entryAdded": entry => {
		const text = entry.text ?? entry.args?.map(arg => arg.value ?? arg.type).join(" ");
		report(entry.level, entry.level === "error" ? text + withRecent(entry) : text, entry.stackTrace?.callFrames?.[0]?.url ?? realms.get(entry.source?.realm) ?? "");
		remember(`${entry.level}: ${text?.slice(0, 80)}`);
	},
	"script.realmCreated": ({ realm, type, origin }) => {
		realms.set(realm, `${type} realm of ${origin}`);
		remember(`+ ${type}`);
	},
	"script.realmDestroyed": ({ realm }) => remember(`- ${realms.get(realm)?.split(" ")[0] ?? "realm"}`),
	"network.responseCompleted": ({ response }) => response.status >= FAILED_STATUS && report("error", `${response.status} ${response.statusText}`.trim(), response.url),
	"network.beforeRequestSent": ({ isBlocked, request }) => (remember(`request ${request.url.replace(/^https?:\/\/[^/]+/, "")}`), isBlocked) && send("network.continueRequest", {
		request: request.request,
		headers: [...request.headers.filter(({ name }) => name.toLowerCase() !== "authorization"), { name: "Authorization", value: { type: "string", value: `Bearer ${GITHUB_TOKEN}` } }],
	}),
};
socket.onclose = () => {
	console.error(`firefox_driver.mjs: Firefox closed its WebDriver BiDi connection; ${pending.size} commands unanswered`);
	process.exit(1);
};
socket.onmessage = message => {
	const data = JSON.parse(message.data);
	if (data.id && pending.has(data.id)) {
		pending.get(data.id)(data);
		pending.delete(data.id);
	} else events[data.method]?.(data.params);
};
const send = (method, params = {}) => new Promise(answered => {
	const id = nextId++;
	pending.set(id, answered);
	socket.send(JSON.stringify({ id, method, params }));
});

await send("session.new", { capabilities: {} });
await send("session.subscribe", { events: Object.keys(events) });
if (GITHUB_TOKEN) await send("network.addIntercept", { phases: ["beforeRequestSent"], urlPatterns: [{ type: "pattern", protocol: "https", hostname: GITHUB_API }] });
const context = (await send("browsingContext.getTree", {})).result.contexts[0].context;

// a BiDi remote value as plain JSON
const plain = value => ({
	undefined: () => undefined, null: () => null,
	array: () => value.value.map(plain),
	object: () => Object.fromEntries(value.value.map(([key, item]) => [typeof key === "string" ? key : plain(key), plain(item)])),
})[value.type]?.() ?? value.value;

const commands = {
	open: async url => (await send("browsingContext.navigate", { context, url, wait: "complete" })).error === undefined,
	eval: async expression => {
		const answer = await send("script.evaluate", { expression, target: { context }, awaitPromise: true, resultOwnership: "none" });
		const result = answer.result;
		if (answer.error || result.type === "exception") return `✗ ${answer.message ?? result.exceptionDetails?.text}`;
		const value = plain(result.result);
		return value === undefined ? "" : JSON.stringify(value);
	},
	// a real click at the middle of the element the selector finds, the user's gesture the page needs to start a sound
	// or a window's frames (playground.js windowOpen), which a click in script never is
	click: async selector => {
		const middle = await commands.eval(`(bounds => [Math.round(bounds.left + bounds.width / 2), Math.round(bounds.top + bounds.height / 2)])(document.querySelector(${JSON.stringify(selector)}).getBoundingClientRect())`);
		if (middle.startsWith("✗")) return middle;
		const [x, y] = JSON.parse(middle);
		const pointer = [{ type: "pointerMove", x, y }, { type: "pointerDown", button: 0 }, { type: "pointerUp", button: 0 }];
		const answer = await send("input.performActions", { context, actions: [{ type: "pointer", id: "mouse", actions: pointer }] });
		return answer.error ? `✗ ${answer.message}` : "";
	},
	messages: async () => messages.splice(0),
	close: async () => {
		const closed = new Promise(done => socket.onclose = done);
		await send("browser.close");
		await closed;
		await Promise.race([exited, sleep(QUIT_SECONDS * 1000)]);
		try {
			rmSync(profile, { recursive: true, force: true, maxRetries: 20, retryDelay: 250 });
		} catch (error) {
			console.error(`firefox_driver.mjs: warning: the profile ${profile} stays behind: ${error.message}`);
		}
		process.exit(0);
	},
};

await answerLines(commands, messages, COMMAND_SECONDS);
