// `node run.mjs <browser> [option…]`: serves the page, opens it in that browser and prints what its Worker says
import { createServer } from "node:http";
import { readFile } from "node:fs/promises";
import { spawn } from "node:child_process";
const TYPES = { wasm: "application/wasm", mjs: "text/javascript" };
const PAGE = `<script type=module>const w = new Worker("worker.mjs", {type: "module"});
const say = text => fetch("/say", {method: "POST", body: text}); w.onmessage = e => say(e.data); w.onerror = e => say("failed: " + e.message);
say(navigator.userAgent)</script>`;
const LIMIT_MS = 240000;
const server = createServer(async (request, answer) => {
	if (request.method === "POST") {
		let text = ""; for await (const part of request) text += part;
		console.log(text); answer.end();
		if (text === "done") { browser.kill(); process.exit(0); }
	} else if (request.url === "/") answer.setHeader("content-type", "text/html").end(PAGE);
	else try { answer.setHeader("content-type", TYPES[request.url.split(".").pop()] ?? "text/plain").end(await readFile("." + request.url)); }
	catch { answer.writeHead(404).end(); }
}).listen(0, "127.0.0.1");
await new Promise(done => server.once("listening", done));
const [command, ...options] = process.argv.slice(2);
const browser = spawn(command, [...options, `http://127.0.0.1:${server.address().port}/`], { stdio: "inherit" });
setTimeout(() => { console.log("no answer in time"); browser.kill(); process.exit(1); }, LIMIT_MS);
