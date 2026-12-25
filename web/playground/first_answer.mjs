// Where the time of the playground's first answer goes: the page opened cold (a fresh browser profile) and again with
// the cache that visit filled, each step at its seconds since the address was entered.
//   node first_answer.mjs [--browser chromium|firefox|webkit] [--url <page>] [--rounds <n>] [--files]
import * as playwright from "playwright";

const ANSWER_WAIT_MS = 90_000;
const SETTLE_MS = 3_000; // what the page still stores after its answer
const given = name => process.argv.includes(`--${name}`) ? process.argv[process.argv.indexOf(`--${name}`) + 1] : undefined;
const browserName = given("browser") ?? "chromium";
const url = given("url") ?? "https://wax.pannous.com/";
const rounds = Number(given("rounds") ?? 1);
const showsFiles = process.argv.includes("--files");
const seconds = milliseconds => (milliseconds / 1000).toFixed(2).padStart(6);

// in the page: the first run was evaluated and nothing waits any more
function answerShown() {
	const state = window.playground?.state();
	return state?.stages.some(({ stage }) => stage.startsWith("evaluating run")) && state.pending === undefined;
}

async function visit(context, name) {
	const page = await context.newPage();
	const files = [];
	page.on("requestfinished", request => files.push({ name: request.url().split("/").pop().split("?")[0], timing: request.timing() }));
	const entered = Date.now();
	await page.goto(url, { waitUntil: "commit" });
	await page.waitForFunction(answerShown, undefined, { timeout: ANSWER_WAIT_MS, polling: 20 }).catch(async failure => {
		console.log("never answered:", JSON.stringify(await page.evaluate(() => [window.playground?.state(), document.querySelector("#output")?.innerText])));
		throw failure;
	});
	const answered = Date.now();
	const { origin, stages, value, isolated } = await page.evaluate(() => ({ origin: performance.timeOrigin,
		stages: playground.state().stages, value: document.querySelector("#output").innerText.trim().slice(0, 60), isolated: crossOriginIsolated }));
	console.log(`${browserName} ${name}: answer ${JSON.stringify(value)} after ${seconds(answered - entered)} s, isolated ${isolated}`);
	console.log(`  ${seconds(origin - entered)} s  this page began`);
	for (const { stage, at } of stages) console.log(`  ${seconds(origin + at - entered)} s  ${stage}`);
	if (showsFiles) for (const { name, timing } of files) console.log(`    ${seconds(timing.startTime - entered)} ${seconds(timing.responseEnd)}  ${name}`);
	await page.waitForTimeout(SETTLE_MS);
	await page.close();
}

const browser = await playwright[browserName].launch();
for (let round = 1; round <= rounds; round++) {
	const context = await browser.newContext();
	await visit(context, `cold ${round}`);
	await visit(context, `cached ${round}`);
	await context.close();
}
await browser.close();
