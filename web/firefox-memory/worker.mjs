// Does a FinalizationRegistry take a WebAssembly struct, and tell of it once it is collected?
const MEGABYTES = 1500, KEPT_MEGABYTES = 600, PER_FRAME = 10, FRAME_MS = 16, REPORT_EVERY = 300;
export async function measured(bytes, say) {
	const { instance: { exports: program } } = await WebAssembly.instantiate(bytes);
	const frame = () => new Promise(done => setTimeout(done, FRAME_MS));
	async function run(name, count, keep, pausing) {
		let held = 0, most = 0;
		const registry = new FinalizationRegistry(() => held--);
		const start = performance.now();
		for (let made = 1; made <= count; made++) {
			registry.register(program.megabyte(keep), "");
			most = Math.max(most, ++held);
			if (pausing && made % PER_FRAME === 0) await frame();
			if (made % REPORT_EVERY === 0) say(`${name}: ${made} MB made, ${held} thought held`);
		}
		say(`${name}: most thought held ${most} of ${count}, ${Math.round(performance.now() - start)} ms`);
		for (let i = 0; i < 60; i++) await frame();
		say(`${name}: ${held} thought held a second later`);
		program.drop();
	}
	try {
		await run("dropped, pausing", MEGABYTES, 0, true);
		await run("kept, pausing", KEPT_MEGABYTES, 1, true);
		await run("dropped, one long loop", MEGABYTES, 0, false);
	} catch (error) { say(`failed: ${error}`); }
	say("done");
}
if (typeof WorkerGlobalScope !== "undefined") measured(await (await fetch("cells.wasm")).arrayBuffer(), line => postMessage(line));
