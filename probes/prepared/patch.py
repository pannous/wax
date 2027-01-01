"""the site's worker timed: patch.py <site folder>. Each step says itself as `split-watch {json}` in the worker's console"""
import glob, sys
[site] = glob.glob(sys.argv[1] + "/builds/*/web/playground/")
def patched(file, *changes):
	text = open(site + file).read()
	for old, new in changes:
		assert text.count(old) == 1, (file, text.count(old), old)
		text = text.replace(old, new)
	open(site + file, "w").write(text)
patched("worker.js",
	('stage("loading its scripts");\n', '''const splitNow = () => performance.timeOrigin + performance.now();
const splitTell = (name, more = {}) => self.postMessage({ type: "split", name, at: splitNow(), ...more });
splitTell("worker starts");
stage("loading its scripts");
'''),
	('stage("starting the task workers");\n', '''stage("starting the task workers");
splitTell("scripts loaded");
// the same program compiled again and again in the worker that ran last, each time with another comment
let splitLast = false;
const splitChannel = new BroadcastChannel("split");
splitChannel.onmessage = ({ data }) => splitLast && inTurn(async () => {
	await compilerLoaded();
	for (let i = 0; i < data.times; i++) {
		const code = `${data.code}\\n# ${Math.random()}`;
		self.programFile = data.file;
		if (typeof compilerPrepared === "function") compilerPrepared(data.file);
		withSource(code, data.file, () => compiledSaying(data.file));
		splitTell("repeated", { index: i + 1 });
		await new Promise(done => setTimeout(done, data.pause));
	}
	splitTell("repeats done");
});
'''),
	('	compilerWarm = true;\n', '	compilerWarm = true;\n	splitTell("warmed up");\n'),
	('.then(() => { answering = true;', '.then(() => { answering = true; splitTell("ready");'),
	('	const started = performance.now();\n', '	const started = performance.now();\n	splitLast = true; splitTell("evaluating");\n'),
	('	compilerModule = compiled ?? await WebAssembly.compile(bytes);\n', '	compilerModule = compiled ?? await WebAssembly.compile(bytes);\n	splitTell("compiler\'s wasm compiled", { streamed: Boolean(compiled) });\n'),
	('function compiledProgram(file, print, options = []) {\n', '''function compiledProgram(file, print, options = []) {
	const splitBegan = splitNow(), waited = typeof waitingCompiler !== "undefined" && waitingCompiler?.file === file;
'''),
	('	const module = programFiles.written.get(COMPILED_PATH);\n', '	const module = programFiles.written.get(COMPILED_PATH);\n	splitTell("compile", { file, took: splitNow() - splitBegan, waited });\n'),
	('		const module = self.stopMemory ? moduleWithStopQuestion(bytes)', '		const splitProgram = splitNow();\n		const module = self.stopMemory ? moduleWithStopQuestion(bytes)'),
	('		holder.run = { module, bytes };\n', '		splitTell("program\'s wasm compiled", { took: splitNow() - splitProgram });\n		holder.run = { module, bytes };\n'),
	('withRuntime(bytes, holder.imports, holder.linked)).exports;\n', 'withRuntime(bytes, holder.imports, holder.linked)).exports;\n		splitTell("program linked");\n'),
)

if "function compilerPrepared(" in open(site + "worker.js").read():
	patched("worker.js",
		('	waitingCompiler = undefined; // (never two at once)\n', '	waitingCompiler = undefined; // (never two at once)\n	const splitBegan = splitNow();\n'),
		('	waitingCompiler = Object.assign(compiler, { file });\n', '	waitingCompiler = Object.assign(compiler, { file });\n	splitTell("next compiler waits", { file, took: splitNow() - splitBegan });\n'))

text = open(site + "task-worker.js").read()
open(site + "task-worker.js", "w").write('''const splitNow = () => performance.timeOrigin + performance.now();
const splitGpu = (name, more = {}) => console.log("split-watch " + JSON.stringify({ worker: "task", name, at: splitNow(), ...more }));
// the steps of the run on the GPU: each pipeline, the first submit and when the GPU had done it
let gpuRun = {};
for (const [proto, word] of [["GPUDevice", "createShaderModule"], ["GPUDevice", "createRenderPipeline"], ["GPUDevice", "createComputePipeline"], ["GPUQueue", "submit"]]) {
	const real = self[proto]?.prototype[word];
	if (real) self[proto].prototype[word] = function (...given) {
		const began = splitNow(), made = real.apply(this, given);
		if (began - (gpuRun.last ?? 0) > 300) gpuRun = {}; // a new run's work
		gpuRun.last = splitNow();
		const count = gpuRun[word] = (gpuRun[word] ?? 0) + 1;
		if (count <= 3) splitGpu(`gpu ${word} ${count}`, { took: splitNow() - began });
		if (word === "submit" && count <= 2) this.onSubmittedWorkDone().then(() => splitGpu(`gpu done ${count}`));
		return made;
	};
}
''' + text)
