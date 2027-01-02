// The warp compiler (warp.wasm, the self-hosted one build.sh copies, run by driver.js as the native warp runs it) and
// the programs it compiles (host.js), off the page's thread: a worker may compile any module synchronously and block
// on a synchronous fetch, which WASI's file reads and the host calls need.

// where a message waits: the page keeps the last stage for its stall warning and the Firefox driver's timeout report
// (cards firefox-hello-again, tour-firefox)
const stage = name => self.postMessage({ type: "stage", stage: name });

stage("loading its scripts");
// (of the page's build, as host.js ofThisBuild asks every file)
importScripts(...["imports.js", "stopping.js", "js-members.js", "std.js", "host.js"].map(file => file + self.location.search));
importScripts(...[...HOST_PART_FILES, "components.js", "served-files.js", "wasi.js", "driver.js"].map(ofThisBuild));
stage("starting the task workers");
prepareTaskPool(); // task Workers start while this worker is idle (host.js)

// ?slow_start=<ms> (playground.js passes the page's one): ready that much later, as on a slow CI runner
const SLOW_START_MS = Number(new URL(self.location.href).searchParams.get("slow_start") ?? 0);

let compiler; // the self-hosted compiler loaded or loading (driver.js), undefined until asked for and after its crash
const compilerLoaded = () => compiler ??= loadCompiler();
let answering = false; // the worker is ready: what it still loads shows no progress over a run
// the messages use the compiler one after another: an evaluation whose program waits for a promise (host.js JSPI) holds
// the compiler's memory until it ends
let compilerTurn = Promise.resolve();
function inTurn(work) {
	const done = compilerTurn.then(work);
	compilerTurn = done.catch(() => {});
	return done;
}
let live; // the run whose page events are handled (driver.js programRan), until the next run
let panicMessage; // the compiler's last panic message
let running; // the code of the evaluation

const post = (message, transfer) => self.postMessage(message, transfer);
// the compiler's first compile pays for its tiering and the prelude: ~0.8 s in Chrome, seconds in Safari. It warms up on
// a tiny program while the page loads, before it is ready, so the first run shown is as quick as the next (card
// compiler-download-warmup). The program the page already waits to run is that warm-up (playground.js evaluate): its
// compile is kept (driver.js compiledOnce), so its answer waits for one compile, not for the warm-up's and its own
const WARM_UP_PROGRAM = { code: '"wax"' };
let firstProgram = WARM_UP_PROGRAM;
let named; // called once the page named its first program
const firstNamed = new Promise(given => named = given);
let compilerWarm = false; // it compiled once
self.keepStored = (name, value, file) => post({ type: "stored", name, value, file }); // host-files.js STD_ADAPTERS.store
self.keepInDatabase = (store, key, value) => post({ type: "keep", change: { store, key, value } }); // kept-database.js
self.keepOfBuild = (url, parts) => post({ type: "of build", url, parts }); // driver.js giveFirstCompile
let kept; // called with what the page's database keeps
const keptTaken = new Promise(given => kept = given).then(takeKept); // host-files.js
self.writeClipboard = text => post({ type: "clipboard", text }); // host-files.js STD_ADAPTERS.clipboard
self.askPageClipboard = shared => self.postMessage({ type: "clipboard read", shared }); // host.js clipboard_text
self.askPageDecode = (shared, url, bytes) => self.postMessage({ type: "sound decode", shared, url, bytes }); // host-sound.js pageDecoded
self.askPageCall = (shared, request) => self.postMessage({ type: "page call", shared, request }); // host-foreign.js callOnPage
self.keepFile = (path, bytes) => post({ type: "file", path, bytes }); // save sound's WAV, for the page's download link
addPageSoundWords(post); // host-tasks.js
const hooks = {
	// a program's main may wait for a JS promise (driver.js programRan): evaluate awaits its run
	waits: true,
	print: (text, stream) => post({ type: "print", text, stream }),
	module: bytes => {
		stage("running the compiled program"); // test_in_browser.py COMPILE_SECONDS
		if (!self.valueAsData) giveFirstCompile(running, self.programFile || TYPED_FILE); // driver.js: before it runs, as an animation never ends
		post({ type: "module", bytes });
	},
	// host-media.js paintFrame: its words move to the page, not copied
	paint: (frame, width, height, canvas, shaded, scale) => post({ type: "paint", frame, width, height, canvas, shaded, scale }, frame && [frame.words.buffer]),
	gpuCanvas: canvas => post({ type: "gpu canvas", ...canvas }), // host-gpu.js gpuPainted
	savePicture: (path, words, width, height) => post({ type: "picture", path, words, width, height }, [words.buffer]), // host-media.js save_picture
	sound: sound => self.playSamples(sound),
	sleeping: milliseconds => post({ type: "sleep", milliseconds }),
	notify: text => post({ type: "notify", text }),
	resizeWindow: (width, height) => post({ type: "window", width, height }), // window.width = 800 (canvas.js)
	fullScreen: full => post({ type: "full screen", full }), // window.fullscreen = yes (playground.js fullScreen)
	listen: (holder, events) => {
		live = holder;
		listeningTo(events);
	},
	panicked: message => { panicMessage = message; },
};

// the response's bytes, each chunk told to the page as {type: "loading", loaded, total} (the page shows the progress,
// card firefox-hello-hang); a compressed response's Content-Length counts other bytes, so its total stays unknown
async function downloaded(response) {
	const total = response.headers.get("Content-Encoding") ? 0 : Number(response.headers.get("Content-Length") ?? 0);
	const chunks = [];
	let loaded = 0;
	for (const reader = response.body.getReader(); ;) {
		const { done, value } = await reader.read();
		if (done) break;
		chunks.push(value);
		loaded += value.length;
		if (!answering) post({ type: "loading", loaded, total });
	}
	const bytes = new Uint8Array(loaded);
	chunks.reduce((offset, chunk) => (bytes.set(chunk, offset), offset + chunk.length), 0);
	return bytes;
}

// what the page kept of the workers before this one, its first message; nothing on a visit's first start
let takeKeptLoaded;
const keptLoaded = new Promise(given => takeKeptLoaded = given);
// what this worker loaded, kept by the page for its next one: each stopped run ends its worker
const giveLoaded = loaded => post({ type: "loaded", loaded });

async function loadCompiler() {
	const loaded = await keptLoaded;
	if (loaded.module) return takeLoaded(loaded); // driver.js
	stage(`downloading ${COMPILER_URL}`);
	await loadDriverCompiler(response => (answering || post({ type: "compiling" }), downloaded(response)));
	giveLoaded({ module: compilerModule, files: preloaded });
}

// the code compiled and run as the native warp runs it (driver.js); a crash of the compiler itself loads it anew
async function evaluate(code) {
	panicMessage = undefined;
	running = code;
	try {
		if (!compilesKept.has(compileKey(code, self.programFile || TYPED_FILE))) await compilerLoaded(); // driver.js
		const report = await evaluatedNatively(code, self.programFile, hooks);
		if (!report.overflowed) return report;
		// this Worker's stack is too small for the compile (Safari's): the page compiles it once, pausing meanwhile
		stage("waiting for the page's compile");
		const file = self.programFile || TYPED_FILE;
		keepCompile(code, file, await compiledOnPage({ code, file, programFile: self.programFile, valueAsData: self.valueAsData, written: [...writtenFiles] }));
		return await evaluatedNatively(code, self.programFile, hooks);
	} catch (crash) {
		compiler = undefined;
		return { value: `compiler crashed: ${crash.message}`, error: true, crashed: true, warnings: [], runtime_warnings: [], hints: [], notes: [] };
	}
}

// the page's answer to a program it is asked to compile (task-workers.js compiledOnPage)
let pageCompiled;
function compiledOnPage(program) {
	post({ type: "compile", program, build: self.location.search });
	return new Promise(resolve => pageCompiled = resolve);
}

// a program that comes compiled runs while the compiler still loads; it warms up after that run (handleMessage), for the
// next one typed or edited
async function compileFirstProgram() {
	await Promise.race([firstNamed, compilerLoading]); // (the page's kept files may come before its program's name)
	const { code, file = TYPED_FILE } = firstProgram;
	if (await takeFirstCompile(code, file) || await takeExampleCompile(code, file)) return void compilerLoading.catch(() => compiler = undefined);
	await compilerLoading;
	compileAhead(firstProgram);
}
const warmedUp = () => compilerWarm || live || compileAhead(WARM_UP_PROGRAM);
let pageHidden = false; // a page nobody sees holds no waiting compiler
// the next edit of the file finds a compiler that waits for it (driver.js), none beside a run that goes on
const prepareCompiler = ({ code, file }) => compilerLoading.then(() => inTurn(() => {
	warmedUp();
	if (!live && !pageHidden) compilerPrepared(code, file || TYPED_FILE);
}), () => {});

function compileAhead({ code, file }) {
	stage("warming up the compiler");
	self.programFile = file; // host-files.js besideProgram
	const source = file || TYPED_FILE;
	withSource(code, source, () => compiledOnce(code, source, () => {})); // (what it says, its run says)
	compilerWarm = true;
	keptLoaded.then(({ libraries }) => libraries.size || giveLoaded({ files: libraryRead(COMPILER_FOLDER), libraries: compiledLibraries }));
}

// (the kept values and files too: a compile is kept with the files a program could have read)
const compilerLoading = compilerLoaded();
compilerLoading.catch(() => {}); // (said by the program that needs it)
const ready = keptTaken.then(compileFirstProgram).then(() => new Promise(done => setTimeout(done, SLOW_START_MS)))
	.then(() => { answering = true; post({ type: "ready" }); }, failure => post({ type: "failed", message: failure.message }));

// `use python` runs in Pyodide (host.js registers its call): loaded on first use, since a host call cannot wait for it
const PYODIDE_URL = "https://cdn.jsdelivr.net/pyodide/v0.29.5/full/";
const USES_PYTHON = /\buse\s+(?:\S+\s+from\s+)?python\b/; // use python, use python json, use json from python
let python; // the loading or loaded Pyodide with the bridge (web/playground/foreign_python.py)
function loadPython() {
	python ??= (async () => {
		post({ type: "print", text: "loading Python (Pyodide, ~12 MB, once)…\n", stream: 2 });
		importScripts(PYODIDE_URL + "pyodide.js");
		const pyodide = await loadPyodide({ indexURL: PYODIDE_URL });
		const [bridge, capi] = await Promise.all(["foreign_python.py", "python_capi.py"].map(async file => (await fetch(file)).text()));
		pyodide.globals.set("WARP_BRIDGE_LOOP", false);
		pyodide.runPython(bridge);
		self.pythonAnswer = pyodide.globals.get("answer");
		pyodide.runPython(capi); // `use python`'s C API (host-foreign.js pythonLibrary)
		self.pythonCapi = pyodide.globals.get("capi");
		// Python's print goes to the run's output, as natively libpython's stdout is the process's
		pyodide.setStdout({ batched: line => post({ type: "print", text: `${line}\n`, stream: 1 }) });
		pyodide.setStderr({ batched: line => post({ type: "print", text: `${line}\n`, stream: 2 }) });
		return pyodide;
	})();
	return python;
}
// the modules a program imports (python_import("numpy")): Pyodide's packages among them loaded before the run, as
// natively they are installed beside libpython
// the Python modules a program names: python_import("numpy"), use python numpy, use numpy from python
const PYTHON_IMPORT = /python_import\("([\w.]+)"\)|\buse\s+python\s+([\w.]+)|\buse\s+([\w.]+)\s+from\s+python\b/g;
const pythonImports = code => [...code.matchAll(PYTHON_IMPORT)].map(([, ...names]) => `import ${names.find(Boolean)}`).join("\n");
registerForeignRuntime("python", {
	prepare: code => USES_PYTHON.test(code) && loadPython().then(pyodide => pyodide.loadPackagesFromImports(pythonImports(code), { messageCallback: () => {} }))
		.catch(failure => post({ type: "print", text: `Python could not load: ${failure.message}\n`, stream: 2 })),
});

// what the Rust compiler of the page answered and the self-hosted one has no word for yet
const NOT_SELF_HOSTED = "not in the self-hosted playground yet";

// the playground's Deploy (deploy.js): the program's Worker module and the query naming the scripts warp-hosting
// composes its Worker of, `{query, module}` or `{error}`
const workerBundle = () => ({ error: `deploy: ${NOT_SELF_HOSTED}` });

// the page's Deploy to pannous.com (deploy.js): the program with the loop that answers its routes, as `wax deploy`
// compiles it (lib/lambda/command.wax), and the compiler's library beside it, `{program, library}` or `{error}`
const HOSTED_FILE = "hosted.wax";
const HOSTED_LIBRARY = "library.wasm"; // web/hosting/wax_lambda.py LIBRARY
const COMPILERS_LIBRARY = /^types-[0-9]+\.wasm$/;
function hostedModules(code) {
	const answering = `use "${COMPILER_LIBRARY}/lib/lambda/answers.wax"\nuse "${TYPED_FILE}"\nroutes_answered()\n`;
	const { module, failure } = withSource(code, TYPED_FILE, () => withSource(answering, HOSTED_FILE, () => compiledProgram(HOSTED_FILE, () => {}, [WHOLE_LIBRARY])));
	if (failure) return { error: failure };
	const library = importDescriptors(module).find(entry => COMPILERS_LIBRARY.test(entry.module)).module;
	return { program: importsRenamed(module, name => name === library ? HOSTED_LIBRARY : name), library: getSync(libraryUrl(library), 0, true) };
}

// the page's download (playground.js downloadModule): the program of the last run as `{module}` or `{error}`
async function downloadedModule(code, file = TYPED_FILE) {
	const options = [WHOLE_LIBRARY];
	let compiled = withSource(code, file, () => compiledProgram(file, () => {}, options));
	if (compiled.overflowed) ({ compiled } = await compiledOnPage({ code, file, programFile: file, written: [...writtenFiles], options }));
	return { module: compiled.module, error: compiled.failure };
}

// the members to offer after the code and a dot (completion.js): the words `dir` gives for its last statement,
// `xs = [1 2]; dir(xs)` (wax/extensions/reflection.wax), after the mark it prints itself (driver.js ranAsData), none
// when that fails
function memberNames(code) {
	const last = Math.max(code.lastIndexOf(";"), code.lastIndexOf("\n")) + 1;
	const { data } = ranAsData(`${code.slice(0, last)}print(${JSON.stringify(VALUE_MARK.trimEnd())})\ndir(${code.slice(last)})`);
	try {
		const names = JSON.parse(data?.split("\n", 1)[0] ?? "[]");
		return Array.isArray(names) ? names : [];
	} catch {
		return [];
	}
}

// a page event (playground.js): the live run's handler
async function handleEvent({ event, detail, number }) {
	if (live) return showPageEvent(await pageEventHandled(live, event, detail), number);
	post({ type: "handled", value: `on ${event}: no running page handles it`, error: true });
}

// a request of the page (playground.js servedRequest): the live run's routes answer it
async function handleRequest({ request, referer, number }) {
	try {
		const served = await requestAnswered(live, request);
		post({ type: "served", served, method: request.method, referer, number });
		return listeningTo(pageEventsOf(served));
	} catch (failure) {
		return post({ type: "handled", value: raisedMessage(live.exports, failure), error: true });
	}
}

// a page of markup after its handler (driver.js pageEventHandled): the value, the page, the handlers it has now
function showPageEvent({ value, html, error, events }, number) {
	post({ type: "handled", value, html, error, number });
	if (events) listeningTo(events);
}

// what the live program listens to from now on, the element events of its page and its timers (host-timers.js)
function listeningTo(events) {
	live.pageEvents = events;
	driveTimers(live, timerShown);
	postListening();
}
const postListening = () => post({ type: "listening", events: [...live.pageEvents.map(event => `on ${event}`), ...timerLabels(live)] });

// a timer ran, what it printed went out meanwhile: the page anew, or its failure
async function timerShown(failure) {
	const html = failure === undefined ? await pageHtml(live) : undefined;
	if (html !== undefined) live.pageEvents = pageEventsOf(html);
	post({ type: "handled", value: failure, html, error: failure !== undefined });
	postListening();
}

self.onmessage = async ({ data }) => {
	if (data.pointer) return self.pagePointer = sharedPointer(data.pointer); // host.js system_value
	if (data.system) return Object.assign(self.pageSystemValues ??= {}, data.system); // host.js system_value
	if (data.environment) return Object.assign(self, { pageEnvironment: data.environment, pageSecrets: data.secrets }); // host-files.js os.env, withPageSecret
	if (data.stored) return Object.assign(storedValues, data.stored) && Object.assign(sessionValues, data.session); // host-files.js STD_ADAPTERS.store
	if (data.kept) return kept(data.kept);
	if (data.stop) return self.stopMemory = data.stop; // stopping.js
	if (data.loaded) return takeKeptLoaded(data.loaded);
	if (data.firstProgram) return named(firstProgram = data.firstProgram);
	if (data.pageCompiled) return pageCompiled(data.pageCompiled);
	if ("hidden" in data) return (pageHidden = data.hidden) && waitingCompilerDropped();
	if (data.nextProgram) return ready.then(() => prepareCompiler(data.nextProgram));
	await waitedFor("waiting for the compiler", ready);
	return inTurn(() => handleMessage(data));
};

// a stage named only while the worker really waits: a message after the compiler loaded once must not log "waiting for
// the compiler" again, which read as the compiler loading anew for every example
const awaited = new WeakSet();
async function waitedFor(name, promise) {
	if (!promise || awaited.has(promise)) return;
	stage(name);
	await promise;
	awaited.add(promise);
}

async function handleMessage(data) {
	if (data.event) return handleEvent(data);
	if (data.request) return handleRequest(data);
	if (data.bundle !== undefined) { // the running program keeps running
		await compilerLoaded();
		return post({ type: "bundle", bundle: await (data.download ? downloadedModule : data.hosted ? hostedModules : workerBundle)(data.bundle, data.file) });
	}
	if (data.members !== undefined) { // the running program keeps running
		await compilerLoaded();
		return post({ type: "members", id: data.id, names: memberNames(data.members) });
	}
	if (live) stopListening(live);
	live = undefined;
	giveBackRun(); // host.js
	stage("preparing foreign runtimes");
	await prepareForeignRuntimes(data.code); // host.js: a runtime that loads asynchronously loads before the run
	stage("waiting for the task workers");
	await taskPoolReady(); // host.js: tasks run on loaded Workers, not inline
	stage(`evaluating run ${data.id}`);
	self.newSoundHandles(); // host-tasks.js
	self.liveHandover = data.liveHandover ?? {}; // the page's live loops of the run before (host-tasks.js liveCycleStarted)
	self.programFile = data.file; // host-files.js besideProgram
	self.programArguments = data.arguments ?? []; // host-files.js os.args
	self.valueAsData = Boolean(data.asData); // driver.js: the value printed as data after the value mark (warp test)
	hooks.yields = data.yields;
	const started = performance.now();
	if (!data.asData) await takeExampleCompile(data.code, data.file || TYPED_FILE); // driver.js
	const report = await evaluate(data.code, data.acknowledged ?? {});
	if (!live) giveBackRun();
	post({ type: "report", id: data.id, report, milliseconds: performance.now() - started });
	prepareCompiler(data);
}
