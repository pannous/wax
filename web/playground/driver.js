// The native warp's driver (core/native/driver.warp) in the page's worker: warp.wasm, the self-hosted compiler, compiles
// a program as the native warp has it compile (the file, the module to write, its folder, lib/, runtime.wasm), over
// WASI (wasi.js: the served repository read with synchronous GETs, writes in an overlay); then the module it wrote runs
// with the program's host words (host.js programImports) and the same WASI, its _start printing its own value.
// Needs wasi.js, values.js and host.js.

// the installed compiler's lib/ (beside warp), which build.sh copies into the page; the compiler gets its
// absolute path (wasi.js REPOSITORY_DIRECTORY), as natively, so it is found from any program's folder
const COMPILER_FOLDER = "web/playground/wax-lib";
const COMPILER_LIBRARY = `${REPOSITORY_DIRECTORY}/${COMPILER_FOLDER}`;
const COMPILER_URL = `../../${COMPILER_FOLDER}/wax.wasm`;
const SOURCES_URL = `../../${COMPILER_FOLDER}/sources.json`; // its library sources in one file (build.sh write_sources)
const COMPILED_PATH = "/tmp/wax-program.wasm";
// the compiler's option for a module that leaves the page: it names none of the library's modules beside the page but the
// types module
const WHOLE_LIBRARY = "--whole-library";
// the program typed in the page when it is no sample's file: at the repository root, as `warp playground.warp` there
const TYPED_FILE = "playground.wax";
// the run options (core/host_io.warp run_option, host-files.js warp.option), as the native warp gives them: the
// compiler reads the standard modules of this lib/ (core/passes/library.warp warp_lib)
const COMPILER_OPTIONS = { lib: COMPILER_LIBRARY };
// a run of `warp test` (worker.js valueAsData): the compiler makes _start print main's value as data after a mark
// (core/emitter/emitter.warp VALUE_MARK), which the native verdicts read (extensions/commands/tests.warp run_result), and
// says no hints, as core/native/tests.warp has its runs
const TEST_RUN_OPTIONS = { "value-as-data": "", "no-hints": "" };
const compilerOptions = () => self.valueAsData ? { ...COMPILER_OPTIONS, ...TEST_RUN_OPTIONS } : COMPILER_OPTIONS;
// a program runs as `warp <file>` runs it (core/native/warp.warp), which names the program (lib/storage.warp keeps its
// tables beside it, host-files.js programFileOf) and serves its routes: here the page's requests (lib/web.warp); a
// test run (valueAsData) serves none, as core/native/tests.warp's `warp run <code>` does not: a program with routes
// gives its value
// sound-nopace when the page has not been clicked: sounds stay silent (playground.js heard), so lib/sound.warp
// waited_till must not sleep on a silent clock. Not no-window: that forces the
// WAV / getpid path the page lacks.
const programOptions = () => ({ ...(self.valueAsData ? {} : { serve: "page" }), ...(self.pageSystemValues?.heard ? {} : { "sound-nopace": "" }) });
const FAILURE_STATUS = 1;
const STACK_OVERFLOW_STATUS = 134; // as a native process ends whose stack overflows (SIGABRT)
// the engine's stack overflow: a RangeError, Firefox's an InternalError
const isStackOverflow = failure => failure instanceof RangeError || failure?.name === "InternalError";
const CLOCK_TIMEOUT_AT = 24; // WASI's subscription to a clock: where its wait stands, in nanoseconds
const NANOS_PER_MILLISECOND = 1e6;
const STDOUT = 1;
const FLOAT_DIGITS = 17; // driver.warp FLOAT_DIGITS

let compilerModule; // warp.wasm compiled once; each compile gets a fresh instance, as each native run a fresh store

async function loadDriverCompiler(progress = () => {}) {
	const [response] = await Promise.all([fetch(ofThisBuild(COMPILER_URL)), preloadedSources()]);
	if (!response.ok) throw new Error(`${COMPILER_URL}: HTTP ${response.status}; build it with web/playground/build.sh`);
	// compiled as it streams in, so Chrome and Safari keep its machine code with the cached response: a second visit
	// skips the compile; the clone feeds the progress. A server without the application/wasm type compiles the bytes
	const [compiled, bytes] = await Promise.all([WebAssembly.compileStreaming(response.clone()).catch(() => null), progress(response)]);
	compilerModule = compiled ?? await WebAssembly.compile(bytes);
}

// what an earlier worker of the page loaded (worker.js giveLoaded) taken over: nothing is downloaded or compiled again
function takeLoaded({ module, files, libraries }) {
	compilerModule = module;
	files.forEach((file, path) => preloaded.set(path, file));
	libraries.forEach((library, url) => compiledLibraries.set(url, library));
}

async function preloadedSources() {
	const response = await fetch(ofThisBuild(SOURCES_URL));
	if (!response.ok) return console.warn(`${SOURCES_URL}: HTTP ${response.status}, each library source is fetched on its own; build it with web/playground/build.sh`);
	preloadSources(await response.json(), COMPILER_FOLDER);
}

// the folder of a path, "." for a bare name
const folderOf = path => path.includes("/") ? path.slice(0, path.lastIndexOf("/")) : ".";

// a text the module packed as its address times 2^32 plus its length (runtime/show.warp shown_at), -1 for none
function packedText(exports, packed) {
	if (packed < 0n) return "";
	return utf8Decoder.decode(new Uint8Array(exports.memory.buffer, Number(packed / SHOWN_TEXT_SHIFT), Number(packed % SHOWN_TEXT_SHIFT)).slice());
}

// the WASI module of a run, its other imports as given: the files of the run's overlay, stdout and stderr to `output`
function withWasi(imports, wasi) {
	return new Proxy(imports, { get: (modules, module) => module === "wasi_snapshot_preview1" ? wasi : modules[module] });
}

// an export of a run that `awaits`, whose host words may suspend it, gives a promise
const enteredOf = (word, awaits) => awaits ? WebAssembly.promising(word) : word;

// a module's entry run: its exit status, 0 when it returned (exitCode: the code its host word exit ended it with); a
// trap's sentence to stderr. The entry is _start, else main, which prints the program's value itself; a primitive
// module's main gives it instead. A run that `awaits` enters through WebAssembly.promising, its status then a promise.
// A run that went well ends with its `finishers`: what still waits for events, timers and tasks, then `on exit`
function ranToEnd(exports, output, exitCode = () => undefined, awaits = false, finishers = () => []) {
	const failed = failure => {
		if (failure instanceof WasiExit) return failure.code;
		if (exitCode() !== undefined) return exitCode();
		output(`${raisedMessage(exports, failure)}\n`, STDERR);
		return isStackOverflow(failure) ? STACK_OVERFLOW_STATUS : FAILURE_STATUS;
	};
	const entry = exports._start ?? exports.main;
	const ended = value => {
		if (entry === exports.main) printedResult(value, output);
		return finishers().reduce((before, finisher) => afterwards(before, () => afterwards(entered(finisher)(), () => 0)), 0);
	};
	const entered = word => enteredOf(word, awaits);
	try {
		const value = entered(entry)();
		return value instanceof Promise ? value.then(ended).catch(failed) : ended(value);
	} catch (failure) {
		return failed(failure);
	}
}

// what a primitive module's main gave, printed as its kind is (driver.warp print_result): an int, a float as C's %.17g
function printedResult(result, output) {
	if (typeof result === "bigint" || Number.isInteger(result)) output(`${result}\n`, STDOUT);
	else if (typeof result === "number") output(`${shortestG(result)}\n`, STDOUT);
}

// a float as C's gcvt(x, 17) writes it: 17 significant digits, trailing zeros dropped, an exponent below 1e-4 and from 1e17
function shortestG(x) {
	if (!Number.isFinite(x)) return Number.isNaN(x) ? "nan" : x > 0 ? "inf" : "-inf";
	const exponent = x === 0 ? 0 : Math.floor(Math.log10(Math.abs(x)));
	const trimmed = digits => digits.includes(".") ? digits.replace(/0+$/, "").replace(/\.$/, "") : digits;
	if (exponent >= -4 && exponent < FLOAT_DIGITS) return trimmed(x.toPrecision(FLOAT_DIGITS));
	const [mantissa, power] = x.toExponential(FLOAT_DIGITS - 1).split("e");
	return `${trimmed(mantissa)}e${power[0]}${power.slice(1).padStart(2, "0")}`;
}

// what a run failed in, as every host says it (driver.warp raised_message): the module's trap_message, else the
// engine's own message
function raisedMessage(exports, failure) {
	const sentence = exports.trap_message ? packedText(exports, exports.trap_message(-1n)) : "";
	return sentence || String(failure.message ?? failure);
}

// parse_code(t) (driver.warp code_parsed): warp.wasm parses t (its parse-code command, the compiler's own parser) and
// the tree it encodes is built again in the program, node by node through its builders
const PARSED_CODE_PATH = "/tmp/warp-parsed.code";
const FIELD_END = 1; // driver.warp FIELD_END
const ENCODED = { empty: 101, yes: 84, no: 70, int: 105, float: 102, codepoint: 99, symbol: 115, error: 120, key: 107, list: 108, placed: 112 };
const codeParsed = (program, code) => codeParsedFrom(program, guestText(program, code));
function codeParsedFrom(program, code) {
	let said = "";
	const { status } = compilerRan(["parse-code", code, PARSED_CODE_PATH], text => said += text);
	const encoding = programFiles.written.get(PARSED_CODE_PATH);
	programFiles.written.delete(PARSED_CODE_PATH);
	if (status !== 0 || !encoding) return newGuestError(program, said.trim() || `parse-code wrote nothing (status ${status})`);
	return codeBuilt(program, typeof encoding === "string" ? utf8.encode(encoding) : encoding, { at: 0 });
}
// warp.module_word(module, word, arguments) (driver.warp module_word_answered): the compiler's call
// of a rule word the lib module defines. The module is linked at its first call, the word called there (encodedCall),
// its result built again in the compiler. While it runs, the host words it calls are the module's (runningGuest)
let runningGuest;
function moduleWord(compiler, imports, linked, module, word, argumentList) {
	const name = LINKED_MODULE_PREFIX + guestText(compiler, module);
	const guest = linkedInstance(name, linkedUrl(name), imports, linked);
	const outer = runningGuest;
	runningGuest = guest;
	try {
		return encodedCall(compiler, guest, guestText(compiler, word), argumentList);
	} finally {
		runningGuest = outer;
	}
}
// warp.rule_word(word, arguments) (driver.warp rule_word_answered): a module's rule word asking the compiler running it
// for one of its rule words (rewrites.warp asked_rule_word), its result built again in the module
function ruleWord(guest, compiler, argumentList) {
	const outer = runningGuest;
	runningGuest = undefined;
	try {
		return encodedCall(guest, compiler, "asked_rule_word", argumentList);
	} finally {
		runningGuest = outer;
	}
}
// the word of `called` on the arguments `caller`'s list holds, each built in `called` from caller's node_encoding, its
// result built again in the caller
function encodedCall(caller, called, word, argumentList) {
	const encoding = utf8.encode(guestText(caller, caller.node_encoding(argumentList)));
	const cursor = { at: 1 };
	const count = Number(encodedField(encoding, cursor));
	encodedField(encoding, cursor); // (the list's bracket and separator)
	encodedField(encoding, cursor);
	const given = Array.from({ length: count }, () => codeBuilt(called, encoding, cursor));
	const result = called[word](...given);
	return codeBuilt(caller, utf8.encode(guestText(called, called.node_encoding(result))), { at: 0 });
}
// eval_code(t) (decision N31, driver.warp code_evaluated): warp.wasm compiles t as a program of its own, beside the
// typed program; it runs with its value printed as data after the value mark, what it printed before that goes on to
// the run's output, and the value is built again in the program as parse_code builds a tree. A text that fails to
// compile or run gives an Error saying why
const EVAL_FILE = "playground.eval.wax";
const VALUE_MARK = "§warp value§\n"; // core/emitter/emitter.warp VALUE_MARK, on a line of its own
function codeEvaluated(program, code, hooks) {
	const { failure, printed, data } = ranAsData(guestText(program, code));
	if (failure !== undefined) return newGuestError(program, `eval: ${failure}`);
	hooks.print?.(printed, STDOUT);
	return codeParsedFrom(program, data);
}

// the code compiled and run apart from the page's program, its value as data (--value-as-data, no serving):
// {printed, data} before and after the value mark, or {failure}
function ranAsData(code) {
	let printed = "";
	const capture = text => printed += text;
	const asData = self.valueAsData;
	self.valueAsData = true; // compilerEnvironment, programEnvironment
	try {
		return withSource(code, EVAL_FILE, () => {
			const compiled = compiledProgram(EVAL_FILE, capture);
			const { status, said } = compiled.failure ? { status: FAILURE_STATUS, said: compiled.failure } : programRan(compiled.module, EVAL_FILE, { print: capture });
			const mark = printed.indexOf(VALUE_MARK);
			if (status !== 0 || mark < 0) return { failure: said || printed };
			return { printed: printed.slice(0, mark), data: printed.slice(mark + VALUE_MARK.length) };
		});
	} finally {
		self.valueAsData = asData;
	}
}

// the field at `cursor.at`, up to its FIELD_END, the cursor past it
function encodedField(encoding, cursor) {
	const end = encoding.indexOf(FIELD_END, cursor.at);
	const field = utf8Decoder.decode(encoding.subarray(cursor.at, end));
	cursor.at = end + 1;
	return field;
}
// the node encoded at the cursor, built in the program (driver.warp code_built)
function codeBuilt(program, encoding, cursor) {
	const tag = encoding[cursor.at++];
	if (tag === ENCODED.empty) return program.new_empty();
	if (tag === ENCODED.yes || tag === ENCODED.no) return program.new_bool(tag === ENCODED.yes ? 1n : 0n);
	const field = encodedField(encoding, cursor);
	if (tag === ENCODED.int) return program.new_int(BigInt(field));
	if (tag === ENCODED.float) return program.new_float(Number(field));
	if (tag === ENCODED.codepoint) return program.new_codepoint(Number(field));
	if (tag === ENCODED.symbol) return newGuestBytes(program, field, "new_symbol");
	if (tag === ENCODED.error) return newGuestError(program, field);
	if (tag === ENCODED.placed) return program.new_placed(codeBuilt(program, encoding, cursor), BigInt(field));
	if (tag === ENCODED.key) {
		const key = codeBuilt(program, encoding, cursor);
		return program.new_spelled_key(key, newGuestText(program, field), codeBuilt(program, encoding, cursor));
	}
	if (tag === ENCODED.list) {
		const [bracket, separator] = [encodedField(encoding, cursor), encodedField(encoding, cursor)];
		const items = Array.from({ length: Number(field) }, () => codeBuilt(program, encoding, cursor));
		const cells = items.reduceRight((rest, item) => program.new_list(item, rest, SQUARE_BRACKET), null);
		return program.new_spelled_list(cells, newGuestText(program, bracket), newGuestText(program, separator));
	}
	return newGuestText(program, field);
}

// the compiler's std_io: warp.module_word runs a lib module's rule word (moduleWord), warp.option answers the run's
// options; any other is not the compiler's in a page
function compilerStdIo(compiler, imports, linked, module, member, argumentList) {
	if (runningGuest) return guestStdIo(runningGuest, compiler, module, member, argumentList);
	if (guestText(compiler, module) !== "warp") return newGuestError(compiler, `the host word ${guestText(compiler, module)}.${guestText(compiler, member)} is not in the browser yet`);
	if (guestText(compiler, member) === "module_word") return moduleWord(compiler, imports, linked, ...guestItems(compiler, argumentList));
	return stdCall(compiler, module, member, argumentList, { warnings: [], options: compilerOptions() });
}
// the std_io of a lib module running a rule word for the compiler: warp.rule_word only
function guestStdIo(guest, compiler, module, member, argumentList) {
	if (guestText(guest, module) === "warp" && guestText(guest, member) === "rule_word") return ruleWord(guest, compiler, argumentList);
	return newGuestError(guest, `the host word ${guestText(guest, module)}.${guestText(guest, member)} is not a rule word's in the browser`);
}
// the host words warp.wasm calls itself (driver.warp answered_word): no window, no system values, paths as given
function compilerHostWords(exports, imports, linked) {
	return {
		host: {
			// the run's options (warp.option) and warp.module_word; any other is not the compiler's in a page
			std_io: (module, member, argumentList) => compilerStdIo(exports(), imports(), linked, module, member, argumentList),
			// the library index's source hashes, sha256 (core/passes/library.warp source_hash), by the page's adapters
			std_pure: (module, member, argumentList) => stdCall(exports(), module, member, argumentList, { warnings: [] }),
			paint: () => { throw new Error("the compiler paints nothing"); },
			real_path: () => -1,
			canonical_text: text => canonicalText(exports(), text),
			random: Math.random,
			random_below: below => BigInt(Math.floor(Math.random() * Number(below))),
			clock: () => BigInt(Date.now()),
			system_value: () => 0n,
		},
		// C's round, half away from zero
		m: { round: x => Math.sign(x) * Math.round(Math.abs(x)) },
	};
}

// the files programs write, over the served ones, for the page's life and kept in its IndexedDB (host-files.js
// writtenFiles), as natively they stay on disk from run to run
const programFiles = { ...newOverlay(), written: writtenFiles, kept: (path, bytes) => { keepWrittenFile(path, bytes); }, forgotten: forgetKeptFile };

// `then` of a step's result, which is a promise when the run waits for one (JSPI, host-foreign.js), else at once
const afterwards = (result, then) => result instanceof Promise ? result.then(then) : then(result);

// the code as the file while `work` runs (a run that waits: until it ends), the file's own content back after it
function withSource(code, file, work) {
	const before = programFiles.written.get(file);
	programFiles.written.set(file, utf8.encode(code));
	const restore = () => before === undefined ? programFiles.written.delete(file) : programFiles.written.set(file, before);
	let result;
	try {
		result = work();
	} catch (failure) {
		restore();
		throw failure;
	}
	if (result instanceof Promise) return result.finally(restore);
	restore();
	return result;
}

// what a run said on stderr, printed when it ended well, its failure when not:
// { status, said }; `awaits`: its main waits for promises (JSPI)
function ranSaying(exports, print, exitCode, awaits = false, finishers) {
	let said = "";
	const status = ranToEnd(exports, (text, stream) => stream === STDERR ? said += text : print(text, stream), exitCode, awaits, finishers);
	return afterwards(status, status => {
		if (status === 0 && said) print(said, STDERR);
		return { status, said: said.trimEnd() };
	});
}

// wax.wasm run with the words after its own path: { status, said } (toolRan)
const compilerRan = (words, print) => toolRan(compilerTool(), words, print);
function compilerTool() {
	compilerModule ??= new WebAssembly.Module(getSync(COMPILER_URL, 0, true)); // a program compiled before asks for it while it still loads
	return { name: "wax.wasm", module: compilerModule, descriptors: [] };
}

// a tool beside the compiler, as host.js compiledLibrary has it
const libraryOf = name => ({ name, ...compiledLibrary(libraryUrl(name)) });
// one run with the words after its own path, each run a fresh instance: { status, said }, said all it wrote to
// standard error, its refusals included, which a run that went on prints after its output; `input` gives its standard
// input, asked for when it is first read
function toolRan(tool, words, print, input) {
	const started = toolStarted(tool, words, print, input);
	return toolSaying(started, started.exports);
}

// a tool's instance with its words, not entered yet: { exports, print, wrote }, wrote what it said on stderr
function toolStarted({ name, module, descriptors }, words, print, input) {
	let exports;
	const started = { print, wrote: "" };
	const saying = (text, stream) => stream === STDERR ? started.wrote += text : started.print(text, stream);
	const linked = new Map(); // the lib modules its module_word linked, by name
	const wasi = wasiImports(() => exports.memory, [`${COMPILER_LIBRARY}/${name}`, ...words], saying, programFiles, ENVIRONMENT, "", input);
	const imports = withWasi(compilerHostWords(() => exports, () => imports, linked), wasi);
	exports = new WebAssembly.Instance(module, withLinkedInstances(descriptors, imports, linked)).exports;
	return Object.assign(started, { exports });
}

function toolSaying(started, entries) {
	return afterwards(ranSaying(entries, (text, stream) => started.print(text, stream)), ran => {
		if (ran.status === 0 && started.wrote) started.print(started.wrote, STDERR);
		return { ...ran, said: (started.wrote + ran.said).trimEnd() };
	});
}

// one compiler that read its own library and the modules the code uses ahead and waits for the file's next compile
// (wax/compiler.wax given_compiled): used once, for that file only
let waitingCompiler;
// a page that goes on to another aborts its worker's requests: only a worker still there then says why none waits
const UNREADY_SAID_MS = 1000;
function compilerPrepared(code, file) {
	if (waitingCompiler?.file === file) return;
	waitingCompiler = undefined; // (never two at once)
	const compiler = toolStarted(compilerTool(), ["--waiting", file, COMPILED_PATH], () => {});
	const readEmpty = fileLost;
	fileLost = (url, why) => { throw new Error(`${url} did not arrive: ${why}`); }; // a module read as empty would stay in it
	const { status, said } = withSource(code, file, () => toolSaying(compiler, compiler.exports));
	fileLost = readEmpty;
	if (status !== 0) return void setTimeout(() => console.warn(`no compiler waits for ${file}: ${said}`), UNREADY_SAID_MS);
	waitingCompiler = Object.assign(compiler, { file });
}
const waitingCompilerDropped = () => waitingCompiler = undefined;

// the waiting compiler compiles its file as it is now, a raise it ends in written as its own main writes it
function waitingCompilerRan(print) {
	const compiler = Object.assign(waitingCompiler, { print }), { exports } = compiler;
	waitingCompiler = undefined;
	const _start = () => {
		try {
			exports.given_compiled();
		} catch (failure) {
			if (!(failure instanceof WebAssembly.Exception && failure.is(exports.raised))) throw failure;
			exports["wax/uncaught"](failure.getArg(exports.raised, 0));
		}
	};
	return toolSaying(compiler, { ...exports, _start });
}

// warp.wasm compiles the file: { module } the bytes it wrote, else { failure, overflowed } what it said and whether the
// compile overflowed this thread's stack
function compiledProgram(file, print, options = []) {
	const { status, said } = !options.length && waitingCompiler?.file === file ? waitingCompilerRan(print) : compilerRan([...options, file, COMPILED_PATH], print);
	const module = programFiles.written.get(COMPILED_PATH);
	programFiles.written.delete(COMPILED_PATH);
	if (status !== 0 || !module?.length) return { failure: said || `wax.wasm wrote no module of ${file} (status ${status})`, overflowed: status === STACK_OVERFLOW_STATUS };
	return { module };
}

// the latest compiles, so Run on unchanged code starts at once: by file and code, each with the
// other program files it could have read (by their bytes: one a run wrote anew compiles again), what it said and what it
// gave; a few, so the markup warm-up or a switch between two examples keeps the program's own
const COMPILES_KEPT = 4;
const compilesKept = new Map();
// (none where no module is among them and the code names none: a text another program wrote once keeps no sample from
// coming ready-made; a module counts unnamed, as one the program uses may use it)
const MODULE_FILE = /\.(wax|wasm)$/;
function otherFiles(code, file) {
	const others = [...programFiles.written.entries()].filter(([path]) => path !== file && path !== COMPILED_PATH);
	return others.some(([path]) => MODULE_FILE.test(path) || code.includes(path.split("/").pop())) ? others : [];
}
const sameFiles = (kept, now) => kept.length === now.length && kept.every(([path, bytes], at) => now[at][0] === path && now[at][1] === bytes);
function compiledOnce(code, file, print) {
	const key = compileKey(code, file);
	const kept = compilesKept.get(key);
	compilesKept.delete(key); // kept again as the newest
	if (kept && sameFiles(kept.files, otherFiles(code, file))) {
		compilesKept.set(key, kept);
		kept.said.forEach(([text, stream]) => print(text, stream));
		return kept.compiled;
	}
	const made = compiledSaying(file, print);
	keepCompile(code, file, made);
	return made.compiled;
}
const compileKey = (code, file) => `${file}\n${code}`;
function keepCompile(code, file, made) {
	compilesKept.set(compileKey(code, file), { files: otherFiles(code, file), ...made });
	if (compilesKept.size > COMPILES_KEPT) compilesKept.delete(compilesKept.keys().next().value);
}
// compiles made before, each a file of the page's build: its first line says of which program, as JSON, the module follows.
// The one a page starts with is the default example's, as build.sh made it, later the last program's, so a page opened
// again answers without compiling; the tour's examples and the samples slow to compile have theirs in a folder, by the
// hash of their file and code
const FIRST_COMPILE_URL = "first-compile";
const COMPILED_EXAMPLES = "compiled";
const LINE_END = 10;
const buildCache = async () => PAGE_BUILD && self.caches ? caches.open(`build ${PAGE_BUILD}`) : undefined; // coi-serviceworker.js BUILD_CACHE_PREFIX
async function takeCompile(url, code, file) {
	if (isUnserved(new URL(url, self.location.href).href) || otherFiles(code, file).length) return false;
	const response = await (await buildCache())?.match(ofThisBuild(url)) ?? await fetch(ofThisBuild(url));
	if (!response.ok) return false;
	const bytes = new Uint8Array(await response.arrayBuffer());
	const head = bytes.indexOf(LINE_END);
	const { said, ...program } = JSON.parse(utf8Decoder.decode(bytes.subarray(0, head)));
	if (program.code !== code || program.file !== file) return false;
	keepCompile(code, file, { said, compiled: { module: bytes.slice(head + 1) } });
	return true;
}
const takeFirstCompile = (code, file) => takeCompile(FIRST_COMPILE_URL, code, file);
const takeExampleCompile = async (code, file) => compilesKept.has(compileKey(code, file)) ||
	takeCompile(`${COMPILED_EXAMPLES}/${sha256Hex(utf8.encode(compileKey(code, file)))}`, code, file);
// (the page writes it: a worker its program blocks finishes no write of its own)
function giveFirstCompile(code, file) {
	const { files, said, compiled } = compilesKept.get(compileKey(code, file)) ?? {};
	if (PAGE_BUILD && compiled?.module && !files.length) self.keepOfBuild?.(ofThisBuild(FIRST_COMPILE_URL), [`${JSON.stringify({ code, file, said })}\n`, compiled.module]);
}

// the file compiled, with what the compiler said meanwhile: { said, compiled }
function compiledSaying(file, print = () => {}, options = []) {
	const said = [];
	const compiled = compiledProgram(file, (text, stream) => {
		said.push([text, stream]);
		print(text, stream);
	}, options);
	return { said, compiled };
}

// the run's environment: the page's own, then what the page sets (worker.js pageEnvironment: the stand-in of the
// playground's key, assistant.js programEnvironment), which env, getenv and agent "…" read
const runEnvironment = () => [...ENVIRONMENT, ...Object.entries(self.pageEnvironment ?? {}).map(([name, value]) => `${name}=${value}`)];

// the compiled program run with the page's host words: { status, said }; a promise of it when hooks.waits and its main
// waits for a promise (host-foreign.js run.awaits), else such a promise is refused
function programRan(bytes, file, hooks) {
	const holder = runHolder({ warnings: [], pagePath: hooks.pagePath?.(), hooks, environment: runEnvironment(), options: programOptions() });
	// a raised error the program writes itself before it exits is what the failed run said
	let wrote = "";
	const saying = (text, stream) => { if (stream === STDERR) wrote += text; hooks.print(text, stream); };
	const wasi = wasiImports(() => holder.exports.memory, [file, ...(self.programArguments ?? [])], saying, programFiles, holder.environment, parentOf(file ?? ""));
	// sleep_ms (wax/types/system.wax) waits on one clock of WASI: its nanoseconds as the page's own sleep
	const slept = subscription => {
		const milliseconds = Number(new DataView(holder.exports.memory.buffer).getBigUint64(subscription + CLOCK_TIMEOUT_AT, true)) / NANOS_PER_MILLISECOND;
		return afterwards(holder.pausesFor(milliseconds) ? (hooks.sleeping?.(milliseconds), holder.pause(milliseconds)) : holder.sleep(milliseconds), () => 0);
	};
	const yields = JSPI && Boolean(hooks.yields);
	holder.pausing = word => yields ? new WebAssembly.Suspending(word) : word; // a host word that may give a promise
	wasi.poll_oneoff = holder.pausing(slept);
	try {
		const module = self.stopMemory ? moduleWithStopQuestion(bytes) : new WebAssembly.Module(bytes); // stopping.js
		holder.run = { module, bytes };
		self.joinVoice?.();
		eachHostPart("started", holder.run);
		holder.run.awaits &&= Boolean(hooks.waits);
		holder.run.awaits ||= yields;
		holder.suspendable = yields; // main's own sleeps, until it ended
		// (kept: a module the run links on a host word's first call, unicode for canonical_text, takes the same imports)
		holder.imports = withWasi(programImports(holder, hooks), wasi);
		holder.exports = new WebAssembly.Instance(module, withRuntime(bytes, holder.imports, holder.linked)).exports;
		if (self.stopMemory) giveStop(holder.exports, self.stopMemory);
	} catch (failure) {
		return { status: FAILURE_STATUS, said: String(failure.message ?? failure) };
	}
	const ran = ranSaying(holder.exports, hooks.print, () => holder.exitCode, holder.run.awaits, holder.finishers);
	return afterwards(ran, ran => {
		holder.suspendable = false;
		eachHostPart("finished", holder, hooks);
		return { ...ran, said: ran.said || wrote.trimEnd(), holder };
	});
}

// the code compiled and run as `warp <file>` runs it: what the page shows of it (playground.js showReport), a failure's
// message as its value; what it printed went to hooks.print meanwhile
function evaluatedNatively(code, file, hooks) {
	const source = file || TYPED_FILE;
	return withSource(code, source, () => {
		const warnings = [];
		const compiled = compiledOnce(code, source, withHints(source, warnings, hooks.print));
		if (compiled.failure) {
			const refusal = withoutHints(source, compiled.failure, warnings);
			return { ...report(refusal, FAILURE_STATUS, source, code), fixes: usesProposed(refusal).map(use => usingFix(code, use)), warnings, overflowed: compiled.overflowed };
		}
		hooks.module?.(compiled.module);
		let saysNothing = true;
		const print = (text, stream) => { saysNothing = false; hooks.print(text, stream); };
		return afterwards(programRan(compiled.module, source, { ...hooks, print }), async ({ status, said, holder }) => {
			// a program ending in a page opens it (lib/markup.wax print); one with routes that says nothing serves them
			const html = status === 0 ? holder.answered : undefined;
			const served = status === 0 && html === undefined && saysNothing ? await requestAnswered(holder, requestOf("GET", ROOT_PATH)) : undefined;
			const events = html !== undefined ? pageEventsOf(html) : [];
			// a page listens after main for its markup's events and its timers (host-timers.js)
			if (status === 0 && (events.length || holder.timed || served !== undefined)) hooks.listen?.(holder, events);
			// runtime_warnings: what the host words said once a run (host-gpu.js warnOnce, @gpu on the CPU, `warn`)
			return { ...report(status === 0 ? "" : said, status, source, code), html, served, warnings, runtime_warnings: holder?.warnings ?? [] };
		});
	});
}

// ---- what the compiler says of the program (wax/core/errors.wax place_of): `[file ]line 3:5: message`, an error, each
// `use` it proposes a button (playground.js fixButtons); with `hint: ` before it a hint

const PLACE_SAID = /^(?:(.+?) )?line (\d+):(\d+): /;
const HINT = "hint: ";
const USES_PROPOSED = /: write (use [\w.]+(?: or use [\w.]+)*)(?=: |$)/gm; // the refused code follows
const ALTERNATIVE = " or ";
const LEADING_COMMENTS = /^(?:#.*\n)*/;

// the print of a compile, its hints collected instead of printed
function withHints(file, hints, print) {
	return (text, stream) => {
		const rest = stream === STDERR ? withoutHints(file, text, hints) : text;
		if (stream !== STDERR || rest.trim()) print(rest, stream);
	};
}

// what the compiler said without its hints, which are added to `hints`
function withoutHints(file, said, hints) {
	const lines = said.split("\n");
	hints.push(...lines.filter(line => line.startsWith(HINT)).map(line => hintOf(file, line.slice(HINT.length))));
	return lines.filter(line => !line.startsWith(HINT)).join("\n");
}

const hintOf = (file, said) => ({ level: "hint", message: said.replace(PLACE_SAID, ""), ...placeSaid(said, file) ?? { line: 0, column: 0 } });

// the uses a refusal proposes, `…: write use signals`, `…: write use a or use b`
const usesProposed = refusal => [...new Set([...refusal.matchAll(USES_PROPOSED)].flatMap(([, uses]) => uses.split(ALTERNATIVE)))];

// the `use` written as the program's first line, after the comments it begins with
function usingFix(code, use) {
	const start = code.match(LEADING_COMMENTS)[0].length;
	return { label: use, meaning: `write ${use} at the top of the program`, written: use, start, edits: [{ start, end: start, replacement: `${use}\n` }] };
}

// the place in the program a line of the compiler's begins with, undefined for one in another file
function placeSaid(line, file) {
	const [, named, row, column] = line.match(PLACE_SAID) ?? [];
	return row && (named ?? file) === file ? { line: Number(row), column: Number(column) } : undefined;
}

// ---- a page of markup (lib/markup.wax) and a program's routes (lib/router.wax): the page tells the program something as
// JSON and calls the export that answers it, `page_shown()`, `page_event()` or `page_request()`; host-page.js has the words

// what the program answers, undefined for a program without the export or an answer; its handlers may sleep and paint as
// its main does, which only a promised call allows in Chrome
async function toldProgram(holder, word, told = {}) {
	const answering = holder?.exports[`${word}()`];
	if (!answering) return undefined;
	Object.assign(holder, { told: JSON.stringify(told), answered: undefined });
	await enteredOf(answering, holder.run.awaits)();
	return holder.answered;
}
// the HTML of the page the program drew last, drawn anew, each handler numbered as data-warp-<event>="<n>"
const pageHtml = holder => toldProgram(holder, "page_shown");
// a request to the program's routes (host-routes.js requestOf, answerOf)
const requestAnswered = (holder, request) => toldProgram(holder, "page_request", request);

// the markup's attributes of data-warp-… that name no handler (markup.js)
const MARKUP_DATA_ATTRIBUTES = ["key", "instance", "leaving", "scope"];
const HANDLER_ATTRIBUTE = /\bdata-warp-(\w+)="(\d+)"/g;
// the element events the HTML has handlers for, as the page names them: click·1, input·2
const pageEventsOf = html => [...html.matchAll(HANDLER_ATTRIBUTE)].filter(([, event]) => !MARKUP_DATA_ATTRIBUTES.includes(event)).map(([, event, n]) => `${event}·${n}`);

// an element event (click·1) of the page: its handler run with the event's detail, then the page rendered anew:
// { value, html, events } or { value: the failure, error }
async function pageEventHandled(holder, event, detail) {
	try {
		const html = await toldProgram(holder, "page_event", { handler: Number(event.slice(event.lastIndexOf("·") + 1)), ids: {}, ...detail });
		return { html, events: pageEventsOf(html) };
	} catch (failure) {
		return { value: raisedMessage(holder.exports, failure), error: true };
	}
}

function report(value, status, file, code) {
	const { said, place } = shaderPlaced(String(value), code);
	return { value: said, error: status !== 0 && said !== "", error_at: placeNamed(said, file) ?? place, status, warnings: [], runtime_warnings: [], hints: [], notes: [] };
}
// the place in the program a failure of the compiler's names
const placeNamed = (value, file) => value.split("\n").map(line => placeSaid(line, file)).find(Boolean);
// a shader's errors count from the shader's own start and quote their lines (host-gpu.js checkedModule): each whose line
// stands exactly once in the program says the program's place, ` at 6:22`, the first of them the failure's; any other
// stays as the GPU counts it
const SHADER_PLACE = /at line \d+ of the shader, column (\d+): `([^`]*)`/g;
const indentOf = line => line.length - line.trimStart().length;
function shaderPlaced(said, code) {
	const lines = code.split("\n");
	let place;
	return { said: said.replace(SHADER_PLACE, (whole, column, quoted) => {
		const standing = lines.flatMap((line, index) => quoted.trim() && line.trim() === quoted.trim() ? [index] : []);
		if (standing.length !== 1) return whole;
		const found = { line: standing[0] + 1, column: Number(column) - indentOf(quoted) + indentOf(lines[standing[0]]) };
		place ??= found;
		return `at ${found.line}:${found.column}`;
	}), place };
}
