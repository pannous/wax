// Foreign code in the page (a part of host.js, which says how parts work; needs host-files.js): foreign_call to the
// runtimes registered here (js, python), libm and libc.wasm for `use c`, and the WebAssembly modules a program imports
// by path

/// C names of libm functions (ffi "m") that Math spells differently
const LIBM = { fabs: Math.abs, fmin: Math.min, fmax: Math.max, fmod: (a, b) => a % b, ceil: Math.ceil, floor: Math.floor };
const LIBC_URL = new URL("lib/libc.wasm", self.location.href).href; // libc for `use c` (lib/build_libc.sh, P147)
const LIBC_LIST = "web/playground/lib/build_libc.sh lists libc.wasm's functions";
const C_FAILED = -1; // a C file call's answer when it failed (unlink, rename, rmdir)
const MODULE_PATH = /\.(wasm|wat)$/; // src/modules/wasm_modules.rs MODULE_EXTENSIONS
const SETTER_PREFIX = "set "; // src/modules/wasm_modules.rs SETTER_PREFIX: the import that sets a mutable global
// the C functions a module calls, one line each (wax/extensions/c/functions.wax): import module, library, name,
// parameter kinds (comma-separated), result register
const C_FUNCTIONS_SECTION = "warp.c_functions";
const IMPORTED_MEMORY_PAGES = 1; // src/wasm_emitter/mod.rs MEMORY: one page at least
// JSPI: a run whose module waits for promises runs main through WebAssembly.promising, and foreign_await suspends it
// until the promise foreign_call kept settles. Its module imports foreign_await, or foreign_settled (lib/prelude.warp)
// from the prelude module linked beside it, which imports foreign_await itself
const JSPI = typeof WebAssembly.Suspending === "function" && typeof WebAssembly.promising === "function";
const AWAIT_WORD = "foreign_await";
const WAITING_WORDS = [AWAIT_WORD, "foreign_settled"];
const PROMISE_REFUSAL = JSPI ? "gives a promise, which this run cannot wait for (an eval while compiling, a built site): only the page's own run waits"
	: "gives a promise, which this browser cannot wait for (it has no WebAssembly JSPI); Chrome and the warp CLI wait for it";

// the runtimes foreign_call reaches in the page, by their name in `use <runtime> …`: call(module, member, arguments,
// hooks) gives the member's plain value (arguments null: a read, no call); prepare(code), when given, readies the runtime
// for a program before it runs (an asynchronous load), since a call itself is synchronous; a later registration of a
// name adds to the earlier one (worker.js gives python its prepare)
const foreignRuntimes = new Map();
function registerForeignRuntime(name, runtime) {
	foreignRuntimes.set(name, { ...foreignRuntimes.get(name), ...runtime });
}
const prepareForeignRuntimes = code => Promise.all([...foreignRuntimes.values()].map(runtime => runtime.prepare?.(code)));

// what warp's operators on a value of the page forward to (src/lowering/foreign/foreign_modules.rs), as in src/modules/foreign.rs's loop
const FOREIGN_OPERATORS = { add: (a, b) => a + b, sub: (a, b) => a - b, mul: (a, b) => a * b, truediv: (a, b) => a / b, mod: (a, b) => a % b, pow: (a, b) => a ** b,
	lt: (a, b) => a < b, gt: (a, b) => a > b, le: (a, b) => a <= b, ge: (a, b) => a >= b, eq: (a, b) => a === b, ne: (a, b) => a !== b, neg: a => -a,
	getitem: (a, i) => typeof a.get === "function" ? a.get(i) : a[i], len: a => a.length ?? a.size, list: a => Array.from(a) };

// `use python` in the page: the bridge of src/modules/foreign.rs (foreign_python.py) in Pyodide, which worker.js loads before
// a program that says `use python` runs; requests and answers are the same JSON, handles stay in Pyodide
// `use python`: Pyodide's bridge (web/playground/foreign_python.py), which the playground's worker.js loads before a run
registerForeignRuntime("python", {
	call(moduleName, memberName, argumentValues) {
		if (!self.pythonAnswer) throw new Error(`python ${moduleName}.${memberName}: Python (Pyodide) is not loaded here`);
		const reply = JSON.parse(self.pythonAnswer(JSON.stringify({ module: moduleName, member: memberName, arguments: argumentValues })));
		if (reply.error !== undefined) throw new Error(`python ${typeof moduleName === "string" ? moduleName : "value"}.${memberName}: ${reply.error}`);
		return reply.value;
	},
});

// lib/markup.warp page_render gives the js runtime its page (natively lib/host/native/webview_bridge.js puts it into the
// hidden web view): the page shows the program's markup itself, its elements found there (task-workers.js ownerOnPage)
self.warpShowPage = () => {};
// `use js Math`: the page's own globalThis.Math; npm modules need the native host
registerForeignRuntime("js", {
	call(moduleName, memberName, argumentValues) {
		// a module's name, or a handle: an object of the page kept behind an id (src/modules/foreign.rs)
		const value = typeof moduleName === "object" ? unhandled(moduleName) : moduleName === "operator" ? FOREIGN_OPERATORS : globalThis[moduleName];
		if (value instanceof PageObject || (value === undefined && self.askPageCall)) return callOnPage(value ?? moduleName, memberName, argumentValues);
		if (value === undefined) throw new Error(`js ${moduleName}.${memberName}: the page has no global ${moduleName} (modules need the native host)`);
		return jsMember(value, moduleName, memberName, argumentValues?.map(unhandled) ?? null);
	},
});

// a global only the page has (`use js document`, `document`, `$who`) in the program's Worker: the page calls it while the
// Worker waits (host-tasks.js askPage; task-workers.js answerPageCall), and an object it gives stays on the page, here
// a PageObject naming its id there
class PageObject {
	constructor({ $page, type, text }) {
		Object.assign(this, { $page, type, text });
	}
	toString() {
		return this.text;
	}
}
// one PageObject per id while one lives, counting how often the page gave the id; once it is collected the page hears how
// often, and lets the object go when no Worker holds it (task-workers.js releaseFrom)
const pageObjectsHere = new Map(); // id → {ref: WeakRef(PageObject), received}
const releasedOnPage = new FinalizationRegistry(({ id, entry }) => {
	if (pageObjectsHere.get(id) !== entry) return; // a newer PageObject of the id took over the count
	pageObjectsHere.delete(id);
	self.postMessage({ releasePageObject: { id, received: entry.received } });
});
function pageObjectOf(value) {
	const entry = pageObjectsHere.get(value.$page);
	const living = entry?.ref.deref();
	if (living) {
		entry.received++;
		return Object.assign(living, { type: value.type, text: value.text });
	}
	const made = new PageObject(value);
	// a collected one not yet finalized: its count goes on in the new entry
	const fresh = { ref: new WeakRef(made), received: (entry?.received ?? 0) + 1 };
	pageObjectsHere.set(value.$page, fresh);
	releasedOnPage.register(made, { id: value.$page, entry: fresh });
	return made;
}
const fromPage = value => Array.isArray(value) ? value.map(fromPage) : value?.$page ? pageObjectOf(value) : value;
const toPage = value => value instanceof PageObject ? { $page: value.$page, type: value.type } : value;
function callOnPage(receiver, memberName, argumentValues) {
	const label = `js ${receiver.type ?? receiver}.${memberName}`;
	const request = { receiver: toPage(receiver), member: memberName, arguments: argumentValues?.map(value => toPage(unhandled(value))) ?? null };
	if (!self.askPage) throw new Error(`${label}: only the page has it, and this Worker carries no way to ask it (host-tasks.js)`);
	const { value } = self.askPage(label, shared => self.askPageCall(shared, request));
	return fromPage(value);
}

// a function of the program ({$callback: slot}, lib/callbacks.warp js_function) as a JS function calling it back
// directly through the export js_called_back, its arguments and result crossing as plain values. One living function
// a slot a run; once it is collected the run hears which handing of the slot it let go of (js_released), as
// webview_bridge.js does natively
const programFunctions = new WeakMap(); // the run's exports → slot → WeakRef(function)
const programHandings = new WeakMap(); // function → { program, slot, handed }, the last handing it stands for
const programReleased = new FinalizationRegistry(({ program, slot, handed }) => {
	const functions = programFunctions.get(program);
	if (!functions?.get(slot)?.deref()) functions?.delete(slot);
	program.js_released(BigInt(slot), BigInt(handed));
});
function calledBack(program, value) {
	if (value === null || typeof value !== "object" || !("$callback" in value)) return value;
	const slot = Number(value.$callback);
	const handed = Number(value.handed);
	if (!programFunctions.has(program)) programFunctions.set(program, new Map());
	const functions = programFunctions.get(program);
	const living = functions.get(slot)?.deref();
	if (living) {
		programHandings.get(living).handed = handed;
		return living;
	}
	const called = (...given) => guestPlain(program, program.js_called_back(BigInt(slot), newGuestValue(program, given)));
	const handing = { program, slot, handed };
	functions.set(slot, new WeakRef(called));
	programHandings.set(called, handing);
	programReleased.register(called, handing);
	return called;
}

// the NUL-terminated bytes at `address` of a linear memory
function cText(memory, address) {
	const bytes = new Uint8Array(memory.buffer, address);
	const end = bytes.indexOf(0);
	return bytes.slice(0, end < 0 ? bytes.length : end);
}

// the C functions by "module\tname" (C_FUNCTIONS_SECTION) of the program and of the modules it links (a prebuilt
// sound.wasm calls C too: host.js compiledLibraries)
function cCalls(run) {
	if (!run.cCalls) {
		const modules = [run.module, ...[...compiledLibraries.values()].map(library => library.module)];
		const lines = modules.flatMap(module => WebAssembly.Module.customSections(module, C_FUNCTIONS_SECTION)).flatMap(section => decode(new Uint8Array(section)).split("\n"));
		run.cCalls = new Map(lines.filter(Boolean).map(line => line.split("\t")).map(([module, , name, parameters, register]) =>
			[`${module}\t${name}`, { parameters: parameters ? parameters.split(",") : [], register }]));
	}
	return run.cCalls;
}

// A C call of the program (lib/foreign.wax): an i32 is an address in the program's memory, an i64 a number or a pointer
// of C. The program's texts, structs and slots for results stand together at the memory's end, so a library with a
// memory of its own gets that end copied whole, from the first address given, and gives it back once it returned. The
// copy stays till the next call, as a result may point into it (strchr)
const ADDRESS = "address";
const programBytes = (holder, from = 0, count) => new Uint8Array(holder.exports.memory.buffer, Number(from), count);
function callC(holder, library, member, call, values) {
	if (library.lent) library.free?.(library.lent);
	library.lent = undefined;
	const addresses = values.filter((value, index) => call.parameters[index] === ADDRESS && value !== 0);
	if (!addresses.length) return calledBy(holder, library, call, member(...values));
	if (!library.malloc) throw new Error("the C function takes a text, but its module exports no malloc(size)");
	const first = Math.min(...addresses);
	const count = programBytes(holder, first).length;
	const lent = library.lent = library.malloc(count);
	const inLibrary = () => new Uint8Array(library.memory.buffer, lent, count);
	inLibrary().set(programBytes(holder, first));
	const returned = member(...values.map((value, index) => call.parameters[index] === ADDRESS && value !== 0 ? value - first + lent : value));
	programBytes(holder, first, count).set(inLibrary());
	return calledBy(holder, library, call, returned);
}

// a C function's result as the program takes it: an i64 of a 32-bit one is unsigned, as its pointers and sizes are. A
// pointer the program reads next (memcpy, strnlen, free) is one of the library called last
function calledBy(holder, library, call, returned) {
	holder.pointedInto = library;
	if (call.register === "i64") return typeof returned === "bigint" ? returned : BigInt(typeof returned === "number" ? returned >>> 0 : 0);
	if (call.register === "i32") return Number(returned ?? 0) | 0;
	return returned;
}

// C's words that read and free what a call pointed to, answered between the two memories
const pointerWords = holder => ({
	strnlen: (pointer, limit) => BigInt(Math.min(cText(holder.pointedInto.memory, Number(pointer)).length, Number(limit))),
	memcpy: (into, pointer, count) => {
		programBytes(holder, into).set(new Uint8Array(holder.pointedInto.memory.buffer, Number(pointer), Number(count)));
		return BigInt(into);
	},
	memmove: (into, from, count) => {
		programBytes(holder).copyWithin(into, from, from + Number(count));
		return BigInt(into);
	},
	free: pointer => { holder.pointedInto.free?.(Number(pointer)); },
});

// a C library the page answers in JavaScript (natively a shared library): `functions(name)` gives a C function as a
// JavaScript one, which takes a text as a string and its numbers as such, and gives one so: a text it gives is written
// into a memory of its own, where the program reads it
function libraryInJs(holder, library, functions) {
	return new Proxy({}, {
		get: (_, name) => (...values) => {
			const member = functions(name);
			if (!member) throw new Error(`${library}.${name} is not available in the browser`);
			const call = cCalls(holder.run).get(`${library}\t${name}`);
			const returned = member(...values.map((value, index) => call.parameters[index] === ADDRESS ? textOfProgram(holder, value) : Number(value)));
			return typeof returned === "string" ? calledBy(holder, ...writtenText(call, returned)) : calledBy(holder, {}, call, returned ?? 0);
		},
	});
}
const textOfProgram = (holder, address) => address === 0 ? null : utf8Decoder.decode(cText(holder.exports.memory, address));
const TEXT_AT = 8; // past NULL
function writtenText(call, text) {
	const written = utf8.encode(text);
	const memory = { buffer: new ArrayBuffer(TEXT_AT + written.length + 1) };
	new Uint8Array(memory.buffer).set(written, TEXT_AT);
	return [{ memory }, call, TEXT_AT];
}
// a text a word of the page gives the program, `page_told(): text from 'page'`
const textGiven = (holder, text) => calledBy(holder, ...writtenText({ register: "i64" }, text));

const TEMP_DESCRIPTOR = 1000; // the open file mkstemps made, which a program only closes
// the path of a C template in libc.wasm's memory, its six X's before the suffix replaced there by letters
function tempNamed(template, suffixLength = 0) {
	const { memory } = libcExports();
	const end = template + cText(memory, template).length - suffixLength;
	new Uint8Array(memory.buffer).set(crypto.getRandomValues(new Uint8Array(6)).map(byte => 97 + byte % 26), end - 6);
	return utf8Decoder.decode(cText(memory, template));
}

// the C functions of stdio a program reaches without a file (lib/sound.warp said: fdopen(2, "w"), fputs, fflush): a
// FILE * is its descriptor, what it puts goes to the run's output; dlopen finds no library; getenv/setenv/unsetenv of
// the run's environment (driver.js programEnvironment), NULL for a name it lacks; getpid/getppid and strerror
const withoutVariable = (environment, name) => environment.filter(entry => !entry.startsWith(`${name}=`));
const pageStdio = (holder, hooks) => ({
	getenv: name => environmentValue(holder.environment ?? ENVIRONMENT, name),
	setenv: (name, value, overwrite) => { const environment = holder.environment ?? ENVIRONMENT; if (environmentValue(environment, name) !== null && !overwrite) return 0; holder.environment = [...withoutVariable(environment, name), `${name}=${value}`]; return 0; },
	unsetenv: name => (holder.environment = withoutVariable(holder.environment ?? ENVIRONMENT, name), 0),
	// process ids: positive and distinct, as natively; samples/system/c_lines will print run-stable facts
	getpid: () => 1,
	wax_run_options: () => 0, // lib/os.wax run_option: the page gives its run none
	getppid: () => 2,
	strerror: code => ({ 2: "No such file or directory" }[code] ?? `Unknown error ${code}`),
	fdopen: descriptor => descriptor,
	fputs: (text, descriptor) => (hooks.print(text, descriptor), 0),
	fflush: () => 0,
	// write(fd, data) to stdout or stderr puts it to the run's output, its byte count; close of no file fails as C's
	write: (descriptor, data) => (hooks.print(data, descriptor), utf8.encode(data).length),
	close: descriptor => descriptor === TEMP_DESCRIPTOR ? 0 : C_FAILED,
	dlopen: () => 0, // no C library loads in the page
	// lib/file.warp's file words over the page's written files (host-files.js), as C answers: 0 done, -1 failed; a folder
	// exists by the files in it, or made (madeFolder)
	unlink: path => writtenFiles.has(filePath(path)) ? (forgetWritten(path), 0) : C_FAILED,
	rename: (from, to) => writtenFiles.has(filePath(from)) ? (keepWritten(to, writtenFiles.get(filePath(from))), forgetWritten(from), 0) : C_FAILED,
	mkdir: path => (madeFolder(path), 0),
	mkstemps: (template, suffixLength) => (keepWritten(tempNamed(template, suffixLength), ""), TEMP_DESCRIPTOR),
	mkdtemp: template => (madeFolder(tempNamed(template)), template),
	rmdir: folder => isWrittenFolder(folder) ? C_FAILED : 0,
});

// `use python` (lib/native/python.warp: the Python C API, natively libpython's) answered by Pyodide's Python
// (python_capi.py), loaded before the run (worker.js prepareForeignRuntimes)
function pythonLibrary(holder) {
	return libraryInJs(holder, "python", name => {
		if (!self.pythonCapi) throw new Error(`python.${name}: Python is not loaded in this page (Pyodide)`);
		const member = self.pythonCapi.get(name);
		return member && ((...values) => member(...values));
	});
}

// libc.wasm, instantiated once per worker: its WASI imports serve only stdio, which nothing here reaches
let libc;
function libcExports() {
	const refused = name => () => { throw new Error(`libc.wasm called WASI ${name}`); };
	const bytes = libc ? undefined : new Uint8Array(getSync(LIBC_URL, 0, true));
	libc ??= typedExports(bytes, new WebAssembly.Instance(new WebAssembly.Module(bytes),
		{ wasi_snapshot_preview1: new Proxy({}, { get: (_, name) => refused(String(name)) }) }).exports);
	return libc;
}

// `use c` in the browser: the program's C calls go to libc.wasm (natively warp opens the system libc)
function libcImports(holder, hooks) {
	const stdio = libraryInJs(holder, "c", name => pageStdio(holder, hooks)[name]);
	const libc = wasmLibraryImports(holder, "c", libcExports, LIBC_LIST);
	const pointers = pointerWords(holder);
	return new Proxy({}, { get: (_, name) => pointers[name] ?? (name in pageStdio(holder, hooks) ? stdio[name] : libc[name]) });
}
const environmentValue = (environment, name) => environment.find(entry => entry.startsWith(`${name}=`))?.slice(name.length + 1) ?? null;

// libm (ffi "m"): Math, under C's names where they differ, else libc.wasm's musl (erf, ldexp, sqrtf …)
function libmImports(holder) {
	const musl = wasmLibraryImports(holder, "m", libcExports, LIBC_LIST);
	return new Proxy(LIBM, { get: (libm, name) => libm[name] ?? Math[name] ?? musl[name] });
}

// a C library the page has as a WebAssembly module, natively a shared library: exportsOf() its exports, memory and
// malloc among them; each program call goes through callC
function wasmLibraryImports(holder, library, exportsOf, missing = "") {
	return new Proxy({}, {
		get: (_, name) => (...values) => {
			const exports = exportsOf();
			const member = exports[name];
			if (typeof member !== "function") throw new Error(`${library}.${name} is not available in the browser${missing && ` (${missing})`}`);
			return callC(holder, exports, member, cCalls(holder.run).get(`${library}\t${name}`), values);
		},
	});
}

// a C library the page has as lib/<name>.wasm (build.sh uniscript_fetched): instantiated once per worker at its first call, else undefined
const packedLibraries = new Map();
function packedLibraryImports(holder, name) {
	const file = `${PAGE_PREFIX}lib/${name}.wasm`;
	if (!/^\w+$/.test(name) || !servedFileExists(file)) return undefined;
	const exportsOf = () => {
		if (!packedLibraries.has(name)) {
			const bytes = new Uint8Array(getSync(fileUrl(file), 0, true));
			packedLibraries.set(name, typedExports(bytes, new WebAssembly.Instance(new WebAssembly.Module(bytes), {}).exports));
		}
		return packedLibraries.get(name);
	};
	return wasmLibraryImports(holder, name, exportsOf);
}

// the exported functions of a module's bytes, each taking its arguments as its parameters' types are: a C library's
// pointer is an i32 in wasm32 where the program declares it an i64 (sqlite3_bind_text's destructor), an i64 a BigInt
const WASM_ARGUMENT = { 0x7f: value => Number(BigInt.asIntN(32, BigInt(value))), 0x7e: value => BigInt(value), 0x7d: Number, 0x7c: Number };
function typedExports(bytes, exports) {
	const parameters = exportedParameters(bytes);
	return Object.fromEntries(Object.entries(exports).map(([name, member]) => {
		const types = parameters.get(name);
		return [name, types ? (...values) => member(...values.map((value, index) => WASM_ARGUMENT[types[index]]?.(value) ?? value)) : member];
	}));
}

// export name → its function's parameter types (the binary's type, import, function and export sections)
function exportedParameters(bytes) {
	let at = 8; // after the magic and the version
	const unsigned = () => {
		let value = 0, shift = 0, byte;
		do { byte = bytes[at++]; value += (byte & 0x7f) * 2 ** shift; shift += 7; } while (byte & 0x80);
		return value;
	};
	const vector = item => Array.from({ length: unsigned() }, item);
	const name = () => { const length = unsigned(); at += length; return decode(bytes.subarray(at - length, at)); };
	let signatures = [], functions = [];
	const exported = new Map();
	const IMPORT_SKIPS = { 1: () => { at++; limits(); }, 2: () => limits(), 3: () => { at += 2; } }; // table, memory, global
	const limits = () => { const flags = unsigned(); unsigned(); if (flags & 1) unsigned(); };
	const SECTIONS = {
		1: () => { signatures = vector(() => { at++; const parameters = vector(() => bytes[at++]); vector(() => bytes[at++]); return parameters; }); },
		2: () => vector(() => { name(); name(); const kind = bytes[at++]; if (kind === 0) functions.push(unsigned()); else IMPORT_SKIPS[kind](); }),
		3: () => { functions.push(...vector(unsigned)); },
		7: () => vector(() => { const exportName = name(); const kind = bytes[at++]; const index = unsigned(); if (kind === 0) exported.set(exportName, signatures[functions[index]]); }),
	};
	while (at < bytes.length) {
		const id = bytes[at++];
		const size = unsigned();
		const end = at + size;
		SECTIONS[id]?.();
		at = end;
	}
	return exported;
}

// the exports of a WebAssembly module the program imports by path (src/modules/wasm_modules.rs link): instantiated once per
// run at the first call, with its own imports linked like the program's; a global reads through a getter and is set
// through `set g`
// one file however the path is spelled; a path in the compiler's repository folder (a `use cargo` crate in
// /warp/web/playground/wax-lib/crates) is that file of the served repository
function servedModuleUrl(path) {
	const served = path.startsWith(REPOSITORY_DIRECTORY + "/") ? path.slice(REPOSITORY_DIRECTORY.length + 1) : withoutProjectMark(path);
	return new URL(served, FILE_ROOT).href;
}
function moduleImports(holder, hooks, path) {
	const instance = () => {
		const modules = holder.run.wasmModules ??= new Map();
		const file = servedModuleUrl(path);
		if (!modules.has(file)) {
			if (file.endsWith(".wat")) throw new Error(`${path}: a module in WAT text needs the native build`);
			const moduleHolder = { warnings: holder.warnings, run: holder.run };
			const module = new WebAssembly.Module(readBytes(file));
			moduleHolder.exports = new WebAssembly.Instance(module, programImports(moduleHolder, hooks)).exports;
			modules.set(file, moduleHolder.exports);
		}
		return modules.get(file);
	};
	return new Proxy({}, {
		get: (_, name) => (...values) => {
			const exports = instance();
			if (name.startsWith(SETTER_PREFIX)) return (exports[name.slice(SETTER_PREFIX.length)].value = values[0]);
			const member = exports[name];
			if (member instanceof WebAssembly.Global) return member.value;
			if (!member) throw new Error(`${path} exports no ${name}`);
			const call = cCalls(holder.run).get(`${path}\t${name}`);
			if (call) return callC(holder, exports, member, call, values);
			return member(...values);
		},
	});
}

// a promise a foreign call gave where the run cannot wait for it (PROMISE_REFUSAL says why): refused
function refusedPromise(called, promise) {
	promise.then(undefined, () => {}); // its failure is not the program's: no unhandled rejection
	throw new Error(`${called}: ${PROMISE_REFUSAL}`);
}

addHostPart({
	started: run => { run.awaits = JSPI && importDescriptors(run.bytes).some(entry => WAITING_WORDS.includes(entry.name)); },
	words: (holder, hooks, { program }) => {
		// a module of another runtime (src/modules/foreign.rs), run by the runtime registered under its name
		const foreignCall = (runtime, module, member, call, argumentList) => {
			const program_ = program();
			const [runtimeName, moduleName, memberName] = [runtime, module, member].map(node => guestPlain(program_, node));
			const foreign = foreignRuntimes.get(runtimeName);
			if (!foreign) throw new Error(`${runtimeName} ${moduleName}.${memberName}: ${runtimeName} runs only in the native host (the warp CLI)`);
			const given = guestPlain(program_, call) === 1 ? guestPlain(program_, argumentList) : undefined;
			const argumentValues = given === undefined ? null : (given === null ? [] : Array.isArray(given) ? given : [given]).map(value => calledBack(program_, value));
			const valueOf = result => newGuestValue(program_, result);
			const result = foreign.call(moduleName, memberName, argumentValues, hooks);
			const called = `${runtimeName} ${typeof moduleName === "string" ? moduleName : "value"}.${memberName}`;
			if (typeof result?.then !== "function") return valueOf(result);
			if (!holder.run.awaits) return refusedPromise(called, result);
			holder.pending = result; // foreign_settled waits for it
			return null;
		};
		const awaited = async () => {
			const promise = holder.pending;
			holder.pending = undefined;
			return newGuestValue(program(), await promise);
		};
		return {
			foreign_call: foreignCall,
			foreign_pending: () => holder.pending ? 1n : 0n,
			[AWAIT_WORD]: JSPI ? new WebAssembly.Suspending(awaited) : awaited,
		};
	},
	imports: (holder, hooks) => ({
		m: libmImports(holder),
		// the pure part of libc (ffi "c"): numbers, and C strings read up to their zero byte
		c: libcImports(holder, hooks),
		python: pythonLibrary(holder),
		// `use { memory, table } from "env"` (src/run/wasm_reader.rs define_imported_entities): a fresh memory and table
		env: {
			get memory() { return new WebAssembly.Memory({ initial: IMPORTED_MEMORY_PAGES }); },
			get table() { return new WebAssembly.Table({ initial: 0, element: "anyfunc" }); },
		},
	}),
	importModule: (holder, hooks, name) => MODULE_PATH.test(name) ? moduleImports(holder, hooks, name) : packedLibraryImports(holder, name),
});
