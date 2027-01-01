// The laws of a running program checked beside it, as natively `wax <file>` does (wax/extensions/native/driver.wax
// laws_checked): verify.wasm compiles the program with a caller of each law's trial, the trials run here, in an instance
// of their own that reaches no page, and verify.wasm then proves the laws no trial broke. A Worker apart, so the program
// answers meanwhile; the page starts one for a program that states a law and ends it with the next run (laws.js).

importScripts(...["imports.js", "js-members.js", "std.js", "host.js"].map(file => file + self.location.search));
importScripts(...[...HOST_PART_FILES, "components.js", "served-files.js", "wasi.js", "driver.js"].map(ofThisBuild));

const VERIFY_TOOL = "verify.wasm";
const TRIALS_PATH = "/tmp/wax-trials.wasm";
// the words of wax/prove/verdicts.wax
const TRIAL_EXPORT = "wax/tried/";
const LAW_SEPARATOR = ": ";
const MODULE_WRITTEN = "the laws' trials are written";
const [PROVED, TESTED, UNTESTED, FAILED] = ["Proved", "Tested", "Untested", "FAILED"];
const VERDICT_WORDS = [PROVED, TESTED, UNTESTED, "Unproven", "Axiom", FAILED];
const STARTED = `${UNTESTED}, its trial started`;

// laws are never judged by an empty file, and a check the page ended asks for no further ones
fileLost = (url, why) => { throw new Error(`${url} did not arrive: ${why}`); };

self.onmessage = ({ data: { code, file = TYPED_FILE, files, libraries, kept } }) => {
	takeLoaded({ files, libraries }); // driver.js
	takeKept(kept); // host-files.js
	try {
		const laws = withSource(code, file, () => lawsChecked(file));
		self.postMessage({ laws, loaded: { files: libraryRead(COMPILER_FOLDER), libraries: compiledLibraries } });
	} catch (failure) {
		self.postMessage({ failure: String(failure.message ?? failure) });
	}
};

// each law's verdict, {law, said}, said what its refusal says where its proof is refused
function lawsChecked(file) {
	let printed = "", trials = [];
	const failedLaws = () => {
		trials = trialsRan(file);
		return trials.filter(({ said }) => said.startsWith(FAILED)).map(({ law }) => `${law}\n`).join("");
	};
	const { said } = toolRan(libraryOf(VERIFY_TOOL), ["--seed", COMPILER_LIBRARY, "--module", TRIALS_PATH, "--unsearched", file],
		(text, stream) => { if (stream === STDOUT) printed += text; }, failedLaws);
	const lines = `${printed}\n${said}`.split("\n").filter(Boolean);
	if (!lines.includes(MODULE_WRITTEN)) throw new Error(lines.join("\n"));
	const proofs = lines.map(verdictRead).filter(Boolean);
	const refusals = lines.filter(line => line.includes(LAW_SEPARATOR) && !verdictRead(line)).map(line => {
		const end = line.indexOf(LAW_SEPARATOR);
		return { law: line.slice(0, end), said: line.slice(end + LAW_SEPARATOR.length) };
	});
	const laws = new Set([...trials, ...proofs, ...refusals].map(({ law }) => law));
	return [...laws].map(law => ({ law, said: verdictJoined(saidOf(proofs, law), saidOf(trials, law), saidOf(refusals, law)) }));
}
// the last line of a law: verify.wasm says that a proof is under way before its verdict
const saidOf = (verdicts, law) => verdicts.findLast(verdict => verdict.law === law)?.said;

// a trial that failed is the verdict, then a refusal, then the proof, then what the trial says of a law without one
function verdictJoined(proof, trial, refusal) {
	if (trial?.startsWith(FAILED)) return trial;
	if (refusal) return refusal;
	return trial && (!proof || proof.startsWith(UNTESTED) || proof === TESTED) ? trial : proof;
}

// the verdict a line states, undefined for a refusal
function verdictRead(line) {
	const parts = line.split(LAW_SEPARATOR);
	const at = parts.findIndex((part, at) => at > 0 && VERDICT_WORDS.some(word => part.startsWith(word)));
	return at < 0 ? undefined : { law: parts.slice(0, at).join(LAW_SEPARATOR), said: parts.slice(at).join(LAW_SEPARATOR) };
}

// the trials of the module verify.wasm wrote, each called once the program's top level ran; what the program prints goes
// nowhere, and a word of the page's it calls ends the trial
function trialsRan(file) {
	const bytes = programFiles.written.get(TRIALS_PATH);
	if (!bytes?.length) return [];
	let exports, printed = "";
	const linked = new Map(), descriptors = importDescriptors(bytes);
	const wasi = wasiImports(() => exports.memory, [file], text => printed += text, { ...newOverlay(), written: new Map(programFiles.written) }, ENVIRONMENT, parentOf(file));
	const { host: { std_io, ...host }, m } = compilerHostWords(() => exports, () => imports, linked);
	const imports = withWasi({ host, m }, wasi);
	exports = new WebAssembly.Instance(new WebAssembly.Module(bytes), withUnlinkedTrapping(descriptors, withLinkedInstances(descriptors, imports, linked))).exports;
	exports[MODULE_START]?.();
	return Object.keys(exports).filter(name => name.startsWith(TRIAL_EXPORT)).map(name => {
		printed = "";
		let stopped;
		try {
			exports[name]();
		} catch (failure) {
			stopped = trapVerdict(failure);
		}
		const verdicts = printed.split("\n").map(verdictRead).filter(Boolean);
		const ended = verdicts.find(({ said }) => said !== STARTED);
		return ended ?? { law: verdicts[0].law, said: stopped };
	});
}

// a trap breaks the law, except where the browser itself ends the trial
function trapVerdict(failure) {
	if (isStackOverflow(failure)) return `${UNTESTED}, its trial ran out of stack`;
	return failure instanceof WebAssembly.RuntimeError || failure instanceof WebAssembly.Exception ? FAILED : `${UNTESTED}, its trial needs the page: ${failure.message}`;
}
