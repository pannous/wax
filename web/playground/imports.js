// The {module, name, kind} of each import a module's bytes declare, read from its import section. Not
// WebAssembly.Module.imports: Safari 27 throws "unable to produce import descriptors" for any module importing a
// function with a GC reference (anyref, eqref) in its signature, as the task words do.
// Shared by the playground's workers, the host parts that need it (src/web/site.rs prepends it to them) and the uniscript
// page (web/uniscript/build.sh copies it): function declarations and nothing else, as a site with two such parts
// declares it twice, which a top-level const could not
function importDescriptors(bytes) {
	const WASM_HEADER_BYTES = 8;
	const IMPORT_SECTION = 2;
	const IMPORT_KINDS = ["function", "table", "memory", "global", "tag"]; // the kinds of WebAssembly.Module.imports, by their byte
	const REFERENCE_WITH_HEAP_TYPE = [0x63, 0x64]; // (ref null ht), (ref ht): a heap type follows
	const LIMITS_HAVE_MAXIMUM = 1;
	const view = new Uint8Array(bytes);
	let at = WASM_HEADER_BYTES;
	const number = () => {
		let value = 0, shift = 0, byte;
		do { byte = view[at++]; value += (byte & 0x7F) * 2 ** shift; shift += 7; } while (byte & 0x80);
		return value;
	};
	const name = () => { const length = number(); return new TextDecoder().decode(view.subarray(at, at += length)); };
	const valueType = () => { if (REFERENCE_WITH_HEAP_TYPE.includes(view[at++])) number(); };
	const limits = () => { const flags = view[at++]; number(); if (flags & LIMITS_HAVE_MAXIMUM) number(); };
	const skipDescription = {
		function: number,
		table: () => { valueType(); limits(); },
		memory: limits,
		global: () => { valueType(); at++; },
		tag: () => { at++; number(); },
	};
	while (at < view.length) {
		const section = view[at++], sizeAt = at, size = number(), end = at + size;
		if (section !== IMPORT_SECTION) { at = end; continue; }
		const place = { sizeAt, start: at, end };
		const entries = Array.from({ length: number() }, () => {
			const moduleAt = at, module = name(), moduleEnd = at;
			const entry = { module, moduleAt, moduleEnd, name: name(), kind: IMPORT_KINDS[view[at++]] };
			skipDescription[entry.kind]();
			return entry;
		});
		return Object.assign(entries, { place });
	}
	return [];
}

// the module with each imported module's name as `renamed` gives it
function importsRenamed(bytes, renamed) {
	const number = value => value < 0x80 ? [value] : [value & 0x7F | 0x80, ...number(value >>> 7)];
	const entries = importDescriptors(bytes);
	if (!entries.place) return bytes;
	const { sizeAt, start, end } = entries.place;
	const section = [];
	let copied = start;
	for (const { module, moduleAt, moduleEnd } of entries) {
		const name = new TextEncoder().encode(renamed(module));
		section.push(bytes.subarray(copied, moduleAt), Uint8Array.from(number(name.length)), name);
		copied = moduleEnd;
	}
	section.push(bytes.subarray(copied, end));
	const size = section.reduce((sum, part) => sum + part.length, 0);
	const parts = [bytes.subarray(0, sizeAt), Uint8Array.from(number(size)), ...section, bytes.subarray(end)];
	const module = new Uint8Array(parts.reduce((sum, part) => sum + part.length, 0));
	parts.reduce((at, part) => (module.set(part, at), at + part.length), 0);
	return module;
}
