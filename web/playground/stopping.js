// Safari ends a stopped Worker's loop only where it calls JavaScript each round: any other runs on, a core for each Stop
// (card safari-stop-spins). There a program's module counts its loops' rounds and asks every 2^16 of them whether the page
// wants the stop (playground.js newWorker: shared memory); then it reaches `unreachable`, which no program catches. The
// type and the two globals this takes are added behind the module's own, so nothing in it is renumbered

const STOP_ASKED = "stop asked"; // the added global the module exports, for the function it asks
// (module (import "" "stop" (memory 1 1 shared)) (func (export "asked") (result i32) i32.const 0 i32.atomic.load))
const STOP_ASKING = "0061736d010000000105016000017f020b01000473746f7002030101030201000709010561736b656400000a0a0108004100fe1002000b";

// how many LEB numbers follow an instruction, by its byte, or its number after a prefix byte: [from, to, count]
const numbersAfter = ranges => Object.fromEntries(ranges.flatMap(([from, to, count]) => Array.from({ length: to - from + 1 }, (_, step) => [from + step, count])));
const NUMBERS_AFTER = numbersAfter([[0x00, 0x01, 0], [0x05, 0x05, 0], [0x08, 0x08, 1], [0x0A, 0x0B, 0], [0x0C, 0x0D, 1], [0x0F, 0x0F, 0], [0x10, 0x10, 1], [0x11, 0x11, 2],
	[0x12, 0x12, 1], [0x13, 0x13, 2], [0x14, 0x15, 1], [0x1A, 0x1B, 0], [0x20, 0x26, 1], [0x3F, 0x42, 1], [0x45, 0xC4, 0], [0xD0, 0xD0, 1], [0xD1, 0xD1, 0],
	[0xD2, 0xD2, 1], [0xD3, 0xD4, 0], [0xD5, 0xD6, 1]]);
const NUMBERS_AFTER_PREFIXED = {
	0xFB: numbersAfter([[0, 1, 1], [2, 5, 2], [6, 7, 1], [8, 10, 2], [11, 14, 1], [15, 15, 0], [16, 16, 1], [17, 19, 2], [20, 23, 1], [24, 25, 4], [26, 30, 0]]), // garbage-collected values
	0xFC: numbersAfter([[0, 7, 0], [8, 8, 2], [9, 9, 1], [10, 10, 2], [11, 11, 1], [12, 12, 2], [13, 13, 1], [14, 14, 2], [15, 17, 1]]), // conversions, memories and tables
};
const hex = byte => `0x${byte.toString(16)}`;
const leb = value => value < 0x80 ? [value] : [value & 0x7F | 0x80, ...leb(value >>> 7)];
const heapType = index => index < 0x40 ? [index] : [index & 0x7F | 0x80, ...heapType(index >>> 7)]; // signed: from 0x40 on, a last byte is an abstract type

// the program's module with the question in its loops; one this cannot change runs without it, and the page says so
function moduleWithStopQuestion(bytes) {
	try {
		return new WebAssembly.Module(stoppable(bytes));
	} catch (failure) {
		const module = new WebAssembly.Module(bytes); // (an invalid program says its own error)
		self.postMessage({ type: "unstoppable", message: `Stop may leave this program's loops running, stopping.js cannot change it: ${failure.message}` });
		return module;
	}
}
function giveStop(exports, memory) {
	const question = Uint8Array.from(STOP_ASKING.match(/../g), byte => parseInt(byte, 16));
	if (STOP_ASKED in exports) exports[STOP_ASKED].value = new WebAssembly.Instance(new WebAssembly.Module(question), { "": { stop: memory } }).exports.asked;
}

function stoppable(bytes) {
	const TYPES = 1, GLOBALS = 6, EXPORTS = 7, CODE = 10;
	const importedGlobals = importDescriptors(bytes).filter(entry => entry.kind === "global").length; // imports.js
	let at = 8;
	const number = () => {
		let value = 0, shift = 0, byte;
		do { byte = bytes[at++]; value += (byte & 0x7F) * 2 ** shift; shift += 7; } while (byte & 0x80);
		return value;
	};
	const numbers = count => { while (count-- > 0) while (bytes[at++] & 0x80); };
	const each = read => { for (let left = number(); left > 0; left--) read(); };
	const valueType = () => { const byte = bytes[at++]; if (byte === 0x63 || byte === 0x64) numbers(1); };
	const blockType = () => bytes[at] === 0x63 || bytes[at] === 0x64 ? valueType() : numbers(1);
	const field = () => { valueType(); at++; };
	// the types an entry of the type section makes: a group's each
	const typesMade = () => {
		if (bytes[at] === 0x4E) { at++; let made = 0; each(() => made += typesMade()); return made; }
		if (bytes[at] === 0x50 || bytes[at] === 0x4F) { at++; each(number); }
		const form = bytes[at++];
		if (form === 0x60) { each(valueType); each(valueType); }
		else if (form === 0x5F) each(field);
		else if (form === 0x5E) field();
		else throw new Error(`a type of the form ${hex(form)}`);
		return 1;
	};
	const address = () => { if (number() & 0x40) numbers(1); numbers(1); };
	const listed = (counts, number, name) => {
		if (!(number in counts)) throw new Error(`the instruction ${name}`);
		numbers(counts[number]);
	};
	const instruction = () => {
		const code = bytes[at++];
		if (code >= 0x02 && code <= 0x04) blockType();
		else if (code === 0x0E) { each(number); numbers(1); }
		else if (code === 0x1C) each(valueType);
		else if (code === 0x1F) { blockType(); each(() => numbers(bytes[at++] < 2 ? 2 : 1)); }
		else if (code >= 0x28 && code <= 0x3E) address();
		else if (code === 0x43) at += 4;
		else if (code === 0x44) at += 8;
		else if (code in NUMBERS_AFTER_PREFIXED) { const second = number(); listed(NUMBERS_AFTER_PREFIXED[code], second, `${hex(code)} ${second}`); }
		else if (code === 0xFD) vector(number());
		else if (code === 0xFE) number() === 3 ? at++ : address();
		else listed(NUMBERS_AFTER, code, hex(code));
		return code;
	};
	const vector = lanes => {
		if (lanes <= 11 || lanes === 92 || lanes === 93) address();
		else if (lanes === 12 || lanes === 13) at += 16;
		else if (lanes >= 21 && lanes <= 34) at++;
		else if (lanes >= 84 && lanes <= 91) { address(); at++; }
		else if (lanes > 275) throw new Error(`the instruction 0xfd ${lanes}`);
	};
	const parts = [bytes.subarray(0, at)];
	const section = (id, contents) => {
		const size = contents.reduce((sum, part) => sum + part.length, 0);
		parts.push([id, ...leb(size)], ...contents);
	};
	// a section's entries with those added behind them
	const longer = (id, count, start, end, added) => section(id, [leb(count + added.length), bytes.subarray(start, end), ...added]);
	let asking, count; // the added type; the first added global
	const globalsLonger = (entries, start, end) => {
		count = importedGlobals + entries;
		longer(GLOBALS, entries, start, end, [[0x7F, 1, 0x41, 0, 0x0B], [0x63, ...heapType(asking), 1, 0xD0, ...heapType(asking), 0x0B]]);
	};
	const check = () => [0x23, ...leb(count), 0x41, 1, 0x6A, 0x24, ...leb(count), // count += 1
		0x23, ...leb(count), 0x41, 0xFF, 0xFF, 0x03, 0x71, 0x45, 0x04, 0x40, // if count & 0xFFFF == 0
		0x23, ...leb(count + 1), 0xD1, 0x45, 0x04, 0x40, 0x23, ...leb(count + 1), 0x14, ...leb(asking), 0x04, 0x40, 0x00, 0x0B, 0x0B, 0x0B]; // if asked != ø and asked() { unreachable }
	while (at < bytes.length) {
		const from = at, id = bytes[at++], size = number(), end = at + size;
		if (id === EXPORTS && count === undefined) globalsLonger(0, at, at); // (a module without globals has no section of them)
		if (id === TYPES) {
			const entries = number(), start = at;
			asking = 0;
			while (at < end) asking += typesMade();
			longer(id, entries, start, end, [[0x60, 0, 1, 0x7F]]);
		} else if (id === GLOBALS) {
			globalsLonger(number(), at, end);
		} else if (id === EXPORTS) {
			const name = new TextEncoder().encode(STOP_ASKED);
			longer(id, number(), at, end, [[name.length, ...name, 3, ...leb(count + 1)]]);
		} else if (id === CODE) {
			const checking = check(), bodies = [leb(number())];
			while (at < end) {
				const bodyEnd = number() + at, body = [];
				let copied = at, added = 0;
				each(() => { numbers(1); valueType(); }); // its locals
				while (at < bodyEnd) if (instruction() === 0x03) {
					body.push(bytes.subarray(copied, at), checking);
					copied = at;
					added += checking.length;
				}
				if (at !== bodyEnd) throw new Error(`a function's code, read to ${at}, ends at ${bodyEnd}`);
				const start = body.length ? body[0].byteOffset - bytes.byteOffset : copied;
				bodies.push(leb(bodyEnd - start + added), ...body, bytes.subarray(copied, bodyEnd));
			}
			section(id, bodies);
		} else parts.push(bytes.subarray(from, end));
		at = end;
	}
	const made = new Uint8Array(parts.reduce((sum, part) => sum + part.length, 0));
	parts.reduce((place, part) => (made.set(part, place), place + part.length), 0);
	return made;
}
