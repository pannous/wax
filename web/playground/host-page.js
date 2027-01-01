// The words of the page's own library (native/window.wax, gpu.wax, sound.wax: `mouse from 'page'`), a part of host.js, which says how
// parts work; needs host-media.js, host-sound.js and host-gpu.js. A text reaches them as the address of its bytes and a NUL in the
// program's memory, a list<int32> as the address of its cells, which the program reads back after the call

// a value read already, where a word of host-gpu.js reads one of the program's (its `plain`)
const given = value => ({ plain: value });

const linesOf = text => text.split("\n").filter(Boolean);
// an answer without its last line ends, as natively
const answerText = answer => answer.replace(/[\r\n]+$/, "");
// a value of JavaScript's as JSON carries it to the program: an object without a plain form as its handle (host.js handleOf)
const carried = value => {
	if (typeof value === "function") return handleOf(value);
	if (typeof value !== "object" || value === null) return value ?? null;
	if (Array.isArray(value) || ArrayBuffer.isView(value)) return Array.from(value, carried);
	return isPlainObject(value) ? Object.fromEntries(Object.entries(value).map(([name, item]) => [name, carried(item)])) : handleOf(value);
};

addHostPart({
	imports: (holder, hooks) => {
		const memory = () => holder.exports.memory.buffer;
		const textAt = address => {
			const bytes = new Uint8Array(memory(), Number(address));
			return decode(bytes.slice(0, bytes.indexOf(0)));
		};
		const jsonAt = address => given(JSON.parse(textAt(address)));
		// a shader's values, each list handed over before them (floats_handed) as the Float32Array it was copied into
		let handed = [];
		const valuesAt = address => {
			const values = JSON.parse(textAt(address), (name, value) => value?.handed === undefined ? value : name === INDICES_NAME || name === INDIRECT_NAME ? Array.from(handed[value.handed]) : handed[value.handed]);
			handed = [];
			return given(values);
		};
		// a list's 32-bit cells copied out of and into the program's memory, where a list may start at any byte
		const cellsAt = (address, count) => new Int32Array(memory().slice(Number(address), Number(address) + count * Int32Array.BYTES_PER_ELEMENT));
		const cellsGiven = (address, values) => new Uint8Array(memory(), Number(address)).set(new Uint8Array(Int32Array.from(values).buffer));
		const painting = pixels => {
			if (!hooks.paint) throw new Error("paint: no canvas here; it draws in the playground page");
			return pixels;
		};
		const pixelsPainted = (words, width, height, scale) => hooks.paint(changedFrame(holder, words, width, height), width, height, undefined, undefined, scale);
		// a shader's painting: the page canvas it was drawn into, by its id, else its pixels
		const shaderShown = (shown, width, height) => {
			holder.paintedFrame = undefined;
			if (typeof shown === "number") return hooks.paint(undefined, width, height, shown);
			hooks.paint(paintFrame(holder, halvesOf(shown), width, height), width, height, undefined, true);
		};
		// a word that paints a frame, the program's pause after it (host.js framePainted)
		const frame = paint => holder.pausing((...values) => { paint(...values); return holder.framePainted(); });
		const covered = (words, size) => textCoverage(textAt(words), Number(size));
		// the answer of the last compute shader as the program's codepoints, read by answer_filled
		let answer = "";
		// the sound file decoded last, read by decoded_filled
		let decoded;
		return { page: {
			system_value: name => holder.imports.host.system_value(name),
			set_system_value: (name, value) => holder.imports.host.set_system_value(name, value),
			picture_painted: frame((pixels, width, height) => {
				[width, height] = painting([Number(width), Number(height)]);
				const halves = new Int32Array(2 * width * height);
				cellsAt(pixels, width * height).forEach((word, at) => { halves[2 * at] = word; });
				const scale = holder.paintScale ?? 1;
				holder.paintScale = undefined;
				pixelsPainted(shadedWords(halves, width * height), width, height, scale);
			}),
			shader_painted: frame((shader, width, height, values) => {
				[width, height] = painting([Number(width), Number(height)]);
				shaderShown((holder.gpuPainted ?? holder.gpuRendered)(textAt(shader), width, height, valuesAt(values)), width, height);
			}),
			shader_rendered: (shader, width, height, values, pixels) =>
				cellsGiven(pixels, holder.gpuRendered(textAt(shader), Number(width), Number(height), valuesAt(values))),
			floats_handed: (floats, count) => BigInt(handed.push(new Float32Array(cellsAt(floats, Number(count)).buffer)) - 1),
			gpu_ready: () => BigInt(gpuPaints(holder)),
			fields_made: (width, height, names) => holder.gpuFields.made(width, height, jsonAt(names)),
			pass_recorded: (shader, fields, into, values) => holder.gpuFields.recorded(given(textAt(shader)), fields, given(textAt(into)), valuesAt(values)),
			fields_shown: frame((shader, fields, width, height, values) =>
				shaderShown(holder.gpuFields.shown(given(textAt(shader)), fields, width, height, valuesAt(values)), Number(width), Number(height))),
			fields_pictured: (shader, fields, width, height, values, pixels) =>
				cellsGiven(pixels, holder.gpuFields.pictured(given(textAt(shader)), fields, width, height, valuesAt(values))),
			fields_narrow: () => BigInt(holder.gpuFields.format() === "rgba8unorm"),
			arrays_computed: (shader, arrays, workgroups) => {
				answer = holder.gpuArraysComputed(textAt(shader), JSON.parse(textAt(arrays)), Number(workgroups));
				return BigInt(answer.length);
			},
			answer_filled: codes => cellsGiven(codes, Array.from(answer, letter => letter.charCodeAt(0))),
			coverage_size: (words, size) => BigInt(covered(words, size).length),
			coverage_filled: (words, size, cells) => {
				const levels = covered(words, size);
				cellsGiven(cells, levels);
			},
			// what the page tells the program and the program answers (driver.js toldProgram)
			page_told: () => textGiven(holder, holder.told),
			// the requests of `use net` (native/requests.wax), their header lines one text
			url_got: (url, headers) => textGiven(holder, answerText(getSync(textAt(url), 0, false, linesOf(textAt(headers))))),
			url_posted: (url, headers, body) => textGiven(holder, answerText(postSync(textAt(url), textAt(body), linesOf(textAt(headers))))),
			// what `use js` asks of JavaScript (native/javascript.wax), a promise waited for where the browser can
			// (answered by this Worker, never by the page: the API key and the owner's token in the page's storage stay out of reach)
			js_answered: holder.pausing(request => {
				const { held, member, arguments: values } = JSON.parse(textAt(request));
				const label = `js ${typeof held === "string" ? held : held.type}.${member}`;
				if (values?.some(value => value?.$callback !== undefined)) throw new Error(`${label}: the playground gives JavaScript no function of the program`);
				const found = foreignRuntimes.get("js").call(held, member, values);
				if (typeof found?.then !== "function") return textGiven(holder, JSON.stringify(carried(found)));
				return holder.suspendable ? found.then(value => textGiven(holder, JSON.stringify(carried(value)))) : refusedPromise(label, found);
			}),
			page_answered: answer => { holder.answered = textAt(answer); },
			// asked at the end of a run with timers: a site is a page, in the playground a program that shows its markup or
			// answers requests, whose timers the page then runs (host-timers.js)
			page_kept: () => BigInt(holder.timed = Boolean(hooks.isPage || holder.answered !== undefined || holder.exports["page_request()"])),
			samples_sounded: (samples, count, rate, channels) => {
				holder.sounded(Array.from(cellsAt(samples, Number(count)), sample => sample + SAMPLE_OFFSET), Number(rate), Number(channels));
			},
			file_sounded: path => { STD_ADAPTERS.sound.play_file.call({ holder }, textAt(path)); },
			file_decoded: (path, rate, channels) => {
				decoded = decodedSound(textAt(path), Number(rate), Number(channels));
				return BigInt(decoded.values.length);
			},
			decoded_filled: (format, values) => {
				cellsGiven(format, [decoded.rate, decoded.channels]);
				cellsGiven(values, decoded.values);
			},
			message_sent: (port, message, count) =>
				self.sendMidi?.(textAt(port), Array.from(cellsAt(message, Number(count))), self.voiceSounded?.(0).at),
		} };
	},
});
