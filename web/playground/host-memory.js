// The memory one running program may hold (a part of host.js, which says how parts work; the page loads it too): what the
// host allocates for a run, GPU buffers and textures and canvases, is counted here in the Worker that allocates it and
// told to the page, which adds what the browser measures and stops a program over the limit (playground.js memoryUsed).

const MEMORY_LIMIT = 2 * 2 ** 30; // bytes: the budget of one running program, everything it holds together
const MEMORY_TOLD_STEP = 16 * 2 ** 20; // the page hears of a change of this many bytes

const inGigabytes = bytes => `${(bytes / 2 ** 30).toFixed(2)} GB`;
const overMemory = (used, limit = MEMORY_LIMIT) => `stopped: the program used ${inGigabytes(used)} of memory, over the limit of ${inGigabytes(limit)}`;

const memoryHeld = new Map(); // what this Worker allocated for the run → its bytes
const memoryHolder = `${self.location.pathname} ${performance.timeOrigin}`; // this Worker among the program's, for the page
let bytesHeld = 0, bytesTold = 0;

function tellMemory(bytes) {
	bytesTold = bytes;
	self.postMessage({ type: "memory", holder: memoryHolder, bytes });
}

// asked before an allocation: one that takes this Worker over the limit is never made
function roomFor(bytes) {
	if (bytesHeld + bytes <= MEMORY_LIMIT) return;
	tellMemory(bytesHeld + bytes);
	throw new Error(overMemory(bytesHeld + bytes));
}

// `thing` holds that many bytes from now on, 0: none any more
function holds(thing, bytes) {
	bytesHeld += bytes - (memoryHeld.get(thing) ?? 0);
	bytes > 0 ? memoryHeld.set(thing, bytes) : memoryHeld.delete(thing);
	if (Math.abs(bytesHeld - bytesTold) >= MEMORY_TOLD_STEP) tellMemory(bytesHeld);
}

globalThis.addHostPart?.({ givenBack: givesBackMemory });
// everything the run allocated here given back, a GPU buffer or texture destroyed
function givesBackMemory() {
	[...memoryHeld.keys()].forEach(thing => thing.destroy?.());
	memoryHeld.clear();
	bytesHeld = 0;
	if (bytesTold) tellMemory(0);
}
