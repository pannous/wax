// Timers of a page (lib/timers.wax), used by the playground's worker.js and a built site's site-worker.js: once the run's
// main is over, the page asks the program for the timer that is due (page_timers). A program that shows no page runs its
// timers itself, at its run's end

// a browser's timer waits no longer: a later one is asked for again then
const LONGEST_WAIT_MS = 2 ** 31 - 1;
// page_timers' answer once it ran one: ask again at once
const TIMER_RAN = "0";

// the program's timers from now on, asked for anew after each event, as a handler may start one: `shown(failure)` after
// each that ran, with what a failing one said, which ends them for good, and once there are timers or none any more (holder.timed)
function driveTimers(holder, shown) {
	holder.stopTimers?.();
	if (holder.timersEnded) return;
	const askIn = milliseconds => {
		const handle = setTimeout(ask, Math.min(milliseconds, LONGEST_WAIT_MS));
		holder.stopTimers = () => clearTimeout(handle);
	};
	const ask = async () => {
		const { answer, failure } = await timersAsked(holder);
		const timed = Boolean(answer);
		const changed = timed !== Boolean(holder.timed);
		holder.timed = timed;
		if (timed) askIn(Number(answer));
		if (failure !== undefined || changed || answer === TIMER_RAN) shown(failure);
	};
	askIn(0);
}

// the program's answer, none once a timer ended the program (`exit(0)`) or failed, with what it said
async function timersAsked(holder) {
	try {
		return { answer: await toldProgram(holder, "page_timers") };
	} catch (failure) {
		holder.timersEnded = true;
		if (!(failure instanceof WasiExit)) return { failure: raisedMessage(holder.exports, failure) };
		return { failure: failure.code ? `the timer's block exited (status ${failure.code})` : undefined };
	}
}

// what the page says it listens to (playground.js listenTo)
const timerLabels = holder => holder.timed ? ["timers"] : [];
