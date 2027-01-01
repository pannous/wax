// The laws the shown program states, checked beside its run in a Worker of their own (law-worker.js), which only a
// program stating a law starts: what it found stands under the report, whatever became of the check. The next run and
// Stop end it. Needs KEYWORDS (keywords.js) and the page's words (playground.js).

const STATES_LAWS = KEYWORDS.laws ? new RegExp(`^\\s*(?:${KEYWORDS.laws.join("|")})\\b`, "m") : /(?!)/;
const LAW_CHECK_LIMIT_MS = 120_000;
const CHECKING_LAWS = "checking the laws…";
const LAW_FALSE = /^FAILED(?:, )?/;
const LAW_OPEN = /^(?:Untested|Unproven)(?:, )?/;
const LAW_PLACE = /^(?:\S+\.wax )?line (\d+:\d+): /;
let lawCheck; // the check going on: {worker, timer}

const showLaws = (...items) => $("laws").replaceChildren(...items);
const lawsNote = (...content) => diagnostic("note", "", ...content);
const lawsUnchecked = why => showLaws(diagnostic("warning", "", `the laws were not checked: ${why}`));

// the check ended before its answer, `why` shown where one went on; what the run before showed goes without one
function endLawCheck(why) {
	const ended = lawCheck;
	clearTimeout(ended?.timer);
	ended?.worker.terminate();
	lawCheck = undefined;
	if (!why) showLaws();
	else if (ended) lawsUnchecked(why);
}

async function checkLaws(code, file) {
	endLawCheck();
	if (!STATES_LAWS.test(code)) return;
	const worker = new Worker(ofPage(`law-worker.js${PLAYGROUND_VERSION ? `?${new URLSearchParams({ [BUILD_PARAMETER]: PLAYGROUND_VERSION.built })}` : ""}`));
	const check = lawCheck = { worker, timer: setTimeout(() => endLawCheck(`no answer in ${LAW_CHECK_LIMIT_MS / 1000} s`), LAW_CHECK_LIMIT_MS) };
	showLaws(lawsNote(CHECKING_LAWS));
	worker.onerror = event => lawCheck === check && endLawCheck(event.message || WORKER_ENDED);
	worker.onmessage = ({ data: { laws, failure, loaded } }) => {
		if (lawCheck !== check) return;
		if (loaded) keepLoaded(loaded);
		endLawCheck(failure);
		if (laws) showLaws(...lawItems(laws));
	};
	const kept = await keptInDatabase();
	worker.postMessage({ code, file, kept, files: loadedCompiler.files, libraries: loadedCompiler.libraries });
}

// the false laws with what breaks them, those neither proved nor false with why, and a line of the proved ones
function lawItems(laws) {
	const proved = laws.filter(({ said }) => said.startsWith("Proved")).map(({ law }) => law);
	const others = laws.filter(({ said }) => !said.startsWith("Proved")).map(({ law, said }) => {
		const isFalse = LAW_FALSE.test(said);
		const reason = said === "Axiom" ? "it is assumed" : said === "Tested" ? "it held for every value tried" : said.replace(isFalse ? LAW_FALSE : LAW_OPEN, "");
		const place = reason.match(LAW_PLACE)?.[1];
		return { isFalse, item: diagnostic(isFalse ? "error" : "warning", place, "the law ", code(law), isFalse ? " is false" : " is not proved", reason && `: ${reason.replace(LAW_PLACE, "")}`) };
	});
	const shown = [...others.filter(({ isFalse }) => isFalse), ...others.filter(({ isFalse }) => !isFalse)].map(({ item }) => item);
	return proved.length ? [...shown, lawsNote("proved: ", ...proved.flatMap((law, at) => at ? [", ", code(law)] : [code(law)]))] : shown;
}
