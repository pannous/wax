// The page of a built site (`wax build --site`, lib/site/command.wax): app.wasm runs in site-worker.js as the playground runs a program,
// and this page keeps the DOM. It morphs in the markup the program renders (lib/markup.wax page_shown) after main,
// each element event (markup.js elementEvent: the handler page_event runs) and each timer. A program with routes
// (lib/router.wax) gets the page's requests: its address first, then each link followed, the back button and each form
// (host-routes.js requestOf, answerOf). Shared memory needs cross-origin isolation, which a static
// host gives through coi-serviceworker.js (registered here, then the page reloads once).
// Needs markup.js, markup-forms.js, canvas.js, task-workers.js, kept-database.js and host-routes.js.

const SITE_ROOT = "warp-root";
const SITE_MODULE = "app.wasm";
const SITE_WORKER = "web/playground/site-worker.js";
// the folder a host serves the site in, `/` or a project's `/shop/`: a route `/users/2` has the address `/shop/users/2`,
// and the folder's index.html is the route `/`
const SITE_FOLDER = new URL(".", location.href).pathname;
const SITE_INDEX = "index.html";
const routeOf = path => {
	const inside = path.startsWith(SITE_FOLDER) ? path.slice(SITE_FOLDER.length) : path.slice(1);
	return ROOT_PATH + (inside === SITE_INDEX ? "" : inside);
};
const addressOf = route => SITE_FOLDER + route.slice(1);

// resolves once no reload for isolation is coming: a Worker started before would have its request aborted (Firefox:
// NS_BINDING_ABORTED)
const siteStarts = new Promise(start => {
	if (self.crossOriginIsolated || !("serviceWorker" in navigator) || sessionStorage.getItem("isolating")) return start();
	navigator.serviceWorker.register("coi-serviceworker.js").then(() => {
		sessionStorage.setItem("isolating", "1");
		if (navigator.serviceWorker.controller) start();
		else location.reload();
	}, start);
});

const root = () => document.getElementById(SITE_ROOT);
let worker; // site-worker.js, which runs the program
let serving = false; // whether the program has routes, which answer the page's requests
let navigated = false; // the next page shown follows a link: the focus moves there

function request(method, target, body = "") {
	worker.postMessage({ request: requestOf(method, target, body), referer: routeOf(location.pathname) });
}

// the answer of the program's routes: its page shown, a redirect followed (the address moves along), a failure on the
// console
function served({ served, method, referer }) {
	if (!serving) followSiteLinks(path => { navigated = true; request("GET", path); });
	serving = true;
	const { redirect, failed, html, text } = answerOf(served, method, referer);
	if (redirect) {
		history.replaceState(null, "", addressOf(redirect));
		return request("GET", redirect);
	}
	if (failed || html === undefined) return console.error("warp:", text);
	show(html);
}

function show(html) {
	if (html === undefined) return;
	morphChildren(root(), parsedHtml(html));
	if (navigated) focusRoute(root());
	navigated = false;
}

// a form with no handler of its own goes to the program's routes, as a browser sends it to `wax serve`
function submitted(event, found) {
	if (found || !serving) return;
	event.preventDefault();
	const form = event.target;
	const method = (form.getAttribute("method") ?? "get").toUpperCase();
	const encoded = new URLSearchParams(new FormData(form, event.submitter)).toString();
	const target = routeOf(new URL(form.getAttribute("action") ?? "", location.href).pathname);
	request(method, method === "GET" ? `${target}?${encoded}` : target, method === "GET" ? "" : encoded);
}

async function startSite() {
	await siteStarts;
	worker = serveTaskWorkers(new Worker(SITE_WORKER)); // task-workers.js
	worker.onmessage = ({ data }) => {
		show(data.html);
		if (data.served !== undefined) served(data);
		if (data.dispatch) dispatchToPage(data.dispatch); // card page-custom-event
		if (data.stored) keepValue(data.stored.name, data.stored.value, data.stored.file);
		if (data.keep) keepInDatabase(data.keep);
		if (data.clipboard !== undefined) copyText(data.clipboard);
		if (data.clipboardRead) pasteInto(data.clipboardRead);
		if (data.soundDecode) decodeSoundInto(data.soundDecode.shared, data.soundDecode.url, data.soundDecode.bytes);
		if (data.pageCall) answerPageCall(data.pageCall.shared, data.pageCall.request, worker);
		if (data.paint) showPainting(root(), wholePainting(data.paint));
		if (data.print) (data.print.stream === 2 ? console.error : console.log)(data.print.text.replace(/\n$/, ""));
		if (data.failure) console.error("warp:", data.failure);
	};
	if (globalThis.pointerMessage) { // canvas.js: the pointer for the program's system values
		const shared = pointerMessage();
		if (shared) worker.postMessage(shared);
		followPointer(document.body);
	}
	worker.postMessage({ start: { module: new URL(SITE_MODULE, document.baseURI).href, stored: keptValues(), session: keptValues([SESSION_STORE]), kept: await keptInDatabase(), request: requestOf("GET", routeOf(location.pathname) + location.search) } });
	listenToElements(root(), (found, happened) => {
		if (happened.type === "submit") submitted(happened, found);
		if (found) worker.postMessage(found);
	});
}

// a painting of the program (canvas.js) in the one canvas after the root, which the root's markup morphing leaves alone:
// an animation's frames are drawn into it, a painting of another size replaces it
function showPainting(root, painting) {
	const shown = root.nextElementSibling?.matches("canvas.painting") ? root.nextElementSibling : undefined;
	if (shown && sameSize(shown, painting)) return drawn(shown, painting);
	const canvas = paintingCanvas(painting);
	if (shown) shown.replaceWith(canvas);
	else root.after(canvas);
}

startSite();
