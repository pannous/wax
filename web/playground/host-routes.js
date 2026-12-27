// The routes of a page (a part of host.js, which says how parts work): a program with routes (lib/router.wax)
// answers the page's requests, which the page writes (requestOf) and reads the answers of (answerOf), from the playground's address bar, links and forms or a built site's (followSiteLinks, focusRoute). A built site loads this
// file twice: the page for its requests, links and focus (without host.js), its Worker for the program's side

const ROOT_PATH = "/"; // the page path before any navigation (page_path)
// a form's fields as a browser posts them
const FORM_TYPE = "application/x-www-form-urlencoded";
// a redirect (a form's POST answered 303 See Other, lib/web.warp) is followed as a browser follows it: the GET of its
// Location
const REDIRECT_STATUSES = [301, 302, 303, 307, 308];

// a request of the page as the program's routes read it (lib/router.wax page_request); a body is a form's fields, urlencoded
function requestOf(method, target, body = "") {
	const [path, ...query] = target.split("?");
	return { method, path, query: query.join("?"), headers: body ? { "content-type": FORM_TYPE } : {}, body };
}

// the program's answer to a request: { redirect, the Location to GET } or { failed, html (an HTML body of a success),
// text }; a form's POST answered well goes back to the form's page, as web answers a browser (lib/web.wax http_served)
function answerOf(answered, method, referer) {
	const { status, headers, body } = JSON.parse(answered);
	const header = name => headers.findLast(line => line.toLowerCase().startsWith(`${name}: `))?.slice(name.length + 2);
	const redirect = REDIRECT_STATUSES.includes(status) ? header("location") : method === "POST" && status === 200 ? referer || ROOT_PATH : undefined;
	if (redirect) return { redirect };
	const failed = status >= 400;
	return { failed, html: !failed && header("content-type")?.startsWith("text/html") ? body : undefined, text: body };
}

// a built site (site.js): a click on a link to a page of this site, without a modifier key or another target, and the
// back button go to the program serving it with goTo(path) (History API), so the page morphs instead of reloading
function followSiteLinks(goTo) {
	document.addEventListener("click", happened => {
		const link = happened.target.closest?.("a[href]");
		if (!link || happened.defaultPrevented || happened.button !== 0 || happened.metaKey || happened.ctrlKey || happened.shiftKey || happened.altKey) return;
		if ((link.target && link.target !== "_self") || link.hasAttribute("download")) return;
		const url = new URL(link.href, location.href);
		if (url.origin !== location.origin) return;
		happened.preventDefault();
		const route = routeOf(url.pathname); // site.js, as addressOf
		const address = addressOf(route) + url.search;
		if (address !== location.pathname + location.search) history.pushState(null, "", address);
		goTo(route);
	});
	addEventListener("popstate", () => goTo(routeOf(location.pathname)));
}

// after going to another route, focus moves to what the route shows (notes/web_framework.md): its main
// heading, else its main region, else the page's root, so a screen reader reads the new page instead of staying on
// the link; made focusable without entering the tab order
const ROUTE_FOCUS_TARGETS = ["main h1", "h1", "main"];
function focusRoute(root) {
	const target = ROUTE_FOCUS_TARGETS.map(selector => root.querySelector(selector)).find(Boolean) ?? root;
	if (!target.hasAttribute("tabindex")) target.setAttribute("tabindex", "-1");
	target.focus();
}

if (globalThis.addHostPart) addHostPart({
	words: (holder, hooks, { program }) => ({
		// the path of the page shown (core/analysis/host_words.warp page_path)
		page_path: () => newGuestValue(program(), holder.pagePath ?? ROOT_PATH),
	}),
});
