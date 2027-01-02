#!/usr/bin/env bash
# The playground (web/playground, a copy of warp's on wax's compiler): built from this checkout, its tour's first
# examples and their samples show what they promise in headless Chrome, without console errors
# (web/playground/test_in_browser.py, the check the Pages workflow gates a deploy on).
source "$(dirname "$0")/compile.sh"
# the tour's examples checked: its first, a text, and a refusal the page shows
EXAMPLES="hello text conditions"
# the node that runs the page's compiler; it traps in 22 (unreachable)
NODE_RUNS_PAGE=26
page_node=$(command -v "node$NODE_RUNS_PAGE" || echo node)
bash "$tree/web/playground/build.sh" --compiler "$compiler" >/dev/null || { check "the playground builds" "no" "yes"; exit 1; }
# programs run by the page's worker code in node (page_programs.mjs), where no browser is
programs=$(mktemp -d "$data/page-programs.XXXXXX")
cat >"$programs/window.wax" <<'WAX'
use window
window.width = 320
print "window ${window.width} by ${window.height}"
WAX
cat >"$programs/circle.wax" <<'WAX'
use raylib
InitWindow(200, 200, "circle")
while not WindowShouldClose() {
	BeginDrawing()
	DrawCircle(100, 100, 40.0, 0xFF0000FF)
	EndDrawing()
}
WAX
cat >"$programs/fetched.wax" <<'WAX'
use net
print fetch("http://page.test/wax-seed.lock")
WAX
cat >"$programs/spelled.wax" <<'WAX'
use uniscript
print uniscript("<:alpha> <:fracture A>")
WAX
cat >"$programs/scripted.wax" <<'WAX'
use js Math
use js URL
page = URL("https://a.org/docs?lang=en")
print "js ${Math.max(2, 3)} ${page.hostname} ${page.search}"
WAX
echo 'print "edited to ${40 + 2}"' >"$programs/edited.wax"
cat >"$programs/counted.wax" <<'WAX'
use json
print "counted ${#json.parse("[1, 2]")}"
WAX
echo 'print undefined_word' >"$programs/mistaken.wax"
echo 'print (1 + 2]' >"$programs/unclosed.wax"
# a file its folder lists and the server does not give
ln -s nowhere "$programs/gone.wax"
echo "use \"${programs#"$tree"/}/gone.wax\"" >"$programs/lost.wax"
if [ "$("$page_node" -p 'process.versions.node.split(".")[0]')" -lt $NODE_RUNS_PAGE ]; then echo "⊘ page programs: node $("$page_node" --version) traps in the page's compiler, they need $NODE_RUNS_PAGE"; else
	paged=$("$page_node" "$tree/test/wax/page_programs.mjs" "$tree" "$tree/samples" "$programs"/{window,circle,fetched,spelled,scripted}.wax 2>&1) || echo "$paged"
	check "the page's window takes the width a program gives it" "$(echo "$paged" | grep -o 'window 320 by .*')" "window 320 by 480"
	check "a raylib program paints its frames in the page" "$(echo "$paged" | grep -c 'circle.wax  frames 6')" "1"
	check "fetch gives a program the text of a file the page serves" "$(echo "$paged" | grep -cF "$(cat "$tree/wax-seed.lock")")" "1"
	check "uniscript is spelled out in the page" "$(echo "$paged" | grep -o 'α 𝔄')" "α 𝔄"
	check "a program reaches the page's JavaScript" "$(echo "$paged" | grep -o 'js 3 .*')" "js 3 a.org ?lang=en"
	edited=$("$page_node" "$tree/test/wax/page_programs.mjs" --waiting "$tree" "$tree/samples" "$programs"/{edited,mistaken,spelled,counted,unclosed,scripted}.wax 2>&1)
	check "an edit compiled by the waiting compiler prints what it says" "$(echo "$edited" | grep -o 'edited to 42')" "edited to 42"
	check "the waiting compiler names an edit's mistake" "$(echo "$edited" | grep -c 'undefined_word')" "1"
	check "an edit after a mistake uses its library" "$(echo "$edited" | grep -o 'α 𝔄')" "α 𝔄"
	check "an edit that uses another library than the code before it finds its words" "$(echo "$edited" | grep -o 'counted 2')" "counted 2"
	check "an edit after an open bracket is compiled by the waiting compiler" "$(echo "$edited" | grep -o 'js 3 .*')" "js 3 a.org ?lang=en"
	check "a listed file that does not arrive is named with its status" "$("$page_node" "$tree/test/wax/page_programs.mjs" "$tree" "$tree/samples" "$programs/lost.wax" 2>&1 | grep -o 'gone.wax did not arrive .*' | sort | uniq -c | xargs)" "1 gone.wax did not arrive and is read as empty: HTTP 404"
fi
# no browser is started on the Mac, and the cloud has none: the Playground workflow runs the whole tour
if [ "$(uname)" = Darwin ] || ! command -v agent-browser >/dev/null; then echo "⊘ the tour in the page: skipped, no browser here"; else
	checked=$(cd "$tree" && python3 web/playground/test_in_browser.py --examples $EXAMPLES 2>&1)
	check "the tour's first examples show what they promise in the page" "$(echo "$checked" | grep '^FAIL' | head -3)" ""
	check "the page loads" "$(echo "$checked" | grep -c '^ok   (loading the page)')" "1"
	# a program the compiler does not compile shows what the compiler said, never only its status
	refused=$(cd "$tree" && python3 web/playground/test_in_browser.py --examples "changing variables" 2>&1)
	check "the page shows the compiler's own words for a program it does not compile" "$(echo "$refused" | grep -c 'wrote no module')" "0"
	# a program that keeps all it makes is stopped, the page saying how much memory it used, and runs the next program and a sample
	growing="(a program growing without end is stopped, saying how much memory it used, and the page stays usable)"
	stopped=$(cd "$tree" && python3 web/playground/test_in_browser.py --examples "$growing" 2>&1)
	check "a program over the page's memory limit is stopped, the page usable after it" "$(echo "$stopped" | grep -cF "ok   $growing")" "1"
fi
exit $((failures > 0))
