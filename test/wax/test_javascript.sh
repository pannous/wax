#!/usr/bin/env bash
# `use js` natively (wiki/use.md "JavaScript", lib/native/js.wax): a hidden web view answers, which only a Mac has; the
# page's own answers are checked by test_playground.sh
source "$(dirname "$0")/compile.sh"
[ "$(uname)" = Darwin ] || { skipped "JavaScript natively" "no web view here"; exit "$failures"; }
wax=$(tools_built) || exit 1
folder=$(mktemp -d "$data/javascript.XXXXXX")
# js_says <program>: what the program prints
js_says() { echo "$1" >"$folder/program.wax"; "$wax" --no-window --mute "$folder/program.wax" 2>&1; }

check "the sample reads numbers, texts and objects of JavaScript" "$("$wax" --no-window --mute "$tree/samples/modules/javascript.wax" 2>&1)" "2
36
wax.pannous.com
https://wax.pannous.com/docs?lang=en#top"
check "a global's functions and values" "$(js_says 'use js Math
print Math.max(2, 3)
print Math.PI')" "3
3.141592653589793"
check "lists and maps cross as they are" "$(js_says 'use js JSON
print JSON.stringify([1, {a: 2}])')" '[1,{"a":2}]'
check "an object's member is set" "$(js_says 'use js URL
page = URL("https://a.org/docs")
page.hash = "top"
print page.href')" "https://a.org/docs#top"
check "a member named like a library's word is the object's" "$(js_says 'use js URL
page = URL("https://a.org/docs?lang=en")
print page.searchParams.get("lang")')" "en"
check "a wax function given is one JavaScript calls" "$(js_says 'use js Array
print Array.from([1, 2], x => x * 2)')" "[2, 4]"
check "a failure of JavaScript is caught" "$(js_says 'use js URL
print try URL("nowhere") else "no address"')" "no address"
# `wax app check` reads the page at the app window's size, so a box that scrolls has room for its text
echo 'html{ body{ p{ "plain text" }; pre{ style: "overflow:auto;max-height:180px"; "boxed text" } } }' >"$folder/page.wax"
check "wax app check says the text in a box that scrolls" "$("$wax" app check "$folder/page.wax" 2>&1 | grep text)" "plain text
boxed text"
exit $((failures > 0))
