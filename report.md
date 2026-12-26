# Cloud landing suite report

## Setup warnings
none

Branch: land-cloud-own-function-passed-over, 7acc714 — feature(minor): a call that passes over the program's own function for the library's says so, naming both
First parent: ab07a3f; origin/main: ab07a3f
Areas asked: (none) — whole suite (no cloud-areas line); Areas run: whole suite (487 tests)
Baseline: bfd78da, 2 hours ago (hourly full suite): 6024 ✓, 347 ✗, 20 ⊘ in 486 tests
This run: wax tests: 6028 ✓, 368 ✗, 20 ⊘ skipped in 487 tests, 7834 s
Samples folder present; test_samples.sh ran.

## NEWLY FAILING by test name (29; normalized names, several are fragments of multi-line failures, mostly from test_reader/format-type tests):
✗   a
✗ (a * not b) + c → (a * not b) + c: got "  get(pattern: text, answer: function), line 70 of router.wax\n  get(m: map<K, V>, key: K) as V?, line 117 of maps.wax: is_form(headers: map<text, text>): bool := (headers.get(\"content-type\") ?? \"\").s …\n(a * not b) + c", expected "(a * not b) + c"
✗ [a - 1] → [a - 1]: got "  get(pattern: text, answer: function), line 70 of router.wax\n  get(m: map<K, V>, key: K) as V?, line 117 of maps.wax: is_form(headers: map<text, text>): bool := (headers.get(\"content-type\") ?? \"\").s …\n[a - 1]", expected "[a - 1]"
✗ [a -1] → [a, -1]: got "  get(pattern: text, answer: function), line 70 of router.wax\n  get(m: map<K, V>, key: K) as V?, line 117 of maps.wax: is_form(headers: map<text, text>): bool := (headers.get(\"content-type\") ?? \"\").s …\n[a, -1]", expected "[a, -1]"
✗ a WAGI request answered CGI-style: got "hint: /home/user/wax/data/wax-tests/wax1-56679a91ec8c28c8/bin/wax-seed/lib/router.wax line 51:52: the program's own get does not take (map<text, text>, text), so this calls the other:\n  get(pattern: text, answer: function), line 70 of router.wax\n  get(m:
✗ a b (c) → a b (c): got "  get(pattern: text, answer: function), line 70 of router.wax\n  get(m: map<K, V>, key: K) as V?, line 117 of maps.wax: is_form(headers: map<text, text>): bool := (headers.get(\"content-type\") ?? \"\").s …\n  get(pattern: text, answer: function), line 70 of router.wa
✗ a b(c) → a b(c): got "  get(pattern: text, answer: function), line 70 of router.wax\n  get(m: map<K, V>, key: K) as V?, line 117 of maps.wax: is_form(headers: map<text, text>): bool := (headers.get(\"content-type\") ?? \"\").s …\n  get(pattern: text, answer: function), line 70 of router.wax\
✗ a b:c → a b: c: got "  get(pattern: text, answer: function), line 70 of router.wax\n  get(m: map<K, V>, key: K) as V?, line 117 of maps.wax: is_form(headers: map<text, text>): bool := (headers.get(\"content-type\") ?? \"\").s …\n  get(pattern: text, answer: function), line 70 of router.wax\n
✗ a law computes through functions calling each other, reached through a third: got "hint: mutual_third.wax line 1:47: the program's own odd does not take (int), so this calls the other:\n  odd(n: nat) as bool, line 2 of mutual_third.wax\n  odd(n: int) as bool, line 32 of numbers.wax: even(n: nat)
✗ a list of a subtype's values computes: got "hint: strip_list.wax line 2:8: the program's own count does not take (list<int>), so this calls the other:\n  count(xs: list<nat>) as int, line 1 of strip_list.wax\n  count(x: T) as int, line 36 of lists.wax: law r: count([1, 2]) == 2 := refl\nhint: /h
✗ a list of notes plays one after the other, a chord at once: got hint: /home/user/wax/data/wax-tests/wax1-56679a91ec8c28c8/bin/wax-seed/lib/math.wax line 176:31: the program's own floor does not take (float), so this calls the other:
✗ a plus b → a + b: got "  get(pattern: text, answer: function), line 70 of router.wax\n  get(m: map<K, V>, key: K) as V?, line 117 of maps.wax: is_form(headers: map<text, text>): bool := (headers.get(\"content-type\") ?? \"\").s …\na + b", expected "a + b"
✗ a proposition with a witness stands beside a page's markup: got "hint: /home/user/wax/data/wax-tests/wax1-56679a91ec8c28c8/bin/wax-seed/lib/router.wax line 51:52: the program's own get does not take (map<text, text>, text), so this calls the other:\n  get(pattern: text, answer: function), line 7
✗ a-b → a - b: got "  get(pattern: text, answer: function), line 70 of router.wax\n  get(m: map<K, V>, key: K) as V?, line 117 of maps.wax: is_form(headers: map<text, text>): bool := (headers.get(\"content-type\") ?? \"\").s …\na - b", expected "a - b"
✗ a: b c d → a: b c d: got "  get(pattern: text, answer: function), line 70 of router.wax\n  get(m: map<K, V>, key: K) as V?, line 117 of maps.wax: is_form(headers: map<text, text>): bool := (headers.get(\"content-type\") ?? \"\").s …\na: b c d", expected "a: b c d"
✗ a:'HIO' b:3 c:{x:1} → a:"HIO" b:3 c: { x: 1 }: got "  get(pattern: text, answer: function), line 70 of router.wax\n  get(m: map<K, V>, key: K) as V?, line 117 of maps.wax: is_form(headers: map<text, text>): bool := (headers.get(\"content-type\") ?? \"\").s …\na:\"HIO\" b:3 c: { x: 1 }", expe
✗ a:{x:1} → a: { x: 1 }: got "  get(pattern: text, answer: function), line 70 of router.wax\n  get(m: map<K, V>, key: K) as V?, line 117 of maps.wax: is_form(headers: map<text, text>): bool := (headers.get(\"content-type\") ?? \"\").s …\na: { x: 1 }", expected "a: { x: 1 }"
✗ a{
✗ blah a b c # note
✗ body(style='blue'){a(link)} → body(style = "blue"){ a(link) }: got "  get(pattern: text, answer: function), line 70 of router.wax\n  get(m: map<K, V>, key: K) as V?, line 117 of maps.wax: is_form(headers: map<text, text>): bool := (headers.get(\"content-type\") ?? \"\").s …\nbody(style = \"b
✗ display's words compile: got hint: /home/user/wax/data/wax-tests/wax1-56679a91ec8c28c8/bin/wax-seed/lib/math.wax line 188:42: the program's own sqrt does not take (float), so this calls the other:
✗ every playing word compiles: got hint: /home/user/wax/data/wax-tests/wax1-56679a91ec8c28c8/bin/wax-seed/lib/math.wax line 176:31: the program's own floor does not take (float), so this calls the other:
✗ not a and b → not a and b: got "  get(pattern: text, answer: function), line 70 of router.wax\n  get(m: map<K, V>, key: K) as V?, line 117 of maps.wax: is_form(headers: map<text, text>): bool := (headers.get(\"content-type\") ?? \"\").s …\nnot a and b", expected "not a and b"
✗ pga_draw's words compile: got hint: /home/user/wax/data/wax-tests/wax1-56679a91ec8c28c8/bin/wax-seed/lib/math.wax line 188:42: the program's own sqrt does not take (float), so this calls the other:
✗ wax format closes a pair of signs: got "  abs(v: list<float>) as list<float>, line 200 of math.wax\n  abs(x: int) as int, line 48 of types.wasm: circumfix operator ‖ ‖ := abs\n  floor(v: list<float>) as list<float>, line 197 of math.wax\n  floor(x: float) as float, line 276 of prelude.wax: c
✗ x = f(a) ?? return text 0 → x = f(a) ?? return text 0: got "  get(pattern: text, answer: function), line 70 of router.wax\n  get(m: map<K, V>, key: K) as V?, line 117 of maps.wax: is_form(headers: map<text, text>): bool := (headers.get(\"content-type\") ?? \"\").s …\nx = f(a) ?? return text 
✗ x = f(a) ?? return ø → x = f(a) ?? return ø: got "  get(pattern: text, answer: function), line 70 of router.wax\n  get(m: map<K, V>, key: K) as V?, line 117 of maps.wax: is_form(headers: map<text, text>): bool := (headers.get(\"content-type\") ?? \"\").s …\nx = f(a) ?? return ø", expected
✗ x = p . x+1 → x = p.x + 1: got "  get(pattern: text, answer: function), line 70 of router.wax\n  get(m: map<K, V>, key: K) as V?, line 117 of maps.wax: is_form(headers: map<text, text>): bool := (headers.get(\"content-type\") ?? \"\").s …\nx = p.x + 1", expected "x = p.x + 1"
✗ z = a ?? if c {1} else {2} → z = a ?? if c { 1 } else { 2 }: got "  get(pattern: text, answer: function), line 70 of router.wax\n  get(m: map<K, V>, key: K) as V?, line 117 of maps.wax: is_form(headers: map<text, text>): bool := (headers.get(\"content-type\") ?? \"\").s …\nz = a ?? if c { 1 

## NEWLY PASSING (8):
✗ Ruby's for … end works too
✗ a function of a number given a map maps its values
✗ a list plus a text shows the list
✗ a single entry in braces is a pair
✗ for x in 0..3; rubyish += x; end
✗ log([1, 100], 10)
✗ wax verify: a law with its proof is Proved
✗ yes ≈ 2

NEW (file not in baseline): not separately determined; none noted.
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-56679a91ec8c28c8, 5.0M).
Setup 33 s; run 131 min (the language_proof and samples tests were the slow ones).
