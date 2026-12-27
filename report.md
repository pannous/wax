# Cloud landing suite: land-cloud-library-word-of-nat-2
## Setup warnings
none

- Branch: land-cloud-library-word-of-nat-2, 3e3e6a3 "test: two laws are about the program's own functions, evenly, oddly and counted"; first parent 40b572b; origin/main 57b8a5e
- Areas: whole suite (no cloud-areas line). Areas asked: (none). Areas run: all 490 test files (all had result files).
- Baseline: 2366a25, 6 hours ago (chore: wax full suite)
- This run: wax tests: 6050 ✓, 335 ✗, 20 ⊘ skipped in 490 tests, 7143 s
- Baseline:  wax tests: 6058 ✓, 338 ✗, 20 ⊘ skipped in 488 tests, 8372 s
- Native wax built: hello green with tree compiler (no build errors noted). Compiler packed: yes (wax1-13347ac53133822c, 5.1M).
- Run: ~120 min (first attempt vanished without a summary after ~2 h; restarted). Samples folder present.

## NEWLY FAILING (11)
- ✗ a law computes through functions calling each other, reached through a third
- ✗ lib/fractions.wax compiles alone
- ✗ lib/money.wax compiles alone
- ✗ samples/apps/invoice_report.wax compiles
- ✗ samples/apps/invoice_report.wax prints its kept text
- ✗ samples/apps/recipe_scaler.wax compiles
- ✗ samples/apps/recipe_scaler.wax prints its kept text
- ✗ test/apps/recipe_scaler.wax prints what test/apps/expected/recipe_scaler.txt holds
- ✗ test_enum_page.wax compiled and ran
- ✗ test_fractions.wax compiled and ran
- ✗ test_money.wax compiled and ran

Details: lib/fractions.wax line 10:1 "fraction is a function every program has, line 7 of quotients.wax, which takes these types already: give this one another name…" breaks lib/fractions, lib/money, invoice_report, recipe_scaler and test_fractions/test_money/test_enum_page. Also: "a law computes through functions calling each other, reached through a third": got "a: …mutual_third.wax line 4:1: the kernel refuses what typing made of this function: refused by value type…".

## NEW lines: none counted separately
## NEWLY PASSING: 14
- ✗ JavaScript's constructor names the init
- ✗ Python's __init__ names the init
- ✗ a Python list comes back as a list
- ✗ a match that misses a case proves nothing
- ✗ a proof apart from its law proves it
- ✗ a proof in a module the program uses proves its law
- ✗ and gives its first operand when it is falsy
- ✗ channel "chat" is the machine-wide channel of that name, listening from its assignment on
- ✗ chat = channel "chat"
- ✗ chat.send("hi")
- ✗ it is the last result at the top level
- ✗ it is the last statement's value
- ✗ last_doubled = it * 2
- ✗ ⋁ and ∧ are or and and, ∧ binding tighter
