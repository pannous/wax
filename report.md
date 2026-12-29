# Cloud landing suite: land-cloud-round-large-float

## Setup warnings
none

Areas asked: certificates check conditions_forms data_page debug direct_run_proof_steps effects exact examples_page fast_math for_page forest functions functions_calls functions_page functions_returns html int_page letters lists_page loops machine_math markup math modules number_page numbers optional_page pga pga_page reader rules samples strsim theory theory_arithmetic theory_effects theory_elaborate theory_induction theory_logic theory_nested theory_overloads theory_prelude_checked theory_prelude_numbers theory_proof_steps theory_statements theory_subtypes theory_untyped theory_values theory_verify timers tuple_page type_wanted units xml 
Areas run: all asked (cloud-areas line in the commit, not the whole suite); 80 tests ran, none NOT RUN

Branch: land-cloud-round-large-float 42c862e 'test: round-large-float in the cloud'; first parent ffa2fa8; main 6a12497
Baseline: e5305cb (3 hours ago, hourly full suite): wax tests: 6539 ✓, 287 ✗, 23 ⊘ skipped in 502 tests, 12062 s; fa
This run: wax tests: 1915 ✓, 150 ✗, 3 ⊘ skipped in 80 tests, 5573 s

NEWLY FAILING (2):
✗ wax/test_debug.wax: a trap's backtrace names its wax line
✗ wax/test_functions.wax: a crash's backtrace names the function it happened in
(run.txt also lists 'a function that gives nothing is no map's, at the user's line' of test_functions as regression not in reds.txt; it is red in the baseline too by name.)
NEW lines (file not in baseline): 0
NEWLY PASSING in the ran set: 0 (run.txt lists 2 fixed-green vs reds.txt: wax/test_theory.wax 'the axioms a law rests on', wax/test_theory_verify.wax 'a proposition implies itself by the function giving its proof')
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-6c076f834a357846, 7.8M). Setup: 39 s. Run: 93 min.
