INCOMPLETE: native (test_native.sh not run: nothing under native paths changed since origin/main)

# Cloud landing suite: land-cloud-todo-samples-run

## Setup warnings
none

- Branch: land-cloud-todo-samples-run, 7149a68 "chore: cloud run of todo-samples-run on main"; first parent 4db5bef; origin/main 581bf9b
- Areas (from cloud-areas line): Areas asked: app cli events native samples site 
- Areas run: site samples cli app events (native skipped by run.sh); files: test_app.wax.txt test_app_wanted.wax.txt test_cli.wax.txt test_events.wax.txt test_cli.wax.txt test_cli_wanted.wax.txt test_hello.sh.txt test_samples.sh.txt test_site.wax.txt 
- Baseline: d15daec, 3 hours ago, full suite 6429 ✓, 288 ✗ (not comparable in size)
- This run: wax tests: 82 ✓, 3 ✗, 3 ⊘ skipped in 8 tests, 2025 s; failed: test_app_wanted.wax wax/test_cli_wanted.wax wax/test_samples.sh
- NEWLY FAILING (not in baseline, run.sh also lists it as a regression not in test/reds.txt):
  - ✗ samples/web/page_custom_event.wax prints its kept text: got "< <!doctype html><html><head></head><body><div><button>Save</button><p>nothing saved yet</p></div></body></html> ---", expected (empty)
- Other reds, already red in baseline: test_app_wanted (a check line's steps ... : objc_autoreleasePoolPush missing, Linux), wax/test_cli_wanted (debug build mode names file and line: got no, expected yes)
- NEW lines (files absent in baseline): none
- Newly passing: 0
- Native wax built: yes (hello green, 8 s)
- Compiler packed: yes (wax1-d1ba67f0a5a8b371, 7.3M)
- Setup: 39 s; run: 34 min
