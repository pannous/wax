#!/usr/bin/env bash
# a compiler that also says what each function costs to type and to write, in data/linked/counting: its ready modules are
# data/linked/compiler's, whose build mark it takes
cd "$(dirname "$0")/.." || exit 1
source scripts/lib/wax-beside.sh
store=/Volumes/Worktrees/Build/wax-store/wax1-$(wax_compiler_key "$PWD" "$(wax_seed_found)")
made=$PWD/data/linked/counting
rm -rf "$made" && cp -c -R "$store" "$made" && cd "$made" || exit 1
python3 - <<'P'
import re
def patched(path, old, new):
    text = open(path).read(); assert text.count(old) == 1, (path, old, text.count(old)); open(path, "w").write(text.replace(old, new))
patched("core/stage.wax", "costed(stage: Stage, work: () -> T) as T := {", '''class FunctionLedger { running: text; since: int; spent: map<text, int> }
function_costs = FunctionLedger("outside", 0, {})
function_charged(next: text) as text := {
	charged = function_costs.running
	if clock_time_get(0, 1, 0) != 0 { return charged }
	now = memory_int(0)
	function_costs.spent[charged] = (function_costs.spent.get(charged) ?? 0) + now - function_costs.since
	function_costs.running = next
	function_costs.since = now
	charged
}
function_costed(name: text, work: () -> T) as T := {
	if not stage_costs.on { return work() }
	outer = function_charged(name)
	done = work()
	function_charged(outer)
	done
}
costed(stage: Stage, work: () -> T) as T := {''')
patched("core/stage.wax", "	cost_charged(stage_costs.running)\n", '	cost_charged(stage_costs.running)\n	function_charged("outside")\n	for key in function_costs.spent.keys { eprint("F\\t${function_costs.spent[key]}\\t${key}") }\n')
patched("core/analyze/calls.wax", "			body_typed(typed, definition, name, parameters, body, letters, written, s)\n", '			function_costed("type\\t${file_of(name)}\\t${definition.key}\\t${definition.parameters.map(t => if t == ø then "?" else type_text(t))}\\t${typed.arguments.map(type_text)}", () => { body_typed(typed, definition, name, parameters, body, letters, written, s); 0 })\n')
patched("core/emit/functions.wax", "function_bodied(form: Define, p: Emission) := match form {", 'function_bodied(form: Define, p: Emission) := function_costed("emit\\t${file_of(defined_name(form))}\\t${function_key(form)}\\t\\t", () => { function_bodied_plain(form, p); 0 })\nfunction_bodied_plain(form: Define, p: Emission) := match form {')
P
"$OLDPWD/scripts/job-slot.sh" wax --heap-mb 3900 wax1.wasm --sources --fast compiler.wax counting.wasm 2>&1 | tail -5; ls -la counting.wasm wax1.wasm
