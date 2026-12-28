#!/usr/bin/env python3
"""The joining function through the halves of a loaded module."""
import re
from pathlib import Path

def put(name, *pairs):
    p = Path(name); t = p.read_text()
    for old, new, times in pairs:
        assert t.count(old) == times, (name, t.count(old), old[:70])
        t = t.replace(old, new)
    p.write_text(t)

put("loaded.lean",
 ("/-- What the module's start leaves for one half,", "/-- The function that joins texts is written so. -/\ndef Joined (functions : Array funcinst) (m : moduleinst) (places : Places) : Prop := ∀ place, places.join = some place → ∃ made, places.spelling = some made ∧ Joining functions m made place\n\n/-- What the module's start leaves for one half,", 1),
 ("  joining : ∀ place, places.join = some place → ∃ made, places.spelling = some made ∧ Joining functions m made place\n", "  joining : Joined functions m places\n", 1))
put("halves.lean",
 ("(refusing : Layout.Refusing program)", "(refusing : Layout.Refusing program) (joining : Layout.Joined functions m program)", 1),
 ("(refusing : Layout.Refusing runtime)", "(refusing : Layout.Refusing runtime) (joining : Layout.Joined functions m runtime)", 1),
 ("  refusing := refusing\n", "  refusing := refusing\n  joining := joining\n", 2),
 ("/-- A function written so compares two texts,", '''/-- A function of the module is there with the code written for it. -/
theorem coded_from {s s' : store} {module : module_} {m : moduleinst} {eas : List externaddr} (is : leaves s module eas = some (s', m)) (types : types_right [] module.types = true) {x : funcidx} {place : typeidx} {declared : List local_} {code : List instr}
    (own : (funcsxa eas).length ≤ x.toNat) (written : module.funcs[x.toNat - (funcsxa eas).length]? = some ⟨place, declared, code⟩)
    (takes : function_written (written_types module.types) place taken given = true) : Layout.Coded s'.FUNCS m x taken given declared.length code := by
  obtain ⟨address, type, at_address, found, known⟩ := left_function is own written
  obtain ⟨takes, gives, expands, b, a⟩ := function_is (leaves_typed is types) takes known
  exact ⟨address, _, takes, gives, place, declared, at_address, found, rfl, expands, a, b, rfl, rfl⟩
rests_on coded_from
/-- A function written so compares two texts,''', 1))
d = Path("decoded.lean").read_text()
line = re.search(r'\(names\.lookup "joined[^\n]*|\(names\.lookup "[^"]*==[^\n]*', d)
print(d[d.index("let places : Places := ⟨slow, texts, builtOf"):].split("\n")[0][300:])
