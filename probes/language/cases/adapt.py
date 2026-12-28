import re
def change(path, pairs):
    text = open(path).read()
    for old, new, count in pairs:
        assert text.count(old) == count, (path, old, text.count(old))
        text = text.replace(old, new)
    open(path, 'w').write(text)
change('factorial.lean', [
 ('def Same (program : Forms.Program) : Prop := program.function = exported.function', 'def Same (program : Forms.Program) : Prop := program.function = exported.function ∧ program.room ≠ .words', 1),
 ('def Room (program', 'def Fitting (program', 1),
 ('program.machine = true →', 'program.room = .machine →', 1),
 ('Room.less', 'Fitting.less', 1),
 ('Room program', 'Fitting program', 6),
 ('same ▸', 'same.1 ▸', 3),
 ('operation, Room]', 'operation, Fitting]', 2),
])
change('wasm/factorial.lean', [('.within) rfl before', '.within) ⟨rfl, nofun⟩ before', 1)])
change('wasm/terms.lean', [('(machine := true)', '(room := .machine)', 1)])
change('../../prove/forms_exported.wax', [('false⟩', '.endless⟩', 1)])
