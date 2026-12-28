import re
p='knot/grounds.lean'; s=open(p).read()
mark="/-- What the environment is asked"  # not here
lem='''/-- An atom of a name is what that name's atoms are. -/
syntax "atom_is " str : tactic
macro_rules | `(tactic| atom_is $word) => `(tactic| (intro atom; generalize is : ($word : String) = name at atom; cases atom <;> first | (exact absurd is (by decide)) | skip))
theorem AtomOf.term_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Term" value → ∃ term, Held objects term value := by atom_is "Term"; rename_i held; exact ⟨_, held⟩
theorem AtomOf.owner_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Owner" value → ∃ id, Named objects id value := by atom_is "Owner"; rename_i named; exact ⟨_, named⟩
theorem AtomOf.level_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Level" value → ∃ level : Level, value = level.held := by atom_is "Level"; exact ⟨_, rfl⟩
theorem AtomOf.shape_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Shape" value → ∃ term, Shaped objects term value := by atom_is "Shape"; rename_i shaped; exact ⟨_, shaped⟩
theorem AtomOf.shortcut_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Shortcut" value → ∃ shortcut : Shortcut, value = .case shortcut.named [] := by atom_is "Shortcut"; exact ⟨_, rfl⟩
theorem AtomOf.local_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Local" value → ∃ one, Binding objects one value := by atom_is "Local"; rename_i binds; exact ⟨_, binds⟩
theorem AtomOf.environment_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Environment" value → value = .object s.r.record := by atom_is "Environment"; rfl
theorem AtomOf.checker_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Checker" value → ∃ (address list : Nat) (fields : List (String × Value)) (names : List String) (levels : Value) (items : List Value), value = .object address ∧ objects[address]? = some (.record "Checker" fields) ∧
    fields.lookup "environment" = some (.object s.r.record) ∧ fields.lookup "levels" = some levels ∧ Items objects (names.map .text) levels ∧ fields.lookup "hypotheses" = some (.object list) ∧ (list, .list items) ∈ s.r.beside := by
  atom_is "Checker"; rename_i there environment levels names hypotheses among; exact ⟨_, _, _, _, _, _, rfl, there, environment, levels, names, hypotheses, among⟩
theorem AtomOf.literals_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Literals" value → ∃ address a b c d e, value = .object address ∧ objects[address]? = some (.record "Literals" [("number", a), ("text", b), ("truth", c), ("yes_case", d), ("no_case", e)]) ∧ ∀ value ∈ [a, b, c, d, e], ∃ term, Held objects term value := by
  atom_is "Literals"; rename_i there each; exact ⟨_, _, _, _, _, _, rfl, there, each⟩
theorem AtomOf.numbers_is {s : Setting} {objects : List Object} {value : Value} : AtomOf s objects "Numbers" value → ∃ counting, Numbers s.world counting s.r.counts objects value := by atom_is "Numbers"; rename_i says; exact ⟨_, says⟩
'''
i=s.index("theorem Setting.own_is")
s=s[:i]+lem+s[i:]
open(p,'w').write(s)
p='knot/grounds_read.lean'; s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
r("    cases atom with | term held =>\n","    obtain ⟨_, held⟩ := atom.term_is\n")
r("    cases atom with | local_ binds =>\n    obtain ⟨address,","    obtain ⟨_, address,")
r(" := binds\n"," := atom.local_is\n")
r("    cases atom with | checker there environment levels names hypotheses among =>\n","    obtain ⟨address, list, fields, _, _, _, rfl, there, environment, levels, names, hypotheses, among⟩ := atom.checker_is\n")
r("    cases atom with | literals there each =>\n","    obtain ⟨address, _, _, _, _, _, rfl, there, each⟩ := atom.literals_is\n")
r("    cases atom with | numbers says =>\n","    obtain ⟨_, says⟩ := atom.numbers_is\n")
r("  | literals | numbers | integers | given | core =>\n    cases atom\n","  | literals | numbers | integers | given | core =>\n    cases atom.environment_is\n")
r("(each : Each (Is L","(each : Typing.Each (Is L")
r(": Each (Is L (AtomOf s objects) objects) types parts := by",": Typing.Each (Is L (AtomOf s objects) objects) types parts := by")
r("cases one; exact .level (.parameter _)","cases one; exact .level (.parameter _)")
r("cases one with | atom one => cases one with | level level => exact .level (.successor level)","cases one with | atom one => obtain ⟨level, rfl⟩ := one.level_is; exact .level (.successor level)")
r("cases one with | atom one => cases one with | term held => exact .kind (by simp) held","cases one with | atom one => obtain ⟨_, held⟩ := one.term_is; exact .kind (by simp) held")
r("""    cases atom with | @shape term _ shaped =>
""","""    obtain ⟨term, shaped⟩ := atom.shape_is
""")
r("    cases atom with | shortcut other => cases whole; exact .nil","    obtain ⟨_, rfl⟩ := atom.shortcut_is; cases whole; exact .nil")
r("cases is; cases atom with | shortcut one => exact","cases is; obtain ⟨one, rfl⟩ := atom.shortcut_is; exact")
open(p,'w').write(s)
