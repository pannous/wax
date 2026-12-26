exec(open('../fix4.py').read().split("edit('standing.lean'")[0])
t=open('checks.lean').read()
t=t.replace("Module.kept_fits","Module.sized_fits").replace("def Module.kept ","def Module.sized ").replace("(m.kept key type)","(m.sized key type)").replace("m.kept key one","m.sized key one").replace("simp only [kept] <;>","simp only [sized] <;>")
open('checks.lean','w').write(t)
edit('checks.lean',[
("def reads (m : Module) (size : Nat) (gives : Ty) : Nat →","""/-- The constant this code computes once and keeps, its number that of these forms. -/
def keeping (m : Module) (fuel : Nat) (forms : List Form) (code : List instr) : Option (Keep × Form × List instr × List instr) := match forms, code with
  | [form], .GLOBAL_GET filled :: .IF (._RESULT (some (.numtype (.inn .I64)))) [.GLOBAL_GET held] inside :: rest => match m.kept.find? (·.filled = filled) with
    | some keep => if keep.held = held ∧ keep.filled = filled ∧ numbered m fuel form = some keep.value then some (keep, form, inside, rest) else none
    | none => none
  | _, _ => none
theorem keeping_is (h : keeping m fuel forms code = some (keep, form, inside, rest)) : forms = [form] ∧ keep ∈ m.kept ∧ numbered m fuel form = some keep.value ∧
    code = [.GLOBAL_GET keep.filled, .IF (._RESULT (some (.numtype (.inn .I64)))) [.GLOBAL_GET keep.held] inside] ++ rest := by
  unfold keeping at h
  split at h <;> try cases h
  split at h <;> try cases h
  next found =>
  split at h <;> cases h
  next is => obtain ⟨rfl, rfl, number⟩ := is; exact ⟨rfl, List.mem_of_find?_eq_some found, number, rfl⟩

def reads (m : Module) (size : Nat) (gives : Ty) : Nat →"""),
("""  | fuel + 1, last, labels, slots, forms, code =>
    (reads_one""","""  | fuel + 1, last, labels, slots, forms, code => match keeping m fuel forms code with
    | some (keep, form, inside, rest) => match (reads m size gives fuel false (.arm :: labels) slots [form] inside).map plain with
      | some ([.int], _, [.GLOBAL_SET held, .CONST (.I32 1), .GLOBAL_SET filled, .GLOBAL_GET again]) => if held = keep.held ∧ filled = keep.filled ∧ again = keep.held then some ([.int], slots, rest) else none
      | _ => none
    | none => (reads_one"""),
("""    simp only [reads, Option.map_eq_some_iff] at h
    obtain""","""    unfold reads at h
    split at h
    · next keeps =>
      obtain ⟨rfl, member, number, rfl⟩ := keeping_is keeps
      split at h <;> try cases h
      next read =>
      split at h <;> cases h
      next is =>
      obtain ⟨rfl, rfl, rfl⟩ := is
      obtain ⟨used, rfl, compiled⟩ := ih.plain read
      exact ⟨_, rfl, .kept member number compiled⟩
    simp only [Option.map_eq_some_iff] at h
    obtain"""),
])
edit('decoded.lean',[
(""" | .differing => "carried_xor(int, int) → int\"""",""" | .differing => "carried_xor(int, int) → int"
  | .shift_left => "carried_shifted(int, int) → int" | .shift_right => "carried_shifted_right(int, int) → int\""""),
(".both, .either, .differing].map fun r",".both, .either, .differing, .shift_left, .shift_right].map fun r"),
(", ((rootOf (typesOf m)).map (·.1)).getD 0⟩\n",""", [], ((rootOf (typesOf m)).map (·.1)).getD 0⟩
  /- the constants computed once: a function of no parameters that asks a global whether another holds its number -/
  let known := moduleOf program places []
  let places : Places := { places with kept := program.functions.filterMap fun f => do
    let place ← names.lookup (inForms f.key)
    let code ← m.funcs[place - taken]?
    match code.body, numbered known 100 f.body with
    | [.GLOBAL_GET filled, .IF _ [.GLOBAL_GET held] _], some value => some ⟨held, filled, value⟩
    | _, _ => none }
"""),
("toExpr places.bounds, toExpr places.root]","toExpr places.bounds, toExpr places.kept, toExpr places.root]"),
("/-- `compiled_functions name","deriving instance ToExpr for Keep\n\n/-- `compiled_functions name"),
])
