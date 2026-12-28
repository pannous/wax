exec(open('../fix4.py').read().split("edit('standing.lean'")[0])
edit('patterns.lean',[
("/-- A form a module computes once: the globals of its word and of whether it is there, and the number it gives. -/\nstructure Keep where\n  form : Form\n","/-- A number a module computes once: the globals of its word and of whether it is there. -/\nstructure Keep where\n"),
("  filled : globalidx\n  value : Int\n","  filled : globalidx\n  value : Int\nderiving DecidableEq, Repr\n"),
])
edit('compiled.lean',[
("keep ∈ m.kept → Compiled m size gives false (.arm :: labels) slots [keep.form] [.int] code after → Compiled m size gives last labels slots [keep.form] [.int] (kept_code keep code) slots",
 "keep ∈ m.kept → numbered m fuel form = some keep.value → Compiled m size gives false (.arm :: labels) slots [form] [.int] code after → Compiled m size gives last labels slots [form] [.int] (kept_code keep code) slots"),
("/-- A constant's code: what the module keeps,","""/-- The number of a form made of numbers alone, where a machine has room for it. -/
def numbered (m : Module) : Nat → Form → Option Int
  | _, .number n => some n
  | fuel + 1, .call key [] => match m.constant key with
    | some form => numbered m fuel form
    | none => none
  | fuel + 1, .call key [one, other] => match m.operator key, numbered m fuel one, numbered m fuel other with
    | some (operation, 2), some a, some b => match rowOf operation with
      | some row => match row.gives a b with
        | .int n => if (row.divides = true → b ≠ 0) ∧ n.natAbs.log2 < Language.Forms.leastUnsaidBits then some n else none
        | _ => none
      | none => none
    | _, _, _ => none
  | _, _ => none

/-- A constant's code: what the module keeps,"""),
])
edit('sound.lean',[
("  kept : ∀ keep ∈ signatures.kept, ∀ state, Language.Forms.Ends program state keep.form state (.value (.int keep.value))\n",""),
("  | kept known inner ih =>","  | kept known number inner ih =>"),
("    have means := carries.kept _ known state\n","    have means := numbered_is carries _ number state\n"),
("theorem row_means (right","""theorem outgrown_is (known : rowOf operation = some row) (state : State) : state.outgrown operation [.int a, .int b] = match (state.operate operation [.int a, .int b]).2 with | .value (.int n) => decide (Language.Forms.leastUnsaidBits ≤ n.natAbs.log2) | _ => false := by
  have named : row.name = operation := by simpa using List.find?_some known
  subst named; cases row <;> rfl
/-- A form of numbers alone gives its number. -/
theorem numbered_is (carries : Carries program functions m heap signatures) : ∀ fuel {form n}, numbered signatures fuel form = some n → ∀ state, Language.Forms.Ends program state form state (.value (.int n)) := by
  intro fuel
  induction fuel with
  | zero => intro form n h; cases form <;> simp only [numbered, Option.some.injEq, reduceCtorEq] at h; subst h; exact fun _ => .number
  | succ fuel ih =>
    intro form n h state
    unfold numbered at h
    split at h
    · cases h; exact .number
    · next same => cases same; split at h <;> try cases h
      next known =>
      obtain ⟨_, name, defined⟩ := carries.constant _ _ known
      exact Language.Forms.Ends.call (values := []) .nil defined rfl (ih h _) (by simp [Language.Forms.called])
    · next same => cases same; split at h <;> try cases h
      next known one other =>
      split at h <;> try cases h
      next row is =>
      split at h <;> try cases h
      next gives =>
      split at h <;> cases h
      next asked =>
      obtain ⟨name, parameters, apart, count, defined⟩ := carries.operator _ _ known
      refine word_ends defined apart count (.prim (.cons (ih one state) (.cons (ih other state) .nil)) ?_ (by simp))
      have means := row_operates is asked.1 state
      rw [gives] at means
      rw [Program.operate, outgrown_is is, means]
      simp [Nat.not_le.mpr asked.2]
    · cases h
theorem row_means (right"""),
("""  have named : row.name = operation := by simpa using List.find?_some known
  have reads : state.outgrown operation [.int a, .int b] = match (state.operate operation [.int a, .int b]).2 with | .value (.int n) => decide (Language.Forms.leastUnsaidBits ≤ n.natAbs.log2) | _ => false := by
    subst named; cases row <;> rfl
  rw [reads, means, is] at fits
""","""  rw [outgrown_is known, means, is] at fits
"""),
])
t=open('sound.lean').read()
i=t.index("theorem outgrown_is"); j=t.index("/-- A form of numbers alone gives"); block=t[i:j]; t=t[:i]+t[j:]
k=t.index("theorem row_asked"); t=t[:k]+block+t[k:]
open('sound.lean','w').write(t)
