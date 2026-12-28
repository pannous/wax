import re
def sub(f, pairs):
    s = open(f).read()
    for a, b in pairs:
        assert s.count(a) == 1, (f, a[:70], s.count(a))
        s = s.replace(a, b)
    open(f, 'w').write(s)
hold = '''/-- Every form typed does as its type says, in runs of this depth. -/
def Hold (G : Ground L World) (program : Program) (depth : Nat) : Prop := ∀ {variables : List (String × Kind)} {gives kind : Kind} {form : Form}, Types L program variables gives form kind → (variables.map (·.1)).Nodup →
  ∀ {world : World} {beside : List (Nat × Object)} {lists : List Filled} {state : State}, Inside G variables world beside lists state → Comes G variables gives world beside lists state kind (run program depth state form)
'''
sub('typed_holds.lean', [(hold, '')])
long = 'function.parameters.length = signature.given.length'
answers = '(∀ depth, Answers G program depth function signature)'
sub('typing.lean', [('/-- Every function of the lexicon is typed, or a door: what it does is proven of itself. -/\n', hold + '''/-- Every function of the lexicon keeps the promise of its signature, in runs of this depth. -/
def Keeps (G : Ground L World) (program : Program) (depth : Nat) : Prop := ∀ {key : String} {signature : Signature}, L.signed key signature →
  ∃ function, program.function key = some function ∧ function.parameters.length = signature.given.length ∧ Answers G program depth function signature
/-- A door: what it does is proven of itself, from what all others do in shorter runs. -/
def Opens (G : Ground L World) (program : Program) (function : Function) (signature : Signature) : Prop :=
  ∀ depth, (∀ less, less < depth → Hold G program less ∧ Keeps G program less) → Answers G program depth function signature
/-- Every function of the lexicon is typed, or a door. -/
'''), (answers, 'Opens G program function signature')])
sub('derived.lean', [(answers, 'Opens G program function signature'),
  ('∀ depth, Answers G program depth function ⟨[], given, gives⟩) : Entry', 'Opens G program function ⟨[], given, gives⟩) : Entry')])
sub('doors.lean', [('∀ depth, Typing.Answers G_ exported depth function ⟨[], given, gives⟩', 'Typing.Opens G_ exported function ⟨[], given, gives⟩'),
  ('⟨function, known_, fits, door known_ fits does_⟩', '⟨function, known_, fits, fun depth _ => door known_ fits does_ depth⟩')])
s = open('typed_sound.lean').read()
i = s.index('/-- What is typed does as its type says. -/'); j = s.index('#print axioms kept_promise')
s = s[:i] + '''/-- What is typed does as its type says, and every function of the lexicon keeps the promise of its signature. -/
theorem holds_keeps (typed : Typed G program) (depth : Nat) : Hold G program depth ∧ Keeps G program depth := by
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    have hold : Hold G program depth := match depth, ih with
      | 0, _ => by intro variables gives kind form types single world beside lists state inside; exact trivial
      | depth + 1, ih => @step _ _ _ _ typed depth fun less small => ih less (Nat.lt_succ_of_le small)
    refine ⟨hold, fun {key signature} signed => ?_⟩
    obtain ⟨function, there, long, answer | ⟨variables, single, within, body⟩⟩ := typed.signed key signature signed
    · exact ⟨function, there, long, answer depth ih⟩
    · exact ⟨function, there, long, answers (fun less low => (Nat.lt_or_eq_of_le low).elim (fun low => (ih less low).1) fun is => is ▸ hold) single within body⟩
theorem holds (typed : Typed G program) (depth : Nat) : Hold G program depth := (holds_keeps typed depth).1
theorem kept_promise (typed : Typed G program) {key : String} {signature : Signature} (signed : L.signed key signature) (depth : Nat) : ∃ function, program.function key = some function ∧ function.parameters.length = signature.given.length ∧ Answers G program depth function signature :=
  (holds_keeps typed depth).2 signed
''' + s[j:]
open('typed_sound.lean', 'w').write(s)
