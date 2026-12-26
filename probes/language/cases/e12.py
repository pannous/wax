from edit import edits
p="wasm/closures.lean"
s=open(p).read()
assert "def passed" not in s
s=s.rstrip()
assert s.endswith("end Language.Wasm")
s=s[:-len("end Language.Wasm")]+'''
/-- Some parameters, handed on in turn. -/
def passed : Nat → Nat → List instr
  | _, 0 => []
  | i, n + 1 => .LOCAL_GET (UInt32.ofNat i) :: passed (i + 1) n
theorem passed_runs {locals : Locals} : ∀ {vs : List val} {i : Nat} {stack : List val}, (∀ (j : Nat) v, vs[j]? = some v → At locals (UInt32.ofNat (i + j)) v) →
    straight locals stack (passed i vs.length) = some (locals, vs.reverse ++ stack) := by
  intro vs
  induction vs with
  | nil => intro _ _ _; rfl
  | cons v vs ih =>
    intro i stack there
    rw [List.length_cons, passed, straight_get (there 0 v rfl), ih fun j w is => by have := there (j + 1) w (by simpa using is); rw [Nat.add_assoc, Nat.add_comm 1]; exact this]
    simp
end Language.Wasm
'''
open(p,"w").write(s)
p="wasm/sound.lean"
edits(p,
("import spans\n","import spans\nimport closures\n"),
('''        have apart : (other == name) = false := beq_eq_false_iff_ne.mpr fun same => is (by simp [same])
''','''        have apart : (other == name) = false := beq_eq_false_iff_ne.mpr fun same => by simp [same] at is
'''),
('''      Compiled signatures (takes.length + declared.length) signature.gives true [] (entered 0 body.parameters signature.takes) [body.body] [type] code after
''','''      Compiled signatures (takes.length + declared.length) signature.gives true [] (entered 0 body.parameters signature.takes) [body.body] [type] code after
  /-- the function that stands in the table for one used as a value hands its parameters on: to that function itself, or, where it keeps some variables, to an
      inner function that is given the struct of these and takes them out of it first -/
  applied : ∀ key made, signatures.closures.lookup key = some made → ∃ kind x address callee place takes gives, signatures.kinds.lookup made.kind = some kind ∧ signatures.table[made.slot]? = some x ∧
    m.FUNCS[x.toNat]? = some address ∧ functions[address]? = some callee ∧ callee.MODULE = m ∧ m.TYPES[kind.place.toNat]? = some callee.TYPE ∧ Deftype_ok {} callee.TYPE ∧
    expanddt callee.TYPE = some (.FUNC takes gives) ∧ takes.length = kind.takes.length + 1 ∧ gives.length = kind.gives.size ∧ (∀ type ∈ kind.takes, type ≠ .nothing) ∧ kind.takes.length + 1 < 2 ^ 32 ∧
    match made.kept with
    | none => ∃ signature, signatures.functions key = some signature ∧ signature.takes = kind.takes ∧ signature.gives = kind.gives ∧ callee.CODE = .wasm ⟨place, [], passed 1 kind.takes.length ++ [.CALL signature.place]⟩
    | some inner => ∃ x' address' callee' body place' takes' gives' places declared code,
      callee.CODE = .wasm ⟨place, [], .LOCAL_GET 0 :: .REF_CAST ⟨.REF (some .NULL) (.typeuse (._IDX inner)), rfl⟩ :: (passed 1 kind.takes.length ++ [.CALL x'])⟩ ∧
      m.FUNCS[x'.toNat]? = some address' ∧ functions[address']? = some callee' ∧ callee'.MODULE = m ∧ expanddt callee'.TYPE = some (.FUNC takes' gives') ∧ takes'.length = kind.takes.length + 1 ∧ gives'.length = kind.gives.size ∧
      callee'.CODE = .wasm ⟨place', declared, retrieved inner 0 places ++ code⟩ ∧ program.function key = some body ∧ body.parameters.length = kind.takes.length ∧
      places.length = made.captured.length ∧ places.length < 2 ^ 32 ∧ places.Nodup ∧ (∀ place ∈ places, kind.takes.length < place.toNat ∧ place.toNat < takes'.length + declared.length) ∧
      ∃ type after, kind.gives.or_never type ∧
        Compiled signatures (takes'.length + declared.length) kind.gives true [] (kept_slots made.captured places ++ entered 1 body.parameters kind.takes) [body.body] [type] code after
'''),
('''/-- What a finished run with a call in it comes to: the called function's body gives a value that stands in the call's place,
    and the code after goes on; or the body raises or stops, and the run with it; or nothing is said of the body. -/
''','''/-- What a finished run with a call in it comes to, by the called function's body: that gives a value which stands in the call's place,
    and the code after goes on; or the body raises or stops, and the run with it; or nothing is said of the body. -/
def Returned (program : Program) (heap : Heap functions) (gives : Ty) (state : State) (body : Form) (s : Memory) (own : frame) (under rest : List instr) (d : Nat) (final : _root_.Wasm.state) (outcome : Outcome) : Prop :=
  ∃ (state' : State) (s' : Memory) (ending : Language.Forms.Outcome), Language.Forms.Ends program state body state' ending ∧ (Language.Forms.called ending = .stuck Language.Forms.unsaid ∨ heap.Later s s' ∧ Held heap state'.objects s' ∧
    ((∃ value vs', Language.Forms.called ending = .value value ∧ Stands heap s' gives value vs' ∧ Within d (s', own) (under ++ pushed vs') rest final outcome) ∨
      final = ((s' : store), own) ∧ Falls heap s' (Language.Forms.called ending) outcome))
/-- A finished run with a call of a function in it comes to that. -/
'''),
('''    ∃ body, ∃ state' : State, ∃ (s' : Memory) (ending : Language.Forms.Outcome), program.function key = some body ∧ body.parameters.length = values.length ∧
      Language.Forms.Ends program { state with locals := body.parameters.zip values } body.body state' ending ∧ (Language.Forms.called ending = .stuck Language.Forms.unsaid ∨ heap.Later s s' ∧ Held heap state'.objects s' ∧
      ((∃ value vs', Language.Forms.called ending = .value value ∧ Stands heap s' signature.gives value vs' ∧ Within d (s', own) (under ++ pushed vs') rest final outcome) ∨
        final = ((s' : store), own) ∧ Falls heap s' (Language.Forms.called ending) outcome))
''','''    ∃ body, program.function key = some body ∧ body.parameters.length = values.length ∧ Returned program heap signature.gives { state with locals := body.parameters.zip values } body.body s own under rest d final outcome
/-- And so does one with a call of what the table holds for a function's value, which is given what the value keeps before the arguments. -/
def AppliesMeet (program : Program) (heap : Heap functions) (m : moduleinst) (signatures : Module) (d : Nat) : Prop :=
  ∀ {key made kind x address s own under held beside values vs type rest final outcome} {state : State}, signatures.closures.lookup key = some made → signatures.kinds.lookup made.kind = some kind → signatures.table[made.slot]? = some x →
    m.FUNCS[x.toNat]? = some address → heap.ready s → Held heap state.objects s → Keeps heap s made held beside → StandAll heap s kind.takes values vs →
    Within d (s, own) (under ++ pushed (vs ++ [beside]) ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) final outcome →
    ∃ body, program.function key = some body ∧ body.parameters.length = values.length ∧ Returned program heap kind.gives { state with locals := held ++ body.parameters.zip values } body.body s own under rest d final outcome
'''),
('''(calls : ∀ d ≤ top, CallsMeet program heap m signatures d) :
    ∀ {last labels slots forms''','''(calls : ∀ d ≤ top, CallsMeet program heap m signatures d) (applies : ∀ d ≤ top, AppliesMeet program heap m signatures d) :
    ∀ {last labels slots forms'''),
("obtain ⟨body, state2, s2, ending, defined, fits, ends, said |","obtain ⟨body, defined, fits, state2, s2, ending, ends, said |"),
('''/-- Forms that run others first: where''','''/-- Code that aims at no label outside of it leaves alike wherever it stands. -/
theorem Leaves.anywhere {state : State} (leaves : Leaves program heap pins' m signatures size gives last [] forms state s final outcome) : Leaves program heap pins m signatures size gives last labels forms state s final outcome := by
  refine leaves.imp_left fun ⟨state', s', locals', ending, stop, later, at_final, left⟩ => ⟨state', s', locals', ending, stop, later, at_final, ?_⟩
  cases left with
  | given stands held => exact .given stands held
  | falls fell held => exact .falls fell held
  | left no | next no => cases no

/-- Forms that run others first: where'''),
)
s=open(p).read()
i=s.index("/-- By the height of the run: a function's body is lower"); j=s.index("/-- What a call from outside answers for these ways to end")
new=open("calls_meet.txt").read()
s=s[:i]+new+"\n"+s[j:]
s=s.replace("obtain ⟨body, state', s', ending, defined, fits, means, said |","obtain ⟨body, defined, fits, state', s', ending, means, said |")
s=s.replace(":= calls_meet carries _ (by omega) (under",":= (calls_meet carries _ (by omega)).1 (under")
a="  | same _ known ih =>\n"
assert s.count(a)==1
s=s.replace(a,open("cases_new.txt").read()+a)
open(p,"w").write(s)
