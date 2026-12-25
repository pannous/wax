/- Every finished run of code that stands for forms does what the forms mean, or stops for want of room. -/
import compiled
import WasmPi.Execution.Modules
namespace Language.Wasm
open _root_.Wasm Language.Words
open Language.Forms (Form Value State Program Give)

variable {functions : Array funcinst}

/-- A function's parameters in its first locals. -/
def entered (from_place : Nat) : List String → List Ty → Slots
  | name :: names, type :: types => (name, UInt32.ofNat from_place, type) :: entered (from_place + 1) names types
  | _, _ => []

/-- A program's functions as a module has them: each at its place, its code standing for its body; and the slow words. -/
structure Carries (program : Program) (functions : Array funcinst) (m : moduleinst) (heap : Heap functions) (signatures : Module) : Prop where
  slow : ∀ row, heap.Slow m row (signatures.slow row)
  operator : ∀ key operation, signatures.operator key = some operation → ∃ name a b, a ≠ b ∧ program.function key = some ⟨name, [a, b], .prim operation [.name a, .name b]⟩
  function : ∀ key signature, signatures.functions key = some signature → ∃ address callee body place declared code takes,
    m.FUNCS[signature.place.toNat]? = some address ∧ functions[address]? = some callee ∧ callee.CODE = .wasm ⟨place, declared, code⟩ ∧ callee.MODULE = m ∧
    expanddt callee.TYPE = some (.FUNC takes signature.gives.wasm.toList) ∧ takes.length = signature.takes.length ∧ (∀ type ∈ signature.takes, type ≠ .nothing) ∧
    program.function key = some body ∧ body.parameters.length = signature.takes.length ∧ signature.takes.length < 2 ^ 32 ∧
    Tail signatures (takes.length + declared.length) (entered 0 body.parameters signature.takes) body.body signature.gives code

variable {program : Program} {m : moduleinst} {heap : Heap functions} {signatures : Module}

theorem StandAll.length (h : StandAll heap s types values vs) (known : ∀ type ∈ types, type ≠ .nothing) : vs.length = types.length ∧ values.length = types.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons one _ ih =>
    obtain ⟨v, rfl⟩ := one.single (known _ (by simp))
    have := ih fun type member => known type (by simp [member])
    simp [this.1, this.2]

/-- The arguments of a call are what its parameters hold. -/
theorem entered_holds (h : StandAll heap s types values vs) (known : ∀ type ∈ types, type ≠ .nothing) : ∀ {names : List String} {from_place} {locals : Locals}, names.length = types.length →
    from_place + types.length < 2 ^ 32 → (∀ i v, vs.reverse[i]? = some v → locals[from_place + i]? = some (some v)) →
    ∀ key place type, (entered from_place names types).lookup key = some (place, type) → ∃ value v, (names.zip values).lookup key = some value ∧ At locals place v ∧ Stands heap s type value [v] := by
  induction h with
  | nil => intro names _ _ size; cases names <;> simp [entered] at size ⊢
  | cons one more ih =>
    intro names from_place locals size few there key place type found
    cases names with
    | nil => simp at size
    | cons name names =>
      obtain ⟨v, rfl⟩ := one.single (known _ (by simp))
      simp only [List.length_cons] at few size
      rw [entered, List.lookup_cons] at found
      rw [List.zip_cons_cons, List.lookup_cons]
      split at found
      · next is =>
        cases found
        refine ⟨_, v, rfl, ?_, one⟩
        have := there 0 v (by simp)
        rw [At, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact this
      · next is =>
        exact ih (fun type member => known type (by simp [member])) (by omega) (by omega)
          (fun i v h => by have := there (i + 1) v (by simpa using h); rw [← this]; congr 1; omega) key place type found

theorem ends_pushed (h : Within d z (pushed stack) (pushed vs ++ rest) after outcome) : Within d z (pushed (vs ++ stack)) rest after outcome := by
  rw [pushed_append]; exact values_within pushed_values h

/-- What a run of code for these forms comes to: a stop, or the forms' values on the stack, and the code after goes on. -/
def Meets (program : Program) (heap : Heap functions) (m : moduleinst) (size d : Nat) (forms : List Form) (types : List Ty) (after : Slots)
    (state : State) (s : store) (stack : List val) (rest : List instr) (final : _root_.Wasm.state) (outcome : Outcome) : Prop :=
  outcome = .trap ∨ ∃ state' s' locals' values vs, Give program state forms state' values ∧ StandAll heap s' types values vs ∧ heap.Later s s' ∧
    Good heap size after state' s' locals' ∧ Within d (s', ⟨locals', m⟩) (pushed (vs ++ stack)) rest final outcome

theorem Heap.Later.same {heap : Heap functions} (ready : heap.ready s) : heap.Later s s := ⟨ready, fun _ _ h => h⟩

/-- A row's value is what the operation gives. -/
theorem row_means (known : rowOf operation = some row) (right : row.right heap a b s value) :
    ∃ gives, Language.Forms.operation operation [.int a, .int b] = .value gives ∧ Stands heap s row.ty gives [value] := by
  have named : row.name = operation := by simpa using List.find?_some known
  subst named
  cases row
  case sum | difference | product => obtain ⟨word, rfl, holds⟩ := right; exact ⟨_, rfl, .int holds⟩
  all_goals exact ⟨_, rfl, by rw [show value = _ from right]; exact .truth⟩

/-- What a finished run with a call in it comes to: a stop, or the called function's body gives a value that stands in the
    call's place, and the code after goes on. -/
def CallsMeet (program : Program) (heap : Heap functions) (m : moduleinst) (signatures : Module) (d : Nat) : Prop :=
  ∀ {key signature address s own under values vs type rest final outcome} {state : State}, signatures.functions key = some signature →
    m.FUNCS[signature.place.toNat]? = some address → heap.ready s → state.globals = [] → StandAll heap s signature.takes values vs →
    Within d (s, own) (under ++ pushed vs ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) final outcome →
    outcome = .trap ∨ ∃ body, ∃ state' : State, ∃ s' value vs', program.function key = some body ∧ body.parameters.length = values.length ∧
      Language.Forms.Ends program { state with locals := body.parameters.zip values } body.body state' (.value value) ∧ Stands heap s' signature.gives value vs' ∧
      heap.Later s s' ∧ state'.globals = [] ∧ Within d (s', own) (under ++ pushed vs') rest final outcome

theorem compiled_meets (carries : Carries program functions m heap signatures) (calls : CallsMeet program heap m signatures d) :
    ∀ {size slots forms types code after}, Compiled signatures size slots forms types code after →
    ∀ {state s locals stack rest final outcome}, heap.ready s → Good heap size slots state s locals →
      Within d (s, ⟨locals, m⟩) (pushed stack) (code ++ rest) final outcome → Meets program heap m size d forms types after state s stack rest final outcome := by
  intro size slots forms types code after compiled
  induction compiled with
  | nil => intro state s locals stack rest final outcome ready good h; exact .inr ⟨state, s, locals, [], [], .nil, .nil, .same ready, good, h⟩
  | cons _ _ one two =>
    intro state s locals stack rest final outcome ready good h
    rw [List.append_assoc] at h
    rcases one ready good h with same | ⟨state1, s1, locals1, values1, vs1, give1, stand1, later1, good1, h⟩
    · exact .inl same
    rcases two later1.1 good1 h with same | ⟨state2, s2, locals2, values2, vs2, give2, stand2, later2, good2, h⟩
    · exact .inl same
    cases stand1 with | cons first none =>
    cases none
    refine .inr ⟨state2, s2, locals2, _, _, .cons (one_gives give1) give2, .cons (first.later later2) stand2, later1.trans later2, good2, ?_⟩
    simpa using h
  | number is small =>
    intro state s locals stack rest final outcome ready good h
    have h := straight_ends (stack := stack) (locals := locals) (code := [.CONST (.I64 _)]) rfl h
    exact .inr ⟨state, s, locals, _, [_], .cons .number .nil, .cons (.int ((heap.small ready (is ▸ small)).mpr is)) .nil, .same ready, good, h⟩
  | truth =>
    intro state s locals stack rest final outcome ready good h
    have h := straight_ends (stack := stack) (locals := locals) (code := [.CONST (.I32 _)]) rfl h
    exact .inr ⟨state, s, locals, _, [_], .cons .truth .nil, .cons .truth .nil, .same ready, good, h⟩
  | nothing =>
    intro state s locals stack rest final outcome ready good h
    exact .inr ⟨state, s, locals, _, [], .cons .nothing .nil, .cons .nothing .nil, .same ready, good, h⟩
  | name known =>
    intro state s locals stack rest final outcome ready good h
    obtain ⟨value, v, read, there, stands⟩ := good.holds _ _ _ known
    have h := straight_ends (stack := stack) (locals := locals) (code := [.LOCAL_GET _]) (by rw [straight_get there]; rfl) h
    exact .inr ⟨state, s, locals, _, [v], .cons (.name (by simp [State.read, read])) .nil, stands.all, .same ready, good, h⟩
  | @set _ _ _ _ _ place _ _ some_value free inside _ ih =>
    intro state s locals stack rest final outcome ready good h
    rw [List.append_assoc] at h
    rcases ih ready good h with same | ⟨state1, s1, locals1, values1, vs1, give1, stand1, later1, good1, h⟩
    · exact .inl same
    cases stand1 with | cons first none =>
    cases none
    obtain ⟨v, rfl⟩ := first.single some_value
    have h := straight_ends (code := [.LOCAL_TEE place]) (locals' := locals1.set! place.toNat (some v)) (stack' := v :: stack) (by simp [straight, good1.size_is, inside]) h
    exact .inr ⟨_, s1, _, _, [v], .cons (.set (one_gives give1)) .nil, first.all, later1, good1.write free inside first, h⟩
  | last _ ih =>
    intro state s locals stack rest final outcome ready good h
    rcases ih ready good h with same | ⟨state1, s1, locals1, values1, vs1, give1, stand1, later1, good1, h⟩
    · exact .inl same
    refine .inr ⟨state1, s1, locals1, values1, vs1, ?_, stand1, later1, good1, h⟩
    cases stand1 with | cons first none =>
    cases none
    exact .cons (.block give1) .nil
  | block _ _ one two =>
    intro state s locals stack rest final outcome ready good h
    rw [List.append_assoc, List.append_assoc] at h
    rcases one ready good h with same | ⟨state1, s1, locals1, values1, vs1, give1, stand1, later1, good1, h⟩
    · exact .inl same
    cases stand1 with | cons first none =>
    cases none
    replace h := drops first h
    rcases two later1.1 good1 h with same | ⟨state2, s2, locals2, values2, vs2, give2, stand2, later2, good2, h⟩
    · exact .inl same
    refine .inr ⟨state2, s2, locals2, values2, vs2, ?_, stand2, later1.trans later2, good2, h⟩
    cases stand2 with | cons first none =>
    cases none
    exact give_block give1 give2
  | @choose _ condition _ known yes_form type _ _ no_form _ _ _ yes_code no_code asked yes_ih no_ih =>
    intro state s locals stack rest final outcome ready good h
    rw [List.append_assoc] at h
    rcases asked ready good h with same | ⟨state1, s1, locals1, values1, vs1, give1, stand1, later1, good1, h⟩
    · exact .inl same
    cases stand1 with | cons first none =>
    cases none
    cases first with | @truth yes =>
    obtain ⟨between, inside, given, arm, leaves, h⟩ := choice_ends h
    have finish : ∀ {names code}, Compiled signatures size known [if yes then yes_form else no_form] [type] code names →
        Meets program heap m size d [if yes then yes_form else no_form] [type] names state1 s1 [] [] between inside →
        Meets program heap m size d [.choose condition yes_form no_form] [type] known state s stack rest final outcome := by
      intro names code compiled meets
      rcases meets with rfl | ⟨state2, s2, locals2, values2, vs2, give2, stand2, later2, good2, arm⟩
      · cases leaves; exact .inl (trap_only h.ends).2
      · obtain ⟨rfl, rfl⟩ := ends_done arm
        cases leaves
        cases stand2 with | cons value none =>
        cases none
        rw [List.append_nil] at h
        exact .inr ⟨state2, s2, locals2, _, _, .cons (.choose (one_gives give1) (one_gives give2)) .nil, value.all, later1.trans later2, good2.fewer compiled.grows, ends_pushed h⟩
    cases yes with
    | true => exact finish yes_code (yes_ih (stack := []) (rest := []) later1.1 good1 (by simpa [boolToU32] using arm))
    | false => exact finish no_code (no_ih (stack := []) (rest := []) later1.1 good1 (by simpa [boolToU32] using arm))
  | row _ known l_unused r_unused o_unused sizes apart ih =>
    intro state s locals stack rest final outcome ready good h
    rw [List.append_assoc] at h
    rcases ih ready good h with same | ⟨state1, s1, locals1, values1, vs1, give1, stand1, later1, good1, h⟩
    · exact .inl same
    cases stand1 with | cons one more =>
    cases more with | cons two none =>
    cases none
    cases one with | int one =>
    cases two with | int two =>
    rcases row_runs _ (carries.slow _) later1.1 one two (by rw [good1.size_is]; exact sizes) apart h with same | ⟨s2, value, fast, later2, right, h⟩
    · exact .inl same
    obtain ⟨gives, means, stands⟩ := row_means known right
    exact .inr ⟨state1, s2, _, _, [value], .cons (.prim give1 means (by simp)) .nil, stands.all, later1.trans later2,
      (good1.scratches l_unused r_unused o_unused).later later2, h⟩
  | equal _ ih =>
    intro state s locals stack rest final outcome ready good h
    rw [List.append_assoc] at h
    rcases ih ready good h with same | ⟨state1, s1, locals1, values1, vs1, give1, stand1, later1, good1, h⟩
    · exact .inl same
    cases stand1 with | cons one more =>
    cases more with | cons two none =>
    cases none
    cases one with | @int u a one =>
    cases two with | @int v b two =>
    have h := straight_ends (stack' := number (.I32 (boolToU32 (u == v))) :: stack) (locals' := locals1) (code := [.RELOP (.inn .I64) (.int .EQ)]) rfl h
    have same : (u == v) = decide (a = b) := by rw [Bool.eq_iff_iff]; simpa using heap.one_word later1.1 one two
    rw [same] at h
    exact .inr ⟨state1, s1, locals1, _, [_], .cons (.prim give1 rfl (by simp)) .nil, .cons .truth .nil, later1, good1, h⟩
  | word known _ ih =>
    intro state s locals stack rest final outcome ready good h
    rcases ih ready good h with same | ⟨state1, s1, locals1, values1, vs1, give1, stand1, later1, good1, h⟩
    · exact .inl same
    obtain ⟨name, a, b, apart, known⟩ := carries.operator _ _ known
    refine .inr ⟨state1, s1, locals1, values1, vs1, ?_, stand1, later1, good1, h⟩
    cases stand1 with | cons value none =>
    cases none
    exact word_gives known apart give1
  | @call _ _ _ _ _ signature _ known ih =>
    intro state s locals stack rest final outcome ready good h
    rw [List.append_assoc] at h
    rcases ih ready good h with same | ⟨state1, s1, locals1, values1, vs1, give1, stand1, later1, good1, h⟩
    · exact .inl same
    obtain ⟨address, _, _, _, _, _, _, at_address, _⟩ := carries.function _ _ known
    rw [pushed_append] at h
    obtain ⟨_, h⟩ := call_reference at_address h
    rcases calls known at_address later1.1 good1.own stand1 h with same | ⟨body, state2, s2, value, vs2, defined, fits, ends, stands, later2, own, h⟩
    · exact .inl same
    rw [← pushed_append] at h
    exact .inr ⟨_, s2, locals1, _, vs2, .cons (.call give1 defined fits ends (by simp [Language.Forms.called])) .nil, stands.all, later1.trans later2,
      ⟨own, good1.size_is, (good1.later later2).holds⟩, h⟩

/-- What a function's body comes to: a stop, a value, or a call in its place whose value is the body's. -/
def TailMeets (program : Program) (heap : Heap functions) (m : moduleinst) (signatures : Module) (form : Form) (type : Ty) (state : State) (s : store)
    (final : _root_.Wasm.state) (outcome : Outcome) : Prop :=
  outcome = .trap ∨
  (∃ state' : State, ∃ value vs, Language.Forms.Ends program state form state' (.value value) ∧ Stands heap final.1 type value vs ∧ heap.Later s final.1 ∧
    state'.globals = [] ∧ outcome = .values (pushed vs)) ∨
  ∃ state' : State, ∃ key signature address values vs kind below, signatures.functions key = some signature ∧ signature.gives = type ∧ m.FUNCS[signature.place.toNat]? = some address ∧
    StandAll heap final.1 signature.takes values vs ∧ heap.Later s final.1 ∧ state'.globals = [] ∧ outcome = .tail kind (below ++ pushed vs ++ [.REF_FUNC_ADDR address]) ∧
    ∀ body last value, program.function key = some body → body.parameters.length = values.length →
      Language.Forms.Ends program { state' with locals := body.parameters.zip values } body.body last (.value value) →
      ∃ last', last'.globals = last.globals ∧ Language.Forms.Ends program state form last' (.value value)

/-- Where a form's value is another's, and the run up to the other ends so, the other's end is the form's. -/
theorem TailMeets.from {state between : State} (meets : TailMeets program heap m signatures inner type between s1 final outcome) (later : heap.Later s s1)
    (is : ∀ last value, Language.Forms.Ends program between inner last (.value value) → Language.Forms.Ends program state form last (.value value)) :
    TailMeets program heap m signatures form type state s final outcome := by
  rcases meets with same | ⟨state', value, vs, ends, stands, later', own, same⟩ | ⟨state', key, signature, address, values, vs, kind, below, known, gives, at_address, stand, later', own, same, go⟩
  · exact .inl same
  · exact .inr (.inl ⟨state', value, vs, is _ _ ends, stands, later.trans later', own, same⟩)
  · refine .inr (.inr ⟨state', key, signature, address, values, vs, kind, below, known, gives, at_address, stand, later.trans later', own, same, fun body last value defined fits ends => ?_⟩)
    obtain ⟨last', own', ends⟩ := go body last value defined fits ends
    exact ⟨last', own', is _ _ ends⟩

theorem tail_meets (carries : Carries program functions m heap signatures) (calls : CallsMeet program heap m signatures d) :
    ∀ {size slots form type code}, Tail signatures size slots form type code → ∀ {state s locals final outcome}, heap.ready s → Good heap size slots state s locals →
      Within d (s, ⟨locals, m⟩) [] code final outcome → TailMeets program heap m signatures form type state s final outcome := by
  intro size slots form type code tail
  induction tail with
  | value compiled =>
    intro state s locals final outcome ready good h
    rcases compiled_meets carries calls compiled (stack := []) (rest := []) ready good (by simpa using h) with same | ⟨state1, s1, locals1, values1, vs1, give1, stand1, later1, good1, h⟩
    · exact .inl same
    obtain ⟨rfl, rfl⟩ := ends_done h
    cases stand1 with | cons value none =>
    cases none
    exact .inr (.inl ⟨state1, _, _, one_gives give1, value, later1, good1.own, by simp⟩)
  | call compiled known =>
    intro state s locals final outcome ready good h
    rcases compiled_meets carries calls compiled (stack := []) ready good h with same | ⟨state1, s1, locals1, values1, vs1, give1, stand1, later1, good1, h⟩
    · exact .inl same
    obtain ⟨address, _, _, _, _, _, _, at_address, _⟩ := carries.function _ _ known
    obtain ⟨rfl, kind, same⟩ := return_call_ends at_address h
    exact .inr (.inr ⟨state1, _, _, address, values1, vs1, kind, [], known, rfl, at_address, stand1, later1, good1.own, by simpa using same,
      fun body last value defined fits ends => ⟨_, by rfl, .call give1 defined fits ends (by simp [Language.Forms.called])⟩⟩)
  | last _ ih =>
    intro state s locals final outcome ready good h
    exact (ih ready good h).from (.same ready) fun _ _ ends => .block (.cons ends .nil)
  | block first _ ih =>
    intro state s locals final outcome ready good h
    rcases compiled_meets carries calls first (stack := []) ready good h with same | ⟨state1, s1, locals1, values1, vs1, give1, stand1, later1, good1, h⟩
    · exact .inl same
    cases stand1 with | cons value none =>
    cases none
    exact (ih later1.1 good1 (drops (stack := []) value h)).from later1 fun _ _ ends => one_gives (give_block give1 (.cons ends .nil))
  | @choose _ condition _ known yes_form type _ no_form _ asked _ _ yes_ih no_ih =>
    intro state s locals final outcome ready good h
    rcases compiled_meets carries calls asked (stack := []) ready good h with same | ⟨state1, s1, locals1, values1, vs1, give1, stand1, later1, good1, h⟩
    · exact .inl same
    cases stand1 with | cons first none =>
    cases none
    cases first with | @truth yes =>
    obtain ⟨between, inside, given, arm, leaves, h⟩ := choice_ends h
    have finish (meets : TailMeets program heap m signatures (if yes then yes_form else no_form) type state1 s1 between inside) :
        TailMeets program heap m signatures (.choose condition yes_form no_form) type state s final outcome := by
      have meets := meets.from later1 (form := .choose condition yes_form no_form) fun _ _ ends => .choose (one_gives give1) ends
      rcases meets with rfl | ⟨state', value, vs, ends, stands, later', own, rfl⟩ | ⟨state', key, signature, address, values, vs, kind, below, functions_known, gives, at_address, stand, later', own, rfl, go⟩
      · cases leaves; exact .inl (ends_trap h).2
      · cases leaves
        obtain ⟨rfl, rfl⟩ := ends_done (values_within pushed_values h)
        exact .inr (.inl ⟨state', value, vs, ends, stands, later', own, rfl⟩)
      · have held := ends_values_known arm
        cases leaves
        rw [List.append_assoc] at h
        obtain ⟨rfl, rfl⟩ := ends_tail (values_within held h)
        exact .inr (.inr ⟨state', key, signature, address, values, vs, kind, below, functions_known, gives, at_address, stand, later', own, rfl, go⟩)
    cases yes with
    | true => exact finish (yes_ih later1.1 good1 (by simpa [boolToU32] using arm))
    | false => exact finish (no_ih later1.1 good1 (by simpa [boolToU32] using arm))

/-- By the height of the run: a function's body is lower than its call, and so is a call its body ends in. -/
theorem calls_meet (carries : Carries program functions m heap signatures) : ∀ d, CallsMeet program heap m signatures d := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d lower =>
  intro key signature address s own under values vs type rest final outcome state known at_address ready own_none stand h
  obtain ⟨address', callee, body, place, declared, code, takes, at_address', found, code_known, home, type_known, count, some_values, defined, parameters, few, tail⟩ := carries.function _ _ known
  cases at_address.symm.trans at_address'
  obtain ⟨vs_size, values_size⟩ := stand.length some_values
  have callee_known : s.FUNCS[address]? = some callee := by rw [heap.functions_kept ready]; exact found
  obtain ⟨height, between, inside, less, ends, trapped, valued, called⟩ := reference_ends (arguments := vs.reverse) callee_known type_known code_known (by simp [vs_size, count]) h
  rw [home] at ends
  have start : Good heap (takes.length + declared.length) (entered 0 body.parameters signature.takes) { state with locals := body.parameters.zip values } s
      ((vs.reverse.map some ++ declared.map fun l => default_val l.t).toArray) := by
    refine ⟨own_none, by simp [vs_size, count], entered_holds stand some_values parameters (by omega) fun i v h => ?_⟩
    have inside := (List.getElem?_eq_some_iff.mp h).1
    simp only [Nat.zero_add, List.getElem?_toArray]
    rw [List.getElem?_append_left (by simpa using inside), List.getElem?_map, h]; rfl
  rcases tail_meets carries (lower height less) tail ready start ends with same | ⟨state', value, vs', ends, stands, later, own', same⟩ |
    ⟨state', key', signature', address', values', vs', kind, below, known', gives, at_address', stand', later, own', same, go⟩
  · exact .inl (trapped same)
  · exact .inr ⟨body, state', between.1, value, vs', defined, by omega, ends, stands, later, own', (valued _ same).higher (by omega)⟩
  · obtain ⟨address'', callee', _, _, _, _, takes', at_address'', found', _, _, type', count', some_values', _⟩ := carries.function _ _ known'
    cases at_address'.symm.trans at_address''
    have next := called _ _ _ _ _ _ _ same (by rw [heap.functions_kept later.1]; exact found') type' (by rw [(stand'.length some_values').1, count'])
    rcases lower height less known' at_address' later.1 own' stand' next with same | ⟨body', state2, s2, value, vs2, defined', fits, ends, stands, later2, own2, h⟩
    · exact .inl same
    · obtain ⟨last, own3, ends⟩ := go _ _ _ defined' fits ends
      exact .inr ⟨body, last, s2, value, vs2, defined, by omega, ends, gives ▸ stands, later.trans later2, own3.trans own2, h.higher (by omega)⟩

/-- A call of a function from outside, by the specification's `invoke`, on words that stand for these values: whatever order
    its steps come in, a run that finishes stops for want of room, or the forms give the call a value and the results stand
    for it. -/
theorem compiled_right {result : result} (carries : Carries program functions m heap signatures) (known : signatures.functions key = some signature)
    (at_address : m.FUNCS[signature.place.toNat]? = some address) (ready : heap.ready s) (arguments : StandAll heap s signature.takes values vs)
    (invoked : Invoke_ s address vs.reverse start) (run : Steps start stop) (final : stop.2 = result_to_instrs result) :
    result = .TRAP ∨ ∃ value answer, Language.Forms.Runs program key values (.value value) ∧ result = .VALS answer ∧ Stands heap stop.1.1 signature.gives value answer := by
  obtain ⟨d, ends⟩ := (ends_of_steps run final).within
  obtain ⟨_, _, _, _⟩ := invoked
  rcases calls_meet carries d (under := []) (rest := []) (state := {}) known at_address ready rfl arguments
    (values_within (given := [.REF_FUNC_ADDR address]) (rest := [.CALL_REF _]) (values_cons (by simp [instr_is_val]) values_nil) (values_within (stack := []) pushed_values ends))
    with same | ⟨body, state', s', value, vs', defined, fits, means, stands, later, own, h⟩
  · cases result <;> simp_all [Language.Wasm.finished]
  · obtain ⟨there, same⟩ := ends_done h
    cases result with
    | VALS answer =>
      refine .inr ⟨_, answer, Language.Forms.runs_of_ends defined fits means (by simp [Language.Forms.called]), rfl, ?_⟩
      have same : vals_to_instrs answer.reverse = pushed vs' := Outcome.values.inj same
      rw [there, List.reverse_inj.mp ((List.map_inj_right fun _ _ => one_value).mp same)]
      exact stands
    | _ => simp [Language.Wasm.finished] at same

rests_on compiled_right
end Language.Wasm
