/- Every finished run of code that stands for forms does what the forms mean. The specification knows no run that stops for
   want of room: that a machine may do so is said where wasmtime is said to keep to the specification. -/
import compiled
import records
import WasmPi.Execution.Modules
namespace Language.Wasm
open _root_.Wasm Language.Words
open Language.Forms (limitOf Form Value State Pattern Program Give Stops)

variable {functions : Array funcinst}

/-- A function's parameters in its first locals. -/
def entered (from_place : Nat) : List String → List Ty → Slots
  | name :: names, type :: types => (name, UInt32.ofNat from_place, type) :: entered (from_place + 1) names types
  | _, _ => []

/-- A program's functions as a module has them: each at its place, its code standing for its body; and what they share. -/
structure Carries (program : Program) (functions : Array funcinst) (m : moduleinst) (heap : Heap functions) (signatures : Module) : Prop where
  serves : heap.Serves m signatures.toPlaces
  tagged : heap.Tagged
  named : heap.Named
  operator : ∀ key operation, signatures.operator key = some operation → ∃ name parameters, parameters.Nodup ∧ parameters.length = operation.2 ∧
    program.function key = some ⟨name, parameters, .prim operation.1 (parameters.map .name)⟩
  constant : ∀ key form, signatures.constant key = some form → (∃ value, ∀ state, Language.Forms.Ends program state form state (.value value)) ∧ ∃ name, program.function key = some ⟨name, [], form⟩
  function : ∀ key signature, signatures.functions key = some signature → ∃ address callee body place declared code takes gives,
    m.FUNCS[signature.place.toNat]? = some address ∧ functions[address]? = some callee ∧ callee.CODE = .wasm ⟨place, declared, code⟩ ∧ callee.MODULE = m ∧
    expanddt callee.TYPE = some (.FUNC takes gives) ∧ gives.length = signature.gives.size ∧ takes.length = signature.takes.length ∧ (∀ type ∈ signature.takes, type ≠ .nothing) ∧
    program.function key = some body ∧ body.parameters.length = signature.takes.length ∧ signature.takes.length < 2 ^ 32 ∧
    ∃ type after, signature.gives.or_never type ∧
      Compiled signatures (takes.length + declared.length) signature.gives true [] (entered 0 body.parameters signature.takes) [body.body] [type] code after

variable {program : Program} {m : moduleinst} {heap : Heap functions} {signatures : Module}

theorem StandAll.length (h : StandAll heap s types values vs) (known : ∀ type ∈ types, type ≠ .nothing) : vs.length = types.length ∧ values.length = types.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons one _ ih =>
    obtain ⟨v, rfl⟩ := one.single (known _ (by simp))
    have := ih fun type member => known type (by simp [member])
    simp [this.1, this.2]

/-- A part of several values. -/
theorem StandAll.part (h : StandAll heap s types values vs) (known : ∀ type ∈ types, type ≠ .nothing) :
    ∀ (i : Nat) type part v, types[i]? = some type → values[i]? = some part → vs.reverse[i]? = some v → Stands heap s type part [v] := by
  induction h with
  | nil => intro i _ _ _ none; simp at none
  | cons one _ ih =>
    intro i type part v is_type is_part is_v
    obtain ⟨w, rfl⟩ := one.single (known _ (by simp))
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at is_v
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at is_type is_part is_v; subst is_type is_part is_v; exact one
    | succ i => exact ih (fun type member => known type (by simp [member])) i _ _ _ (by simpa using is_type) (by simpa using is_part) (by simpa using is_v)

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

/-- A row's value is what the operation gives. -/
theorem row_means (known : rowOf operation = some row) (asked : row.asked a b) (right : row.right heap a b s value) :
    ∃ gives, (∀ state : State, state.operate operation [.int a, .int b] = (state, .value gives)) ∧ Stands heap s row.ty gives [value] := by
  have named : row.name = operation := by simpa using List.find?_some known
  subst named
  cases row
  case sum | difference | product => obtain ⟨word, rfl, holds⟩ := right; exact ⟨_, fun _ => rfl, .int holds⟩
  case quotient | remainder =>
    obtain ⟨word, rfl, holds⟩ := right
    exact ⟨_, fun _ => by simp [Row.name, State.operate, Language.Forms.operation, asked rfl], .int holds⟩
  all_goals exact ⟨_, fun _ => rfl, by rw [show value = _ from right]; exact .truth⟩

/-- A row that divides by 0 stops. -/
theorem row_stops {a : Int} (known : rowOf operation = some row) (divides : row.divides = true) : ∃ why, ∀ state : State, state.operate operation [.int a, .int 0] = (state, .stopped why) := by
  have named : row.name = operation := by simpa using List.find?_some known
  subst named
  cases row <;> first | cases divides; done | exact ⟨_, fun _ => rfl⟩

/-! ### What a run of code comes to -/

/-- The run leaves the code as the forms do: it returns a value of the function's type, or jumps to a loop's exit or its next
    round with the loop's names in their places. -/
inductive Left (heap : Heap functions) (size : Nat) (gives : Ty) (labels : List Label) (state : State) (s : store) (locals : Locals) : Language.Forms.Outcome → Outcome → Prop where
  | given : Stands heap s gives value vs → Held heap state.objects s → Left heap size gives labels state s locals (.given value) (.returned (below ++ pushed vs))
  | left : first Label.exits labels = some (place, known, true) → label.toNat = place → Good heap size known state s locals → Left heap size gives labels state s locals .left (.branch label below)
  | falls : Falls heap s ending outcome → Held heap state.objects s → Left heap size gives labels state s locals ending outcome
  | next : first Label.rounds labels = some (place, known) → label.toNat = place → Good heap size known state s locals → Left heap size gives labels state s locals .next (.branch label below)

/-- The run ends in a call that takes the function's place: the called function stands there with its arguments, and what it
    gives is the answer. Or nothing is said of the forms, so nothing of the run. -/
def Hands (program : Program) (heap : Heap functions) (m : moduleinst) (signatures : Module) (gives : Ty) (answers : State → Language.Forms.Outcome → Prop) (s : store)
    (final : _root_.Wasm.state) (outcome : Outcome) : Prop :=
  (∃ state' : State, ∃ key signature address values vs kind below, signatures.functions key = some signature ∧ signature.gives = gives ∧ m.FUNCS[signature.place.toNat]? = some address ∧
    StandAll heap final.1 signature.takes values vs ∧ Held heap state'.objects final.1 ∧ heap.Later s final.1 ∧ outcome = .tail kind (below ++ pushed vs ++ [.REF_FUNC_ADDR address]) ∧
    ∀ body done ending out, program.function key = some body → body.parameters.length = values.length →
      Language.Forms.Ends program { state' with locals := body.parameters.zip values } body.body done ending → Language.Forms.called ending = out → Language.Forms.Comes out →
      ∃ done', done'.objects = done.objects ∧ answers done' out) ∨ ∃ done, answers done (.stuck Language.Forms.unsaid)

theorem Hands.from {answers answers' : State → Language.Forms.Outcome → Prop} (hands : Hands program heap m signatures gives answers s1 final outcome) (later : heap.Later s s1)
    (is : ∀ {done out}, answers done out → answers' done out) : Hands program heap m signatures gives answers' s final outcome := by
  rcases hands with ⟨state', key, signature, address, values, vs, kind, below, known, is_type, at_address, stand, held, later', same, go⟩ | ⟨done, h⟩
  · refine .inl ⟨state', key, signature, address, values, vs, kind, below, known, is_type, at_address, stand, held, later.trans later', same, fun body done ending out defined fits ends gives comes => ?_⟩
    obtain ⟨done', objects, h⟩ := go body done ending out defined fits ends gives comes
    exact ⟨done', objects, is h⟩
  · exact .inr ⟨done, is h⟩

theorem Hands.same {answers answers' : State → Language.Forms.Outcome → Prop} (hands : Hands program heap m signatures gives answers s final outcome)
    (is : ∀ {done out}, answers done out → answers' done out) : Hands program heap m signatures gives answers' s final outcome := by
  rcases hands with ⟨state', key, signature, address, values, vs, kind, below, known, is_type, at_address, stand, held, later, same, go⟩ | ⟨done, h⟩
  · refine .inl ⟨state', key, signature, address, values, vs, kind, below, known, is_type, at_address, stand, held, later, same, fun body done ending out defined fits ends gives comes => ?_⟩
    obtain ⟨done', objects, h⟩ := go body done ending out defined fits ends gives comes
    exact ⟨done', objects, is h⟩
  · exact .inr ⟨done, is h⟩

/-- The forms answer for their function: by a return, a raise or a stop, or in its last place by their own value. -/
def Answers (program : Program) (last : Bool) (state : State) (forms : List Form) (done : State) (out : Language.Forms.Outcome) : Prop :=
  (∃ ending, Stops program state forms done ending ∧ Language.Forms.called ending = out ∧ Language.Forms.Comes out) ∨
    last = true ∧ ∃ value, out = .value value ∧ Give program state forms done [value]
/-- Where some forms' answers are others'. -/
theorem Answers.of {inner outer : List Form} {state mid : State} (answer : Answers program last mid inner done out)
    (stops : ∀ {ending}, Stops program mid inner done ending → Stops program state outer done ending)
    (gives : ∀ {value}, last = true → Give program mid inner done [value] → Answers program last' state outer done (.value value)) : Answers program last' state outer done out := by
  rcases answer with ⟨ending, stop, is⟩ | ⟨yes, value, rfl, give⟩
  · exact .inl ⟨ending, stops stop, is⟩
  · exact gives yes give

/-- The run does not go on after the code: it leaves as the forms do, or hands over to another function. -/
def Leaves (program : Program) (heap : Heap functions) (m : moduleinst) (signatures : Module) (size : Nat) (gives : Ty) (last : Bool) (labels : List Label)
    (forms : List Form) (state : State) (s : store) (final : _root_.Wasm.state) (outcome : Outcome) : Prop :=
  (∃ state' s' locals' ending, Stops program state forms state' ending ∧ heap.Later s s' ∧ final = (s', ⟨locals', m⟩) ∧
    Left heap size gives labels state' s' locals' ending outcome) ∨
  Hands program heap m signatures gives (Answers program last state forms) s final outcome
/-- What a run of code for these forms comes to: the forms' values on the stack, and the code after goes on; or it leaves as
    the forms do; or it hands over to another function. -/
def Meets (program : Program) (heap : Heap functions) (m : moduleinst) (signatures : Module) (size : Nat) (gives : Ty) (last : Bool) (labels : List Label)
    (forms : List Form) (types : List Ty) (after : Slots) (state : State) (s : store) (d : Nat) (stack : List val) (rest : List instr) (final : _root_.Wasm.state) (outcome : Outcome) : Prop :=
  (∃ state' s' locals' values vs, Give program state forms state' values ∧ StandAll heap s' types values vs ∧ heap.Later s s' ∧
    Good heap size after state' s' locals' ∧ Within d (s', ⟨locals', m⟩) (pushed (vs ++ stack)) rest final outcome) ∨
  Leaves program heap m signatures size gives last labels forms state s final outcome

/-- Forms that run others first: where those leave, so do they; where those give values, the run is followed on from there. -/
theorem Meets.then {state : State} (meets : Meets program heap m signatures size gives false labels inner types between state s d stack rest final outcome)
    (stops : ∀ {done ending}, Stops program state inner done ending → Stops program state outer done ending)
    (goes : ∀ {state' s' locals' values vs}, Give program state inner state' values → StandAll heap s' types values vs → heap.Later s s' → Good heap size between state' s' locals' →
      Within d (s', ⟨locals', m⟩) (pushed (vs ++ stack)) rest final outcome → Meets program heap m signatures size gives last labels outer types' after state s d' stack' rest' final outcome) :
    Meets program heap m signatures size gives last labels outer types' after state s d' stack' rest' final outcome := by
  rcases meets with ⟨state', s', locals', values, vs, give, stand, later, good, h⟩ | ⟨state', s', locals', ending, stop, more⟩ | hands
  · exact goes give stand later good h
  · exact .inr (.inl ⟨state', s', locals', ending, stops stop, more⟩)
  · exact .inr (.inr (hands.same fun answer => answer.of stops nofun))

/-- A return whose value's code leaves, or hands over to another function, does the same. -/
theorem Meets.returning {state : State} {value : Form} (meets : Meets program heap m signatures size gives true labels [value] types between state s d stack rest final outcome)
    (goes : ∀ {state' s' locals' values vs}, Give program state [value] state' values → StandAll heap s' types values vs → heap.Later s s' → Good heap size between state' s' locals' →
      Within d (s', ⟨locals', m⟩) (pushed (vs ++ stack)) rest final outcome → Meets program heap m signatures size gives last labels [.give value] types' after state s d stack rest' final outcome) :
    Meets program heap m signatures size gives last labels [.give value] types' after state s d stack rest' final outcome := by
  rcases meets with ⟨state', s', locals', values, vs, give, stand, later, good, h⟩ | ⟨state', s', locals', ending, stop, more⟩ | hands
  · exact goes give stand later good h
  · exact .inr (.inl ⟨state', s', locals', ending, .give stop, more⟩)
  · exact .inr (.inr (hands.same fun answer => answer.of .give fun _ give => .inl ⟨_, (Language.Forms.Ends.give give.ends).stops (by simp), rfl, .value⟩))

/-- Forms that end as others do, run from a later state. -/
theorem Meets.from {state mid : State} (meets : Meets program heap m signatures size gives last labels inner types after mid s1 d stack rest final outcome) (later : heap.Later s s1)
    (gives' : ∀ {done value}, Give program mid inner done [value] → Give program state outer done [value])
    (stops : ∀ {done ending}, Stops program mid inner done ending → Stops program state outer done ending) (one : types = [type]) :
    Meets program heap m signatures size gives last labels outer types after state s d stack rest final outcome := by
  subst one
  rcases meets with ⟨state', s', locals', values, vs, give, stand, later', good, h⟩ | ⟨state', s', locals', ending, stop, later', more⟩ | hands
  · cases stand with | cons value none =>
    cases none
    exact .inl ⟨state', s', locals', _, _, gives' give, value.all, later.trans later', good, by simpa using h⟩
  · exact .inr (.inl ⟨state', s', locals', ending, stops stop, later.trans later', more⟩)
  · exact .inr (.inr (hands.from later fun answer => answer.of stops fun yes give => .inr ⟨yes, _, rfl, gives' give⟩))

theorem Meets.higher {state : State} (meets : Meets program heap m signatures size gives last labels forms types after state s d stack rest final outcome) (more : d ≤ e) :
    Meets program heap m signatures size gives last labels forms types after state s e stack rest final outcome :=
  meets.imp_left fun ⟨state', s', locals', values, vs, give, stand, later, good, h⟩ => ⟨state', s', locals', values, vs, give, stand, later, good, h.higher more⟩

/-- Code that never goes on stands for any type and any names. -/
theorem Meets.never {state : State} (meets : Meets program heap m signatures size gives last labels forms [.never] after state s d stack rest final outcome) :
    Meets program heap m signatures size gives last labels forms types after' state s d' stack' rest' final outcome := by
  rcases meets with ⟨_, _, _, _, _, _, stand, _⟩ | more
  · cases stand with | cons value _ => cases value
  · exact .inr more

/-- Out of a block: the jump was to its label, or goes on outward. -/
theorem Left.out {state : State} (left : Left heap size gives (label :: labels) state s locals ending inside) (known : Values inside.stack)
    (leaves : LeavesLabel arity continuation inside code) (h : Within d z stack (code ++ rest) final outcome) :
    (∃ names, (label = .exit names true ∧ ending = .left ∨ label = .round names ∧ ending = .next) ∧ Good heap size names state s locals ∧ ∃ below, inside = .branch 0 below) ∨
      final = z ∧ Left heap size gives labels state s locals ending outcome := by
  have outward {place : labelidx} {n : Nat} (is : place.toNat = n + 1) : place ≠ 0 ∧ (place - 1).toNat = n := by
    have some : 1 ≤ place := by rw [UInt32.le_iff_toNat_le]; simp [is]
    exact ⟨fun no => by simp [no] at is, by rw [UInt32.toNat_sub_of_le _ _ some, is]; rfl⟩
  cases left with
  | given stands held =>
    cases leaves
    rw [List.append_assoc] at h
    obtain ⟨rfl, rfl⟩ := ends_returned (values_within (rest := .RETURN :: rest) known h)
    refine .inr ⟨rfl, ?_⟩
    show Left _ _ _ _ _ _ _ _ (.returned (stack ++ (_ ++ pushed _)))
    rw [← List.append_assoc]; exact .given stands held
  | falls fell held =>
    obtain ⟨rfl, fell⟩ := fell.out leaves h
    exact .inr ⟨rfl, .falls fell held⟩
  | left found is good | next found is good =>
    unfold first at found
    split at found
    · next names kind =>
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      refine .inl ⟨_, ?_, good, _, by rw [show _ = (0 : labelidx) from UInt32.toNat_inj.mp is]⟩
      cases label <;> simp_all [Label.exits, Label.rounds]
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
      obtain ⟨⟨n, names⟩, found, rfl, same⟩ := found
      cases same
      obtain ⟨some, is⟩ := outward is
      cases leaves with
      | here => exact absurd rfl some
      | outer =>
        rw [List.append_assoc] at h
        obtain ⟨rfl, rfl⟩ := ends_branch (values_within known h)
        first | exact .inr ⟨rfl, .left found is good⟩ | exact .inr ⟨rfl, .next found is good⟩

/-- A call in the function's place passes every block. -/
theorem Hands.out {answers : State → Language.Forms.Outcome → Prop} (hands : Hands program heap m signatures gives answers s between inside) (known : Values inside.stack)
    (leaves : LeavesLabel arity continuation inside given) (h : Within d between stack (given ++ rest) final outcome) : Hands program heap m signatures gives answers s final outcome := by
  rcases hands with ⟨state', key, signature, address, values, vs, kind, below, is, is_type, at_address, stand, held, later, rfl, go⟩ | said
  rotate_left
  · exact .inr said
  cases leaves
  rw [List.append_assoc] at h
  obtain ⟨rfl, rfl⟩ := ends_tail (values_within known h)
  exact .inl ⟨state', key, signature, address, values, vs, kind, stack ++ below, is, is_type, at_address, stand, held, later, by simp [Outcome.stack], go⟩

theorem Stands.size (h : Stands heap s type value vs) : vs.length = type.size := by cases h <;> rfl

/-- An arm of a choice, seen from after the choice. -/
theorem Meets.arm {state : State} {result : Option valtype} (meets : Meets program heap m signatures size gives last (.arm :: labels) [form] [one] names state s d [] [] between inside)
    (known : Values inside.stack) (leaves : LeavesLabel result.toList.length [] inside given) (h : Within d between (pushed stack) (given ++ rest) final outcome)
    (grows : ∀ {key entry}, slots.lookup key = some entry → names.lookup key = some entry) :
    Meets program heap m signatures size gives last labels [form] [one] slots state s d stack rest final outcome := by
  rcases meets with ⟨state', s', locals', values, vs, give, stand, later, good, arm⟩ | ⟨state', s', locals', ending, stop, later, rfl, left⟩ | hands
  · obtain ⟨rfl, rfl⟩ := ends_done arm
    cases leaves
    rw [List.append_nil] at h
    exact .inl ⟨state', s', locals', values, vs, give, stand, later, good.fewer grows, ends_pushed h⟩
  · rcases left.out known leaves h with ⟨_, no, _⟩ | ⟨rfl, left⟩
    · simp at no
    · exact .inr (.inl ⟨state', s', locals', ending, stop, later, rfl, left⟩)
  · exact .inr (.inr (hands.out known leaves h))

/-- The same seen as forms of another type, where the code never goes on or the type is its own, and with fewer names. -/
theorem Meets.fitted {state : State} (meets : Meets program heap m signatures size gives last labels [form] [one] names state s d stack rest final outcome) (fits : type.or_never one)
    (grows : ∀ {key entry}, slots.lookup key = some entry → names.lookup key = some entry) : Meets program heap m signatures size gives last labels [form] [type] slots state s d stack rest final outcome := by
  have fewer : Meets program heap m signatures size gives last labels [form] [one] slots state s d stack rest final outcome :=
    meets.imp_left fun ⟨state', s', locals', values, vs, give, stand, later, good, h⟩ => ⟨state', s', locals', values, vs, give, stand, later, good.fewer grows, h⟩
  rcases fits with rfl | rfl
  · exact fewer
  · exact fewer.never

/-- What a finished run with a call in it comes to: the called function's body gives a value that stands in the call's place,
    and the code after goes on; or the body raises or stops, and the run with it; or nothing is said of the body. -/
def CallsMeet (program : Program) (heap : Heap functions) (m : moduleinst) (signatures : Module) (d : Nat) : Prop :=
  ∀ {key signature address s own under values vs type rest final outcome} {state : State}, signatures.functions key = some signature →
    m.FUNCS[signature.place.toNat]? = some address → heap.ready s → Held heap state.objects s → StandAll heap s signature.takes values vs →
    Within d (s, own) (under ++ pushed vs ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) final outcome →
    ∃ body, ∃ state' : State, ∃ s' ending, program.function key = some body ∧ body.parameters.length = values.length ∧
      Language.Forms.Ends program { state with locals := body.parameters.zip values } body.body state' ending ∧ (Language.Forms.called ending = .stuck Language.Forms.unsaid ∨ heap.Later s s' ∧ Held heap state'.objects s' ∧
      ((∃ value vs', Language.Forms.called ending = .value value ∧ Stands heap s' signature.gives value vs' ∧ Within d (s', own) (under ++ pushed vs') rest final outcome) ∨
        final = (s', own) ∧ Falls heap s' (Language.Forms.called ending) outcome))

/-- Every finished run through this code, no higher than `top`, comes to what these forms do. -/
def Does (program : Program) (heap : Heap functions) (m : moduleinst) (signatures : Module) (size : Nat) (gives : Ty) (top : Nat) (last : Bool) (labels : List Label)
    (slots : Slots) (forms : List Form) (types : List Ty) (code : List instr) (after : Slots) : Prop :=
  ∀ {d state s locals stack rest final outcome}, d ≤ top → heap.ready s → Good heap size slots state s locals →
    Within d (s, ⟨locals, m⟩) (pushed stack) (code ++ rest) final outcome → Meets program heap m signatures size gives last labels forms types after state s d stack rest final outcome

/-- What the rounds of a loop come to: they end by a jump to the loop's exit, where the loop is done, or leave for further out. -/
def Rounds (program : Program) (heap : Heap functions) (m : moduleinst) (signatures : Module) (size : Nat) (gives : Ty) (last isOpen : Bool) (labels : List Label) (form : Form)
    (slots : Slots) (state : State) (s : store) (d : Nat) (final : _root_.Wasm.state) (inside : Outcome) : Prop :=
  (isOpen = true ∧ ∃ state' s' locals', Language.Forms.Ends program state form state' (.value .nothing) ∧ heap.Later s s' ∧ Good heap size slots state' s' locals' ∧
    final = (s', ⟨locals', m⟩) ∧ ∃ below, inside = .branch 0 below) ∨
  Meets program heap m signatures size gives last (.arm :: labels) [form] [if isOpen then .nothing else .never] slots state s d [] [] final inside

/-- Every finished run of a loop comes to that, by its height: the next round is lower. The code before a round puts the opposite
    of the loop's condition on the stack. `kept`: what holds before each round, where the run is no higher than so much. -/
theorem loop_meets {condition body : Form} {test round : List instr} (kept : Nat → State → Prop) (lowered : ∀ {d e state}, e ≤ d → kept d state → kept e state)
    (asks : ∀ {d state s locals rest final outcome}, d ≤ top → heap.ready s → Good heap size slots state s locals → kept d state → Within d (s, ⟨locals, m⟩) [] (test ++ rest) final outcome →
      (∃ yes state' s' locals', Language.Forms.Ends program state condition state' (.value (.truth yes)) ∧ heap.Later s s' ∧ Good heap size between state' s' locals' ∧
        Within d (s', ⟨locals', m⟩) (pushed [number (.I32 (boolToU32 !yes))]) rest final outcome) ∨
      Leaves program heap m signatures size gives false (.arm :: .arm :: labels) [condition] state s final outcome)
    (runs : ∀ {d state s locals rest final outcome}, d ≤ top → heap.ready s → Good heap size between state s locals → kept (d + 1) state → Within d (s, ⟨locals, m⟩) (pushed []) (round ++ rest) final outcome →
      Meets program heap m signatures size gives false (.round slots :: .exit slots isOpen :: labels) [body] [type] after state s d [] rest final outcome)
    (asked_keeps : ∀ {d state state'}, kept d state → Language.Forms.Ends program state condition state' (.value (.truth true)) → kept d state')
    (round_keeps : ∀ {d state state' ending}, kept (d + 1) state → Language.Forms.Ends program state body state' ending → kept d state')
    (shut : isOpen = false → condition = .truth true) (asked_grows : ∀ {key entry}, slots.lookup key = some entry → between.lookup key = some entry) (round_grows : ∀ {key entry}, between.lookup key = some entry → after.lookup key = some entry) :
    ∀ d ≤ top, ∀ {state : State} {s locals final inside}, heap.ready s → Good heap size slots state s locals → kept d state →
      Within d (s, ⟨locals, m⟩) [] [.LOOP (._RESULT none) (test ++ (.BR_IF 1 :: (round ++ (dropped type ++ [.BR 0]))))] final inside →
      Rounds program heap m signatures size gives last isOpen labels (.loop condition body) slots state s d final inside := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d lower =>
  intro low state s locals final outcome ready good keeps h
  obtain ⟨least, mid, inside, given, less, run, leaves, h⟩ := loop_ends h
  have known := kept_values run values_nil
  have low : least ≤ top := by omega
  rcases asks low ready good (lowered (Nat.le_of_lt less) keeps) run with ⟨yes, state1, s1, locals1, asked1, later1, good1, run⟩ | ⟨state1, s1, locals1, ending, stop, later1, rfl, left⟩ | hands
  · have run := jump_ends run
    cases yes with
    | false =>
      obtain ⟨rfl, rfl⟩ : mid = (s1, ⟨locals1, m⟩) ∧ inside = .branch 1 (pushed []) := by simpa [boolToU32] using run
      cases leaves
      obtain ⟨rfl, rfl⟩ := ends_branch h
      have unshut : isOpen = true := by
        cases isOpen with
        | true => rfl
        | false => cases shut rfl; cases (asked1.same .truth).2
      exact .inl ⟨unshut, state1, s1, locals1, .loop_done asked1, later1, good1.fewer asked_grows, rfl, [], rfl⟩
    | true =>
      have keeps1 := asked_keeps (lowered less keeps) asked1
      replace run : Within least (s1, ⟨locals1, m⟩) (pushed []) (round ++ (dropped type ++ [.BR 0])) mid inside := by simpa [boolToU32] using run
      /- one more round from where the body ended -/
      have again : ∀ {state2 s2 locals2 ending}, Language.Forms.Ends program state1 body state2 ending → Language.Forms.roundEnds ending = .inl true → heap.Later s1 s2 → Good heap size slots state2 s2 locals2 →
          mid = (s2, ⟨locals2, m⟩) → given = [.LOOP (._RESULT none) (test ++ (.BR_IF 1 :: (round ++ (dropped type ++ [.BR 0]))))] →
          Rounds program heap m signatures size gives last isOpen labels (.loop condition body) slots state s d final outcome := by
        intro state2 s2 locals2 ending ends goes later2 good2 at_mid is
        subst at_mid is
        have more {done outcome} (next : Language.Forms.Ends program state2 (.loop condition body) done outcome) : Language.Forms.Ends program state (.loop condition body) done outcome :=
          .loop_round asked1 ends (by rw [goes]; exact next)
        rcases lower least less low later2.1 good2 (round_keeps keeps1 ends) (by simpa using h) with ⟨unshut, state', s', locals', ends', later', rest⟩ | meets
        · exact .inl ⟨unshut, state', s', locals', more ends', (later1.trans later2).trans later', rest⟩
        · exact .inr (Meets.higher (meets.from (later1.trans later2) (fun give => .cons (more give.ends) .nil) (fun stop => (more stop.ends).stops fun value same => Stops.no_value (value := value) (same ▸ stop)) rfl) (by omega))
      rcases runs low later1.1 good1 keeps1 run with ⟨state2, s2, locals2, _, _, give2, stand2, later2, good2, run⟩ | ⟨state2, s2, locals2, ending, stop, later2, rfl, left⟩ | hands
      · cases stand2 with | cons value none =>
        cases none
        obtain ⟨rfl, rfl⟩ := ends_branch (drops value run)
        refine again give2.ends rfl later2 (good2.fewer fun h => round_grows (asked_grows h)) rfl ?_
        generalize is : pushed [] = stack at leaves
        cases leaves with
        | here none => simp [List.length_eq_zero_iff.mp none]
        | outer no => simp at no
      · cases left with
        | given stands held =>
          cases leaves
          simp only [Outcome.stack] at known
          obtain ⟨rfl, rfl⟩ := ends_returned (values_within (rest := [.RETURN]) known (by simpa using h))
          exact .inr (.inr (.inl ⟨state2, s2, locals2, _, (Language.Forms.Ends.loop_round asked1 stop.ends ⟨rfl, rfl⟩).stops (by simp), later1.trans later2, rfl, by simpa using .given stands held⟩))
        | falls fell held =>
          obtain ⟨rfl, out⟩ := fell.out leaves h
          exact .inr (.inr (.inl ⟨state2, s2, locals2, _, (Language.Forms.Ends.loop_round asked1 stop.ends
            (by rw [Language.Forms.round_ends fell.comes.called fell.comes fell.no_value]; exact ⟨rfl, rfl⟩)).stops fell.no_value, later1.trans later2, rfl, .falls out held⟩))
        | left found is good2 =>
          simp only [first, Label.exits, Option.map_some, Option.some.injEq, Prod.mk.injEq] at found
          obtain ⟨rfl, rfl, rfl⟩ := found
          rw [show _ = (1 : labelidx) from UInt32.toNat_inj.mp is] at leaves known
          cases leaves
          simp only [Outcome.stack] at known
          obtain ⟨rfl, rfl⟩ := ends_branch (values_within (rest := [.BR _]) known (by simpa using h))
          exact .inl ⟨rfl, state2, s2, locals2, .loop_round asked1 stop.ends ⟨rfl, rfl⟩, later1.trans later2, good2, rfl, _, rfl⟩
        | next found is good2 =>
          simp only [first, Label.rounds, Option.some.injEq, Prod.mk.injEq] at found
          obtain ⟨rfl, rfl⟩ := found
          rw [show _ = (0 : labelidx) from UInt32.toNat_inj.mp is] at leaves known
          refine again stop.ends rfl later2 good2 rfl ?_
          cases leaves with
          | here none => simp [List.length_eq_zero_iff.mp none]
          | outer no => simp at no
      · refine .inr (.inr (.inr ((hands.out known leaves h).from later1 fun answer => ?_)))
        rcases answer with ⟨ending, stop, is, comes⟩ | ⟨no, _⟩
        · have none := fun value (same : ending = .value value) => Stops.no_value (value := value) (same ▸ stop)
          exact .inl ⟨ending, (Language.Forms.Ends.loop_round asked1 stop.ends (by rw [Language.Forms.round_ends is comes none]; exact ⟨rfl, rfl⟩)).stops none, is, comes⟩
        · cases no
  · rcases left.out known leaves h with ⟨_, no, _⟩ | ⟨rfl, left⟩
    · simp at no
    · exact .inr (.inr (.inl ⟨state1, s1, locals1, ending, .loop stop, later1, rfl, left⟩))
  · exact .inr (.inr (.inr ((hands.out known leaves h).same fun answer => answer.of .loop nofun)))

/-- A run of a match's arms is one of the result of the first whose pattern the subject fits, its names holding their parts. -/
theorem arms_meet {state : State} {values : Option valtype} {ty : Ty} (serves : heap.Serves m places) (tagged : heap.Tagged) (code_is : Arms places size subject of values slots taken labels patterns arms code)
    (does : ∀ arm ∈ arms, Does program heap m signatures size gives top last arm.labels arm.slots [arm.result] [arm.type] arm.code arm.after ∧ (∀ {key entry}, arm.slots.lookup key = some entry → arm.after.lookup key = some entry))
    (fits : ∀ arm ∈ arms, ty.or_never arm.type) (one : ty = .never ∨ values.toList.length = ty.size) :
    ∀ {d stack rest final outcome} {locals : Locals}, d ≤ top → heap.ready s → Good heap size slots state s locals → At locals subject v → Stands heap s of value [v] → (∀ word ∈ taken, ∀ parts, value ≠ .case word parts) →
      Within d (s, ⟨locals, m⟩) (pushed stack) (code ++ rest) final outcome →
      ∃ held picked, Language.Forms.chosen patterns (arms.map (·.result)) value = some (held, picked) ∧ Meets program heap m signatures size gives last labels [picked] [ty] slots (state.hold held) s d stack rest final outcome := by
  induction code_is generalizing s with
  | last opens covered same =>
    intro d stack rest final outcome locals low ready good there stands left h
    subst same
    rw [serves.cases] at opens covered
    obtain ⟨held, holds⟩ := Option.isSome_iff_exists.mp (covers_holds stands covered left)
    obtain ⟨locals1, _, good1, h⟩ := opened_ends ready serves.typed _ opens holds stands fetches_subject there good h
    obtain ⟨does, grows⟩ := does _ List.mem_cons_self
    exact ⟨held, _, by simp [Language.Forms.chosen, holds], (does low ready good1 h).fitted (fits _ List.mem_cons_self) fun known => grows (opened_grows _ opens known)⟩
  | arm tests opens same _ ih =>
    intro d stack rest final outcome locals low ready good there stands left h
    rw [serves.cases] at opens ih
    rw [List.append_assoc] at h
    obtain ⟨s1, later1, h⟩ := tested_ends serves tagged _ tests ready stands fetches_subject there h
    obtain ⟨mid, inside, given, body, leaves, h⟩ := choice_ends h
    have known := kept_values body values_nil
    cases fit : Pattern.held _ value with
    | some held =>
      obtain ⟨does, grows⟩ := does _ List.mem_cons_self
      have body := opened_ends (rest := []) (stack := []) later1.later.1 serves.typed _ opens fit (stands.later later1.later) fetches_subject there (good.quiet later1) (by simpa [fit, boolToU32] using body)
      obtain ⟨locals1, _, good1, body⟩ := body
      rw [same] at does
      exact ⟨held, _, by simp [Language.Forms.chosen, fit], ((does low later1.later.1 good1 body).fitted (fits _ List.mem_cons_self) fun known => grows (opened_grows _ opens known)).arm known leaves h id |>.from later1.later id id rfl⟩
    | none =>
      obtain ⟨held, picked, first, meets⟩ := ih (fun arm member => does arm (List.mem_cons_of_mem _ member)) (fun arm member => fits arm (List.mem_cons_of_mem _ member)) (stack := []) (rest := []) low later1.later.1 (good.quiet later1) there (stands.later later1.later)
        (fun word member parts is => by
          subst is
          rcases List.mem_append.mp member with here | before
          · have := taken_holds stands here; simp [fit] at this
          · exact left _ before parts rfl) (by simpa [fit, boolToU32] using body)
      exact ⟨held, picked, by simp [Language.Forms.chosen, fit, first], meets.arm known leaves h id |>.from later1.later id id rfl⟩

theorem compiled_meets {gives : Ty} (carries : Carries program functions m heap signatures) (short : top ≤ 2 ^ 62) (calls : ∀ d ≤ top, CallsMeet program heap m signatures d) :
    ∀ {last labels slots forms types code after}, Compiled signatures size gives last labels slots forms types code after →
    Does program heap m signatures size gives top last labels slots forms types code after := by
  intro last labels slots forms types code after compiled
  induction compiled with
  | nil => intro d state s locals stack rest final outcome _ ready good h; exact .inl ⟨state, s, locals, [], [], .nil, .nil, .same ready, good, h⟩
  | cons _ _ one two =>
    intro d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (one low ready good h).then .here fun give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    refine (two low later1.1 good1 h).elim ?_ (Or.elim · ?_ ?_ |> .inr)
    · intro ⟨state2, s2, locals2, values2, vs2, give2, stand2, later2, good2, h⟩
      exact .inl ⟨state2, s2, locals2, _, _, .cons give1.ends give2, .cons (value.later later2) stand2, later1.trans later2, good2, by simpa using h⟩
    · intro ⟨state2, s2, locals2, ending, stop, later2, more⟩
      exact .inl ⟨state2, s2, locals2, ending, .later give1 stop, later1.trans later2, more⟩
    · intro hands
      exact .inr (hands.from later1 fun answer => answer.of (.later give1) nofun)
  | number is small =>
    intro d state s locals stack rest final outcome _ ready good h
    have h := straight_ends (stack := stack) (locals := locals) (code := [.CONST (.I64 _)]) rfl h
    exact .inl ⟨state, s, locals, _, [_], .cons .number .nil, .cons (.int ((heap.small ready (is ▸ small)).mpr is)) .nil, .same ready, good, h⟩
  | constant known _ ih =>
    intro d state s locals stack rest final outcome low ready good h
    obtain ⟨⟨value, literal⟩, name, known⟩ := carries.constant _ _ known
    refine (ih low ready good h).then (fun stop => absurd (((literal state).same stop.ends).2 ▸ stop) Stops.no_value) fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons stands none =>
    cases none
    obtain ⟨rfl, same⟩ := give1.ends.same (literal state)
    cases same
    exact .inl ⟨state1, s1, locals1, _, _, .cons (Language.Forms.Ends.call (values := []) .nil known rfl (literal _) (by simp [Language.Forms.called])) .nil, stands.all, later1, good1, by simpa using h⟩
  | text known =>
    intro d state s locals stack rest final outcome _ ready good h
    obtain ⟨v, is, h⟩ := text_ends carries.serves known ready h
    exact .inl ⟨state, s, locals, _, [v], .cons .text .nil, .cons (.text is) .nil, .same ready, good, h⟩
  | built known parts fixed =>
    intro d state s locals stack rest final outcome _ ready good h
    obtain ⟨address, kept, at_address, at_kept, stands⟩ := carries.serves.built _ _ _ fixed s ready
    obtain ⟨under, held, between, given, shape, ⟨got, found, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
    simp only [global_z, at_address, Option.bind_eq_bind, Option.bind_some, at_kept, Option.some.injEq] at found
    subst found
    rw [List.append_nil] at shape
    exact .inl ⟨state, s, locals, _, [kept.VALUE], .cons (.case (literals_give parts)) .nil, (stands _ (carries.serves.cases ▸ known)).all, .same ready, good, by
      rw [List.singleton_append, pushed_cons, shape]; exact values_within (values_cons (val_to_instr_is_val _) values_nil) h⟩
  | @made word shaped labels slots forms code _ last known some_values _ ih =>
    intro d state s locals stack rest final outcome low ready good h
    have h := straight_ends (stack := stack) (locals := locals) (code := [.CONST (.I32 _)]) (rest := code ++ [.STRUCT_NEW _] ++ rest) rfl (by simpa using h)
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .case fun {state1 s1 locals1 values vs} give1 stand1 later1 good1 h => ?_
    rw [carries.serves.cases] at known
    have lengths := stand1.length some_values
    obtain ⟨new, at_type, holds, h⟩ := made_ends carries.serves.typed (.inl known) lengths.1 h
    have at_new : ({ s1 with STRUCTS := s1.STRUCTS ++ #[new] } : store).STRUCTS[s1.STRUCTS.size]? = some new := by simp
    have shape : new = ⟨new.TYPE, (.val (number (.I32 shaped.tag)) :: vs.reverse.map .val).toArray⟩ := by rw [← holds]
    have quiet := grown_quiet (new := new) later1.1 (.inl known) at_type fun ⟨_, _, one, two⟩ => heap.separate one two known at_type
    exact .inl ⟨_, _, locals1, _, [.ref (.REF_STRUCT_ADDR s1.STRUCTS.size)], .cons (.case give1) .nil, Stands.all (.case known at_type (at_new.trans (congrArg some shape)) lengths.2 (by simp [lengths.1]) fun i type part v one two three =>
      (stand1.part some_values i type part v one two three).later quiet.later), later1.trans quiet.later, good1.quiet quiet, h⟩
  | @record word shaped labels slots forms code _ last known apart sizes some_values _ ih =>
    intro d state s locals stack rest final outcome low ready good h
    have h := straight_ends (stack := stack) (locals := locals) (code := [.CONST (.I32 _)]) (rest := code ++ [.STRUCT_NEW _] ++ rest) rfl (by simpa using h)
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .record fun {state1 s1 locals1 values vs} give1 stand1 later1 good1 h => ?_
    rw [carries.serves.classes] at known
    have lengths := stand1.length some_values
    have makes : heap.makes word shaped.toShape := .inr ⟨_, known⟩
    obtain ⟨new, at_type, holds, h⟩ := made_ends carries.serves.typed makes lengths.1 h
    have changing : heap.changing new.TYPE := ⟨_, _, known, at_type⟩
    have later := grown_later (new := new) later1.1 makes at_type
    have at_new : ({ s1 with STRUCTS := s1.STRUCTS ++ #[new] } : store).STRUCTS[s1.STRUCTS.size]? = some new := by simp
    have shape : new = ⟨new.TYPE, (.val (number (.I32 shaped.tag)) :: vs.reverse.map .val).toArray⟩ := by rw [← holds]
    have objects := good1.objects.made (object := .record word (shaped.fields.zip values)) later changing (.record known at_type (at_new.trans (congrArg some shape)) (by simp [lengths.1]) fun i name type one two => by
      have inside := (List.getElem?_eq_some_iff.mp two).1
      have value := List.getElem?_eq_getElem (l := values) (i := i) (lengths.2 ▸ inside)
      have v := List.getElem?_eq_getElem (l := vs.reverse) (i := i) (by simpa [lengths.1] using inside)
      exact ⟨_, _, zip_finds apart one value, v, (stand1.part some_values i type _ _ two value v).later later⟩)
    exact .inl ⟨_, _, locals1, _, [.ref (.REF_STRUCT_ADDR s1.STRUCTS.size)], .cons (.record give1) .nil, Stands.all (.record known at_type
      (by rw [(heap.objects_grown new).1 changing, ← good1.objects.size]; simp) (by rw [kind, at_new, shape]; rfl)), later1.trans later,
      ⟨good1.size_is, objects, good1.holds_later later⟩, h⟩
  | @get _ _ _ _ _ _ shaped i field type _ _ known field_is type_is ih =>
    intro d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .get fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    rw [carries.serves.classes] at known
    obtain ⟨v, rfl⟩ := value.single nofun
    obtain ⟨place, address, kept, vs, fields, rfl, is, typed, there, object, at_address, size, holds⟩ := good1.objects.instance_ carries.named value known
    cases is
    obtain ⟨part, v, found, at_i, stands⟩ := holds i field type field_is type_is
    have few := few_parts carries.serves.typed (.inr ⟨_, known⟩) type_is
    have h := get_ends (v := v) at_address (by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt few]; simp [at_i]) h
    exact .inl ⟨_, s1, locals1, _, [v], .cons (.get give1.ends (by simp [State.part, object, Language.Forms.Object.fields, found])) .nil, stands.all, later1, good1, h⟩
  | @put _ _ _ _ _ _ _ _ shaped i field _ _ known apart field_is type_is some_value ih =>
    intro d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .put fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons subject more =>
    cases more with | cons value none =>
    cases none
    rw [carries.serves.classes] at known
    obtain ⟨v, rfl⟩ := subject.single nofun
    obtain ⟨w, rfl⟩ := value.single some_value
    obtain ⟨place, address, kept, vs, fields, rfl, is, typed, there, object, at_address, size, holds⟩ := good1.objects.instance_ carries.named subject known
    cases is
    have makes : heap.makes _ shaped.toShape := .inr ⟨_, known⟩
    have h := put_ends carries.serves.typed makes typed at_address h
    obtain ⟨later, objects⟩ := good1.objects.written later1.1 known typed there at_address size holds apart field_is type_is value (few_parts carries.serves.typed makes type_is)
    exact .inl ⟨_, _, locals1, _, [], .cons (.put give1 (changed_is object) (by simp)) .nil, .cons .nothing .nil, later1.trans later,
      ⟨good1.size_is, objects, good1.holds_later later⟩, h⟩
  | raise _ known ih =>
    intro d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    cases value with | text is =>
    obtain ⟨address, at_address, raises⟩ := carries.serves.raise _ known
    rw [pushed_append] at h
    obtain ⟨_, h⟩ := call_reference at_address h
    obtain ⟨s2, exception, later2, raised, rfl, rfl⟩ := raises later1.1 is h
    exact .inr (.inl ⟨state1, s2, locals1, _, (Language.Forms.Ends.prim (outcome := .raised (.text _)) give1 rfl (by simp)).stops (by simp), later1.trans later2.later, rfl, .falls (.raised raised) (good1.objects.quiet later2)⟩)
  | truth =>
    intro d state s locals stack rest final outcome _ ready good h
    have h := straight_ends (stack := stack) (locals := locals) (code := [.CONST (.I32 _)]) rfl h
    exact .inl ⟨state, s, locals, _, [_], .cons .truth .nil, .cons .truth .nil, .same ready, good, h⟩
  | nothing =>
    intro d state s locals stack rest final outcome _ ready good h
    exact .inl ⟨state, s, locals, _, [], .cons .nothing .nil, .cons .nothing .nil, .same ready, good, h⟩
  | name known =>
    intro d state s locals stack rest final outcome _ ready good h
    obtain ⟨value, v, read, there, stands⟩ := good.holds _ _ _ known
    have h := straight_ends (stack := stack) (locals := locals) (code := [.LOCAL_GET _]) (by rw [straight_get there]; rfl) h
    exact .inl ⟨state, s, locals, _, [v], .cons (.name (by simp [State.read, read])) .nil, stands.all, .same ready, good, h⟩
  | @set _ _ _ _ _ _ place _ _ _ some_value free inside _ ih =>
    intro d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .set fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    obtain ⟨v, rfl⟩ := value.single some_value
    have h := straight_ends (code := [.LOCAL_TEE place]) (locals' := locals1.set! place.toNat (some v)) (stack' := v :: stack) (by simp [straight, good1.size_is, inside]) h
    exact .inl ⟨_, s1, _, _, [v], .cons (.set give1.ends) .nil, value.all, later1, good1.write free inside value, h⟩
  | only _ ih =>
    intro d state s locals stack rest final outcome low ready good h
    exact (ih low ready good h).from (.same ready) (fun give => .cons (.block give) .nil) .block rfl
  | block _ _ one two =>
    intro d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc, List.append_assoc] at h
    refine (one low ready good h).then (fun stop => .block stop.here) fun give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    exact (two low later1.1 good1 (drops value h)).from later1 (give_block give1) (stops_block give1) rfl
  | @choose labels slots condition _ between last yes_form _ _ _ no_form _ _ _ type _ asked yes_code no_code yes_fits no_fits _ cond_ih yes_ih no_ih =>
    intro d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (cond_ih low ready good h).then .choose fun {state1 s1 _ _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    cases value with | @truth yes =>
    obtain ⟨mid, inside, given, arm, leaves, h⟩ := choice_ends h
    have known := kept_values arm values_nil
    have finish : ∀ {names : Slots} {one}, (∀ {key entry}, between.lookup key = some entry → names.lookup key = some entry) → type.or_never one →
        Meets program heap m signatures size gives last (.arm :: labels) [if yes then yes_form else no_form] [one] names state1 s1 d [] [] mid inside →
        Meets program heap m signatures size gives last labels [.choose condition yes_form no_form] [type] between state s d stack rest final outcome := by
      intro names one grows fits meets
      have meets := (meets.arm known leaves h grows).from later1 (outer := [.choose condition yes_form no_form]) (fun give => .cons (.choose give1.ends give.ends) .nil) (stops_choose give1) rfl
      rcases fits with rfl | rfl
      · exact meets
      · exact meets.never
    cases yes with
    | true => exact finish yes_code.grows yes_fits (yes_ih (stack := []) (rest := []) low later1.1 good1 (by simpa [boolToU32] using arm))
    | false => exact finish no_code.grows no_fits (no_ih (stack := []) (rest := []) low later1.1 good1 (by simpa [boolToU32] using arm))
  | fits _ some_value unused inside code_is arms_are fits one ih arms_ih =>
    intro d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .fits fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    obtain ⟨v, rfl⟩ := value.single some_value
    have written {x : localidx} (less : x.toNat < size) : straight locals1 (v :: stack) [.LOCAL_SET x] = some (locals1.set! x.toNat (some v), stack) := by simp [straight, good1.size_is, less]
    have h := straight_ends (code := [.LOCAL_SET _]) (written inside) h
    obtain ⟨held, picked, first, meets⟩ := arms_meet carries.serves carries.tagged code_is (fun arm member => ⟨arms_ih arm member, (arms_are arm member).grows⟩) fits one low later1.1 (good1.scratch unused)
      (at_same (by rw [good1.size_is]; exact inside)) value nofun h
    exact meets.from later1 (fun give => .cons (.fits give1.ends first give.ends) .nil) (stops_fits give1 first) rfl
  | @loop _ _ _ one _ _ _ _ _ _ _ asked again shut cond_ih body_ih =>
    intro d state s locals stack rest final outcome low ready good h
    obtain ⟨least, between, inside, given, less, run, leaves, h⟩ := block_ends h
    rcases loop_meets (fun _ _ => True) (fun _ _ => trivial) (fun low ready good _ run => by
        rw [List.append_assoc] at run
        rcases cond_ih (stack := []) low ready good run with ⟨state1, s1, locals1, _, _, give1, stand1, later1, good1, run⟩ | leaves
        · cases stand1 with | cons value none =>
          cases none
          cases value with | @truth yes =>
          exact .inl ⟨yes, state1, s1, locals1, give1.ends, later1, good1, straight_ends (code := [.TESTOP (.inn .I32) .EQZ]) (by cases yes <;> rfl) run⟩
        · exact .inr leaves) (fun low ready good _ run => body_ih low ready good run) (fun _ _ => trivial) (fun _ _ => trivial)
      shut asked.grows again.grows least (by omega) ready good trivial (test := one ++ [.TESTOP (.inn .I32) .EQZ]) (by simpa using run) with ⟨rfl, state', s', locals', ends, later, good, rfl, below, rfl⟩ | meets
    · cases leaves with
      | here none =>
        cases List.length_eq_zero_iff.mp none
        exact .inl ⟨state', s', locals', _, [], .cons ends .nil, .cons .nothing .nil, later, good, h.higher (Nat.le_of_lt less)⟩
      | outer no => simp at no
    · exact (meets.arm (result := none) (kept_values run values_nil) leaves h id).higher (Nat.le_of_lt less)
  | @count labels slots limit one between key limit_place place body type round after last asked limit_takes place_takes round_is alone cond_ih body_ih =>
    intro d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (cond_ih low ready good h).then .count fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    cases value with | @int word n holds =>
    by_cases enough : Language.Forms.leastLimit ≤ n
    rotate_left
    · exact .inr (.inr (.inr ⟨state1, .inl ⟨_, (Language.Forms.Ends.count_unsaid give1.ends enough).stops (by simp), rfl, .unsaid rfl⟩⟩))
    have good3 := (good1.write limit_takes.1 limit_takes.2.1 (.int holds)).write place_takes.1 place_takes.2.1 (.int ((heap.small (word := 0) later1.1 (by unfold Small; decide)).mpr rfl))
    rw [count_code, List.append_assoc, List.append_assoc] at h
    have h := straight_ends (locals' := (locals1.set! limit_place.toNat (some (int64 word))).set! place.toNat (some (int64 0))) (code := [.LOCAL_SET limit_place, .CONST (.I64 0), .LOCAL_TEE place, .DROP]) (stack' := stack)
      (by simp [straight, good1.size_is, limit_takes.2.1, place_takes.2.1]) h
    obtain ⟨least, mid, inside, given, less, run, leaves, h⟩ := block_ends h
    let kept (d : Nat) (state : State) : Prop := (∃ i : Int, state.read key = some (.int i) ∧ 0 ≤ i ∧ i + d ≤ 2 ^ 62) ∧ state.read (limitOf key) = some (.int n)
    have place_known : (counting between key limit_place place).lookup key = some (place, .int) := by simp [counting]
    have limit_known : (counting between key limit_place place).lookup (limitOf key) = some (limit_place, .int) := by
      simp [counting, List.lookup_cons, beq_eq_false_iff_ne.mpr limitOf_other]
    have free : (counting between key limit_place place).free place key := by
      intro entry member same
      rcases List.mem_cons.mp member with rfl | member
      · rfl
      · exact place_takes.1 entry member same
    have stands {state : State} {s locals name at_ i} (good : Good heap size (counting between key limit_place place) state s locals) (known : (counting between key limit_place place).lookup name = some (at_, .int)) (is : state.read name = some (.int i)) :
        ∃ word, At locals at_ (int64 word) ∧ heap.holds s word i := by
      obtain ⟨_, _, read, there, stands⟩ := good.holds _ _ _ known
      cases read.symm.trans is
      cases stands with | int holds => exact ⟨_, there, holds⟩
    have rounds := loop_meets (program := program) (m := m) (signatures := signatures) (gives := gives) (top := top) (last := last) (isOpen := true) (labels := labels) (condition := .prim "int.lt" [.name key, .name (limitOf key)]) (body := .block [.set key (.prim "int.add" [.name key, .number 1]), body])
      (test := count_done limit_place place) (round := count_up place ++ round) (between := counting between key limit_place place) (type := type) (after := after) kept
      (fun lower ⟨⟨i, at_, from_, to⟩, more⟩ => ⟨⟨i, at_, from_, by omega⟩, more⟩)
      (fun {d state s locals rest final outcome} low ready good keeps run => by
        obtain ⟨⟨i, at_, from_, to⟩, more⟩ := keeps
        obtain ⟨p, at_place, p_is⟩ := stands good place_known at_
        obtain ⟨l, at_limit, l_is⟩ := stands good limit_known more
        obtain ⟨_, rfl⟩ := run.some
        refine .inl ⟨_, state, s, locals, Language.Forms.counted_asks at_ more, .same ready, good, straight_ends (stack := []) (code := count_done limit_place place) ?_ run⟩
        rw [count_done, straight_get at_place, straight_get at_limit, ← heap.reached ready p_is (by unfold Small; omega) l_is enough]; rfl)
      (fun {d state s locals rest final outcome} low ready good keeps run => by
        obtain ⟨⟨i, at_, from_, to⟩, more⟩ := keeps
        obtain ⟨p, at_place, p_is⟩ := stands good place_known at_
        obtain ⟨_, rfl⟩ := run.some
        have there : place.toNat < locals.size := by rw [good.size_is]; exact place_takes.2.1
        have p_small := heap.small_word ready p_is (by unfold Small; omega)
        have up : (p + 1).toBitVec.toInt = i + 1 := by
          rw [UInt64.toBitVec_add, sum_exact (by rw [p_small]; unfold Small; omega) (by unfold Small; decide), p_small]; rfl
        have good := good.write free place_takes.2.1 (.int ((heap.small ready (by rw [up]; unfold Small; omega)).mpr up))
        have run := straight_ends (stack := []) (stack' := []) (locals' := locals.set! place.toNat (some (int64 (p + 1)))) (code := count_up place)
          (by rw [count_up, straight_get at_place]; show (if place.toNat < locals.size then _ else none) = _; rw [if_pos there]; rfl) (by simpa only [List.append_assoc] using run)
        have give : Give program state [_] _ [_] := .cons (Language.Forms.counted_up at_) .nil
        exact (body_ih low ready (good.fewer fun h => lookup_grows (.inr place_known) h) run).from (.same ready) (fun last => give_block give (.cons (.block last) .nil)) (fun stop => stops_block give (.block stop)) rfl)
      (fun ⟨⟨i, at_, more⟩, to⟩ ends => by obtain ⟨rfl, _⟩ := ends.same (Language.Forms.counted_asks at_ to); exact ⟨⟨i, at_, more⟩, to⟩)
      (fun {d state state' ending} ⟨⟨i, at_, from_, more⟩, to⟩ ends => by
        have ends := ends.rest (Language.Forms.counted_up at_)
        refine ⟨⟨i + 1, by rw [ends.keeps alone.1, Language.Forms.read_write, ite_eq_left rfl], by omega, by omega⟩, ?_⟩
        rw [ends.keeps alone.2, Language.Forms.write_keeps limitOf_other.symm, to])
      nofun id round_is.grows least (by omega) later1.1 good3
      ⟨⟨0, by rw [Language.Forms.read_write, ite_eq_left rfl]; rfl, by omega, by omega⟩, by rw [Language.Forms.write_keeps limitOf_other.symm, Language.Forms.read_write, ite_eq_left rfl]⟩
      (by simpa only [List.append_assoc] using run)
    have grows : ∀ {name entry}, between.lookup name = some entry → (counting between key limit_place place).lookup name = some entry := counting_grows limit_takes place_takes
    rcases rounds with ⟨_, state', s', locals', ends, later, good, rfl, below, rfl⟩ | meets
    · cases leaves with
      | here none =>
        cases List.length_eq_zero_iff.mp none
        exact .inl ⟨state', s', locals', _, [], .cons (.count give1.ends enough ends) .nil, .cons .nothing .nil, later1.trans later, good.fewer grows, h.higher (Nat.le_of_lt less)⟩
      | outer no => simp at no
    · exact ((meets.arm (result := none) (kept_values run values_nil) leaves h grows).higher (Nat.le_of_lt less)).from later1 (fun give => .cons (.count give1.ends enough give.ends) .nil)
        (fun stop => (Language.Forms.Ends.count give1.ends enough stop.ends).stops fun value same => Stops.no_value (value := value) (same ▸ stop)) rfl
  | leave found inside is =>
    intro d state s locals stack rest final outcome _ ready good h
    obtain ⟨rfl, rfl⟩ := ends_branch h
    exact .inr (.inl ⟨state, s, locals, _, Language.Forms.Ends.leave.stops (by simp), .same ready, rfl, .left found is (good.fewer inside.grows)⟩)
  | again found inside is =>
    intro d state s locals stack rest final outcome _ ready good h
    obtain ⟨rfl, rfl⟩ := ends_branch h
    exact .inr (.inl ⟨state, s, locals, _, Language.Forms.Ends.again.stops (by simp), .same ready, rfl, .next found is (good.fewer inside.grows)⟩)
  | give _ fits ih =>
    intro d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).returning fun {_ s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    obtain ⟨rfl, rfl⟩ := ends_returned h
    refine .inr (.inl ⟨_, s1, locals1, _, (Language.Forms.Ends.give give1.ends).stops (by simp), later1, rfl, ?_⟩)
    rcases fits with rfl | rfl
    · rw [pushed_append]; simpa using .given value good1.objects
    · cases value
  | handed _ ih =>
    intro d state s locals stack rest final outcome low ready good h
    refine (ih low ready good h).returning fun _ stand1 _ _ _ => ?_
    cases stand1 with | cons value _ => cases value
  | dead _ ih =>
    intro d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    exact (ih low ready good h).never
  | @row _ _ _ _ _ _ row _ _ _ _ _ known l_unused r_unused o_unused sizes apart ih =>
    intro d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one more =>
    cases more with | cons two none =>
    cases none
    cases one with | int one =>
    cases two with | int two =>
    have places := good1.size_is.symm ▸ sizes
    rename_i _ a _ b
    by_cases stops : row.divides = true ∧ b = 0
    · obtain ⟨divides, rfl⟩ := stops
      obtain ⟨rfl, rfl⟩ := row_traps _ divides later1.1 two places apart.1 h
      obtain ⟨why, means⟩ : ∃ why, ∀ state : State, state.operate _ [.int a, .int 0] = (state, .stopped why) := row_stops known divides
      exact .inr (.inl ⟨_, _, _, _, (Language.Forms.Ends.prim give1 (means _) (by simp)).stops (by simp), later1, rfl, .falls .stopped good1.objects⟩)
    have asked := fun divides zero => stops ⟨divides, zero⟩
    obtain ⟨s2, value, fast, later2, right, h⟩ := row_runs _ (carries.serves.slow _) asked later1.1 one two places apart h
    obtain ⟨gives, means, stands⟩ := row_means known asked right
    exact .inl ⟨_, s2, _, _, [value], .cons (.prim give1 (means _) (by simp)) .nil, stands.all, later1.trans later2.later,
      (good1.scratches l_unused r_unused o_unused).quiet later2, h⟩
  | equal _ ih =>
    intro d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {_ s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one more =>
    cases more with | cons two none =>
    cases none
    cases one with | @int u a one =>
    cases two with | @int v b two =>
    have h := straight_ends (stack' := number (.I32 (boolToU32 (u == v))) :: stack) (locals' := locals1) (code := [.RELOP (.inn .I64) (.int .EQ)]) rfl h
    have same : (u == v) = decide (a = b) := by rw [Bool.eq_iff_iff]; simpa using heap.one_word later1.1 one two
    rw [same] at h
    exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 rfl (by simp)) .nil, .cons .truth .nil, later1, good1, h⟩
  | same _ known ih =>
    intro d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {_ s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one more =>
    cases more with | cons two none =>
    cases none
    cases one with | text one =>
    cases two with | text two =>
    obtain ⟨address, at_address, equates⟩ := carries.serves.equal _ known
    rw [pushed_append] at h
    obtain ⟨_, h⟩ := call_reference at_address h
    obtain ⟨s2, later2, h⟩ := equates later1.1 one two h
    exact .inl ⟨_, s2, locals1, _, [_], .cons (.prim give1 rfl (by simp)) .nil, .cons .truth .nil, later1.trans later2.later, good1.quiet later2, by
      rw [List.singleton_append, pushed_cons]; exact h⟩
  | word known _ ih =>
    intro d state s locals stack rest final outcome low ready good h
    obtain ⟨name, parameters, apart, count, known⟩ := carries.operator _ _ known
    refine (ih low ready good h).then (fun stop => (word_ends known apart count stop.ends).stops fun value same => Stops.no_value (value := value) (same ▸ stop)) fun give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    exact .inl ⟨_, _, _, _, _, .cons (word_ends known apart count give1.ends) .nil, value.all, later1, good1, by simpa using h⟩
  | @call _ _ _ _ _ signature _ _ _ known ih =>
    intro d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .call fun {_ _ locals1 _ _} give1 stand1 later1 good1 h => ?_
    obtain ⟨address, _, _, _, _, _, _, _, at_address, _⟩ := carries.function _ _ known
    rw [pushed_append] at h
    obtain ⟨_, h⟩ := call_reference at_address h
    obtain ⟨body, state2, s2, ending, defined, fits, ends, said | ⟨later2, held2, ⟨value, vs2, is, stands, h⟩ | ⟨rfl, fell⟩⟩⟩ := calls _ low known at_address later1.1 good1.objects stand1 h
    · have called := Language.Forms.Ends.call give1 defined fits ends (by simp [said])
      exact .inr (.inr (.inr ⟨_, .inl ⟨_, (said ▸ called).stops (by simp), rfl, .unsaid rfl⟩⟩))
    · rw [← pushed_append] at h
      have called := Language.Forms.Ends.call give1 defined fits ends (by simp [is])
      rw [is] at called
      exact .inl ⟨_, s2, locals1, _, vs2, .cons called .nil, stands.all, later1.trans later2, ⟨good1.size_is, held2, good1.holds_later later2⟩, h⟩
    · have called := Language.Forms.Ends.call give1 defined fits ends fell.comes.ends
      exact .inr (.inl ⟨_, s2, locals1, _, called.stops fell.no_value, later1.trans later2, rfl, .falls fell held2⟩)
  | hand _ known same ih =>
    intro d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .call fun {state1 _ _ _ _} give1 stand1 later1 good1 h => ?_
    obtain ⟨address, _, _, _, _, _, _, _, at_address, _⟩ := carries.function _ _ known
    obtain ⟨rfl, kind, rfl⟩ := return_call_ends at_address h
    refine .inr (.inr (.inl ⟨state1, _, _, address, _, _, kind, pushed stack, known, same, at_address, stand1, good1.objects, later1, by rw [pushed_append],
      fun body done ending out defined fits ends is comes => ⟨{ done with locals := state1.locals }, rfl, ?_⟩⟩))
    have called := Language.Forms.Ends.call give1 defined fits ends (by rw [is]; exact comes.ends)
    rw [is] at called
    cases comes with
    | value => exact .inr ⟨rfl, _, rfl, .cons called .nil⟩
    | raised => exact .inl ⟨_, called.stops (by simp), rfl, .raised⟩
    | stopped => exact .inl ⟨_, called.stops (by simp), rfl, .stopped⟩
    | unsaid there => exact .inl ⟨_, called.stops (by simp), rfl, .unsaid there⟩

/-- By the height of the run: a function's body is lower than its call, and so is a call its body ends in. -/
theorem calls_meet (carries : Carries program functions m heap signatures) : ∀ d ≤ 2 ^ 62, CallsMeet program heap m signatures d := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d lower =>
  intro short key signature address s own under values vs type rest final outcome state known at_address ready objects stand h
  obtain ⟨address', callee, body, place, declared, code, takes, gives', at_address', found, code_known, home, type_known, gives_size, count, some_values, defined, parameters, few, one, names, fits_type, compiled⟩ := carries.function _ _ known
  cases at_address.symm.trans at_address'
  obtain ⟨vs_size, values_size⟩ := stand.length some_values
  have callee_known : s.FUNCS[address]? = some callee := by rw [heap.functions_kept ready]; exact found
  obtain ⟨height, between, inside, less, ends, fallen, valued, called⟩ := reference_ends (arguments := vs.reverse) callee_known type_known code_known (by simp [vs_size, count]) h
  rw [home] at ends
  have start : Good heap (takes.length + declared.length) (entered 0 body.parameters signature.takes) { state with locals := body.parameters.zip values } s
      ((vs.reverse.map some ++ declared.map fun l => default_val l.t).toArray) := by
    refine ⟨by simp [vs_size, count], objects, entered_holds stand some_values parameters (by omega) fun i v h => ?_⟩
    have inside := (List.getElem?_eq_some_iff.mp h).1
    simp only [Nat.zero_add, List.getElem?_toArray]
    rw [List.getElem?_append_left (by simpa using inside), List.getElem?_map, h]; rfl
  rcases compiled_meets carries (by omega) (fun e at_most => lower e (Nat.lt_of_le_of_lt at_most less) (by omega)) compiled (stack := []) (rest := []) (Nat.le_refl _) ready start (by simpa using ends) with
    ⟨state', s', locals', values', vs', give, stand', later, good, done⟩ | ⟨state', s', locals', ending, stop, later, rfl, left⟩ |
    ⟨state', key', signature', address', values', vs', kind, below, known', same_type, at_address', stand', held', later, same, go⟩ | ⟨done, said⟩
  · obtain ⟨rfl, same⟩ := ends_done done
    cases stand' with | cons value none =>
    cases none
    rcases fits_type with rfl | rfl
    · exact ⟨body, state', s', _, defined, by omega, give.ends, .inr ⟨later, good.objects, .inl ⟨_, _, rfl, value, (valued _ (value.size.trans gives_size.symm) (.inl (by simpa using same))).higher (by omega)⟩⟩⟩
    · cases value
  · cases left with
    | given stands held => exact ⟨body, state', s', _, defined, by omega, stop.ends, .inr ⟨later, held, .inl ⟨_, _, rfl, stands, (valued _ (stands.size.trans gives_size.symm) (.inr ⟨_, rfl⟩)).higher (by omega)⟩⟩⟩
    | falls fell held =>
      obtain ⟨rfl, rfl⟩ := fallen fell.kind
      exact ⟨body, state', s', _, defined, by omega, stop.ends, .inr ⟨later, held, .inr ⟨rfl, by rw [fell.comes.called]; exact fell⟩⟩⟩
    | left no | next no => cases no
  · obtain ⟨address'', callee', _, _, _, _, takes', _, at_address'', found', _, _, type', _, count', some_values', _⟩ := carries.function _ _ known'
    cases at_address'.symm.trans at_address''
    have next := called _ _ _ _ _ _ _ same (by rw [heap.functions_kept later.1]; exact found') type' (by rw [(stand'.length some_values').1, count'])
    obtain ⟨body', state2, s2, ending, defined', fits, ends, comes⟩ := lower height less (by omega) known' at_address' later.1 held' stand' next
    have answered (coming : Language.Forms.Comes (Language.Forms.called ending)) : ∃ done ending', done.objects = state2.objects ∧
        Language.Forms.Ends program { state with locals := body.parameters.zip values } body.body done ending' ∧ Language.Forms.called ending' = Language.Forms.called ending := by
      obtain ⟨done, objects, ⟨ending', stop, is, _⟩ | ⟨_, value, is, give⟩⟩ := go _ _ _ _ defined' fits ends rfl coming
      · exact ⟨done, _, objects, stop.ends, is⟩
      · exact ⟨done, _, objects, give.ends, is.symm⟩
    rcases comes with said | ⟨later2, held2, ⟨value, vs2, is, stands, h⟩ | ⟨rfl, fell⟩⟩
    · obtain ⟨done, ending', _, ends', is'⟩ := answered (said ▸ .unsaid rfl)
      exact ⟨body, done, s, ending', defined, by omega, ends', .inl (is'.trans said)⟩
    · obtain ⟨done, ending', objects, ends', is'⟩ := answered (is ▸ .value)
      exact ⟨body, done, s2, ending', defined, by omega, ends', .inr ⟨later.trans later2, objects ▸ held2, .inl ⟨value, vs2, is'.trans is, same_type ▸ stands, h.higher (by omega)⟩⟩⟩
    · obtain ⟨done, ending', objects, ends', is'⟩ := answered fell.comes
      exact ⟨body, done, s2, ending', defined, by omega, ends', .inr ⟨later.trans later2, objects ▸ held2, .inr ⟨rfl, is' ▸ fell⟩⟩⟩
  · rcases said with ⟨ending, stop, is, _⟩ | ⟨_, _, no, _⟩
    · exact ⟨body, done, s, ending, defined, by omega, stop.ends, .inl is⟩
    · cases no

/-- What a call from outside answers for these ways to end: a value that stands for the forms' value, an exception that
    carries the raised text, or a trap where the forms stop. -/
inductive Answered (heap : Heap functions) (s : store) (gives : Ty) : Language.Forms.Outcome → result → Prop where
  | value : Stands heap s gives value answer → Answered heap s gives (.value value) (.VALS answer)
  | raised : heap.raised s exception t → Answered heap s gives (.raised (.text t)) (.THROW_REF exception)
  | stopped : Answered heap s gives (.stopped why) .TRAP

/-- A call of a function from outside, by the specification's `invoke`, on words that stand for these values: whatever order
    its steps come in, a run that finishes answers as the forms say: with their value, with their raise, or with a trap where they stop;
    and the store's objects are what the forms leave. Of a run of 2^62 steps and more, over a century at a step a nanosecond,
    nothing is said, for a counted loop counts in a machine word; nor of one that counts to a limit below every word. -/
theorem compiled_right {result : result} (carries : Carries program functions m heap signatures) (known : signatures.functions key = some signature)
    (at_address : m.FUNCS[signature.place.toNat]? = some address) (ready : heap.ready s) {before : State} (objects : Held heap before.objects s) (arguments : StandAll heap s signature.takes values vs)
    (invoked : Invoke_ s address vs.reverse start) (run : Takes steps start stop) (short : steps < 2 ^ 62) (final : stop.2 = result_to_instrs result) :
    ∃ after ending, Language.Forms.Runs program before key values after ending ∧
      (ending ≠ .stuck Language.Forms.unsaid → Held heap after.objects stop.1.1 ∧ Answered heap stop.1.1 signature.gives ending result) := by
  have ends := ends_of_steps run final
  obtain ⟨_, _, _, _⟩ := invoked
  obtain ⟨body, state', s', ending, defined, fits, means, said | ⟨later, held, ⟨value, vs', is, stands, h⟩ | ⟨there, fell⟩⟩⟩ := calls_meet carries _ (by omega) (under := []) (rest := []) (state := before) known at_address ready objects arguments
    (values_within (given := [.REF_FUNC_ADDR address]) (rest := [.CALL_REF _]) (values_cons (by simp [instr_is_val]) values_nil) (values_within (stack := []) pushed_values ends))
  · exact ⟨_, _, Language.Forms.runs_of_ends defined fits means (by simp [said]), fun no => absurd said no⟩
  · obtain ⟨there, same⟩ := ends_done h
    refine ⟨_, .value value, is ▸ Language.Forms.runs_of_ends defined fits means (by simp [is]), fun _ => ⟨there ▸ held, ?_⟩⟩
    cases result with
    | VALS answer =>
      have same : vals_to_instrs answer.reverse = pushed vs' := Outcome.values.inj same
      rw [there, List.reverse_inj.mp ((List.map_inj_right fun _ _ => one_value).mp same)]
      exact .value stands
    | _ => simp [Language.Wasm.finished] at same
  · refine ⟨_, _, Language.Forms.runs_of_ends defined fits means fell.comes.ends, fun _ => ⟨there ▸ held, ?_⟩⟩
    rw [there]
    generalize Language.Forms.called ending = out at fell
    cases result with
    | TRAP => cases fell; exact .stopped
    | THROW_REF e => cases fell with | raised is => exact .raised is
    | _ => cases fell

rests_on compiled_right
end Language.Wasm
