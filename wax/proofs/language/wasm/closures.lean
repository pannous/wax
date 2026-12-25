/- Functions as values: the struct such a value is, made and called, and what an adapter and an inner function find in it. -/
import compiled
import records
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false
open Language.Forms (Value State)

variable {functions : Array funcinst} {heap : Heap functions}

/-- What stands beside a function's place in its value: a struct of what it keeps; where it keeps nothing nobody reads it. -/
def Keeps (heap : Heap functions) (s : Memory) (made : Closure) (held : List (String × Value)) (beside : val) : Prop :=
  match made.kept with
  | none => held = []
  | some place => ∃ type inner, ∃ vs : List val, heap.types place = some type ∧ beside = .ref (.REF_STRUCT_ADDR inner) ∧ s.STRUCTS[inner]? = some ⟨type, (vs.map .val).toArray⟩ ∧ held.map (·.1) = made.captured.map (·.1) ∧
      vs.length = made.captured.length ∧ ∀ (i : Nat) name type entry v, made.captured[i]? = some (name, type) → held[i]? = some entry → vs[i]? = some v → Stands heap s type entry.2 [v]

theorem Keeps.later (h : Keeps heap s made held beside) (known : heap.closures.lookup key = some made) (later : heap.Later s s') : Keeps heap s' made held beside := by
  unfold Keeps at h ⊢
  split at h
  · exact h
  · next kept =>
    obtain ⟨type, inner, vs, typed, is, there, names, size, stand⟩ := h
    exact ⟨type, inner, vs, typed, is, later.2.2.2.1 _ _ there ⟨_, Heap.kept_frozen known kept, typed⟩, names, size, fun i name type entry v a b c => (stand i name type entry v a b c).later later⟩

/-- A function's value, taken apart. -/
theorem Stands.of_function (h : Stands heap s (.function word) value [v]) : ∃ key made held address type beside, value = .function key held ∧ v = .ref (.REF_STRUCT_ADDR address) ∧ heap.closures.lookup key = some made ∧
    made.kind = word ∧ s.STRUCTS[address]? = some ⟨type, #[.val (number (.I32 (heap.base + UInt32.ofNat made.slot))), .val beside]⟩ ∧ Keeps heap s made held beside := by
  cases h with
  | @plain _ _ _ _ beside _ known none _ _ there => exact ⟨_, _, _, _, _, _, rfl, rfl, known, rfl, there, by simp [Keeps, none]⟩
  | closure known kept _ _ inner_typed there inside names size stand => exact ⟨_, _, _, _, _, _, rfl, rfl, known, rfl, there, by simp only [Keeps, kept]; exact ⟨_, _, _, inner_typed, rfl, inside, names, size, stand⟩⟩

/-- The variables a function's value keeps, read in turn. -/
theorem gathered_ends {pins : Pins} {state : State} {locals : Locals} (good : Good heap pins size slots state s locals) : ∀ {captured : List (String × Ty)} {code}, gathered slots captured = some code →
    ∃ (values : List Value) (vs : List val), (captured.map (·.1)).mapM state.read = some values ∧ values.length = captured.length ∧ vs.length = captured.length ∧
      (∀ stack, straight locals stack code = some (locals, vs.reverse ++ stack)) ∧
      ∀ (i : Nat) name type value v, captured[i]? = some (name, type) → values[i]? = some value → vs[i]? = some v → Stands heap s type value [v] := by
  intro captured
  induction captured with
  | nil => intro code h; cases h; exact ⟨[], [], rfl, rfl, rfl, fun _ => rfl, by simp⟩
  | cons first captured ih =>
    obtain ⟨name, type⟩ := first
    intro code h
    unfold gathered at h
    split at h
    · next place held code' there rest =>
      split at h <;> cases h
      next fits =>
      obtain ⟨value, v, read, at_, stands⟩ := good.holds _ _ _ there
      obtain ⟨values, vs, reads, count, size, runs, stand⟩ := ih rest
      refine ⟨value :: values, v :: vs, ?_, by simp [count], by simp [size], fun stack => ?_, fun i name' type' value' v' a b c => ?_⟩
      · have read : state.read name = some value := read
        simp [read, reads]
      · rw [straight_get at_, runs]; simp
      · cases i with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at a b c; obtain ⟨rfl, rfl⟩ := a; subst b c; exact stands.fitted fits.1
        | succ i => exact stand i name' type' value' v' (by simpa using a) (by simpa using b) (by simpa using c)
    · cases h

/-- A struct of these values, of a type whose structs nobody writes. -/
theorem closed_ends {s : Memory} {m : moduleinst} {stack vs : List val} (closed : heap.Closed m place size) (known : place ∈ heap.frozen) (ready : heap.ready s) (count : vs.length = size)
    (h : Within d (s, ⟨locals, m⟩) (pushed (vs ++ stack)) (.STRUCT_NEW place :: rest) after outcome) :
    ∃ (s' : Memory) (address : structaddr) (type : deftype), heap.types place = some type ∧ heap.Quiet s s' ∧ s'.STRUCTS[address]? = some ⟨type, (vs.reverse.map .val).toArray⟩ ∧
      Within d (s', ⟨locals, m⟩) (pushed (.ref (.REF_STRUCT_ADDR address) :: stack)) rest after outcome := by
  obtain ⟨type, fields, at_type, in_module, _, expands, few, plain⟩ := closed
  exact ⟨_, _, type, at_type, grown_quiet (new := ⟨type, (vs.reverse.map .val).toArray⟩) ready known at_type, by simp, struct_ends in_module expands plain (by rw [count, few]) h⟩

/-- A function's place in the table on the stack. -/
theorem table_place_ends {s : Memory} {m : moduleinst} {stack : List val} (serves : heap.Serves m places room) (known : places.base = some start) (ready : heap.ready s)
    (h : Within d (s, ⟨locals, m⟩) (pushed stack) (table_place start made ++ rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed (number (.I32 (heap.base + UInt32.ofNat made.slot)) :: stack)) rest after outcome := by
  obtain ⟨address, kept, at_address, at_kept, is⟩ := serves.base _ known s ready
  have h := global_ends at_address at_kept h
  rw [is] at h
  exact straight_ends (code := [.CONST (.I32 _), .BINOP (.inn .I32) (.int .ADD)]) (stack := number (.I32 heap.base) :: stack) (locals' := locals) rfl h

theorem null_ends {z : state} (h : Within d z stack (.REF_NULL type :: rest) after outcome) : Within d z (stack ++ [.REF_NULL_ADDR]) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  rw [List.append_nil] at shape
  subst shape
  exact values_within (given := [.REF_NULL_ADDR]) (values_cons (by simp [instr_is_val]) values_nil) h

/-- A call through the table: the function that stands there is called. -/
theorem indirect_ends {s : Memory} {m : moduleinst} {stack : List val} (serves : heap.Serves m places room) (known : places.table[slot]? = some x) (at_address : m.FUNCS[x.toNat]? = some address) (found : functions[address]? = some callee)
    (typed : m.TYPES[place.toNat]? = some callee.TYPE) (valid : Deftype_ok {} callee.TYPE) (ready : heap.ready s)
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 (heap.base + UInt32.ofNat slot)) :: stack)) (.CALL_INDIRECT 0 (.ofIdx place) :: rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed stack ++ [.REF_FUNC_ADDR address]) (.CALL_REF (syntypeuse.ofIdx place).val :: rest) after outcome := by
  obtain ⟨at_table, table, address', in_module, is_table, at_address', there⟩ := serves.tabled _ _ known s ready
  cases at_address.symm.trans at_address'
  obtain ⟨under, held, between, given, shape, ⟨rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  rw [List.append_nil] at shape
  subst shape
  obtain ⟨under, held, between, given, shape, ⟨n, table', rfl, rfl, is_table', ends⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  have : table_z ((s : store), (⟨locals, m⟩ : frame)) 0 = some table := by simp [table_z, in_module, is_table]
  cases this.symm.trans is_table'
  have index : (numval.I32 (heap.base + UInt32.ofNat slot)).toBits.toNat = (heap.base + UInt32.ofNat slot).toNat := by
    have := (heap.base + UInt32.ofNat slot).toNat_lt
    simp only [numval.toBits, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [index] at ends
  rcases ends with ⟨no, _⟩ | ⟨r, is, rfl⟩
  · exact absurd (Array.getElem?_eq_some_iff.mp there).1 (Nat.not_lt.mpr no)
  · cases there.symm.trans is
    have h := truths (v := .ref (.REF_FUNC_ADDR address)) (by simpa using h)
    have h := cast_keeps typed valid rfl (.func_ (by rw [heap.functions_kept ready, found]; rfl)) h
    rwa [pushed_cons] at h

/-- The names of what a function keeps, each in a local of its own. -/
def kept_slots (captured : List (String × Ty)) (places : List localidx) : Slots := List.zipWith (fun entry place => (.own entry.1, place, entry.2)) captured places
/-- An inner function's beginning: what it keeps, taken from the struct it is given into its locals. -/
def retrieved (inner : typeidx) : Nat → List localidx → List instr
  | _, [] => []
  | i, place :: places => .LOCAL_GET 0 :: .STRUCT_GET none inner (UInt32.ofNat i) :: .LOCAL_SET place :: retrieved inner (i + 1) places

theorem retrieved_ends {s : Memory} {m : moduleinst} {stack : List val} (there : s.STRUCTS[address]? = some ⟨type, fields⟩) : ∀ {places : List localidx} {vs : List val} {i : Nat} {locals : Locals}, vs.length = places.length → i + places.length < 2 ^ 32 →
    (∀ (j : Nat) v, vs[j]? = some v → fields[i + j]? = some (.val v)) → places.Nodup → (∀ place ∈ places, place ≠ 0 ∧ place.toNat < locals.size) → At locals 0 (.ref (.REF_STRUCT_ADDR address)) →
    Within d (s, ⟨locals, m⟩) (pushed stack) (retrieved inner i places ++ rest) after outcome →
    ∃ locals' : Locals, locals'.size = locals.size ∧ (∀ (j : Nat) place v, places[j]? = some place → vs[j]? = some v → At locals' place v) ∧ (∀ x v, x ∉ places → At locals x v → At locals' x v) ∧
      Within d (s, ⟨locals', m⟩) (pushed stack) rest after outcome := by
  intro places
  induction places with
  | nil => intro vs i locals _ _ _ _ _ _ h; exact ⟨locals, rfl, by simp, fun _ _ _ h => h, h⟩
  | cons place places ih =>
    intro vs i locals size few holds apart inside env h
    cases vs with | nil => simp at size | cons v vs =>
    simp only [List.length_cons] at size few
    obtain ⟨fresh, apart⟩ := List.nodup_cons.mp apart
    obtain ⟨other, within⟩ := inside place List.mem_cons_self
    have h := straight_ends (code := [.LOCAL_GET 0]) (stack' := .ref (.REF_STRUCT_ADDR address) :: stack) (locals' := locals) (by rw [straight_get env]; rfl) h
    have h := get_ends (v := v) there (by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; simpa using holds 0 v rfl) h
    have h := straight_ends (code := [.LOCAL_SET place]) (stack' := stack) (locals' := locals.set! place.toNat (some v)) (by rw [straight_set within]; rfl) h
    obtain ⟨locals', same, taken, kept, h⟩ := ih (vs := vs) (i := i + 1) (by omega) (by omega) (fun j w is => by have := holds (j + 1) w (by simpa using is); rw [← this]; congr 1; omega) apart
      (fun p member => by rw [size_set]; exact inside p (List.mem_cons_of_mem _ member)) (at_other (Ne.symm other) env) h
    refine ⟨locals', by rw [same, size_set], fun j p w is value => ?_, fun x w no at_ => ?_, h⟩
    · cases j with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at is value; subst is value; exact kept _ _ fresh (at_same within)
      | succ j => exact taken j p w (by simpa using is) (by simpa using value)
    · simp only [List.mem_cons, not_or] at no
      exact kept x w no.2 (at_other no.1 at_)

/-- What these locals hold for the names a function keeps. -/
theorem kept_holds {s : Memory} {locals : Locals} : ∀ {captured : List (String × Ty)} {places : List localidx} {held : List (String × Value)} {vs : List val}, held.map (·.1) = captured.map (·.1) → places.length = captured.length → vs.length = captured.length →
    (∀ (j : Nat) place v, places[j]? = some place → vs[j]? = some v → At locals place v) →
    (∀ (i : Nat) name type entry v, captured[i]? = some (name, type) → held[i]? = some entry → vs[i]? = some v → Stands heap s type entry.2 [v]) →
    ∀ key, ((kept_slots captured places).lookup key = none → ∀ name, key = .own name → held.lookup name = none) ∧
      ∀ place type, (kept_slots captured places).lookup key = some (place, type) → ∃ name value v, key = .own name ∧ held.lookup name = some value ∧ At locals place v ∧ Stands heap s type value [v] := by
  intro captured
  induction captured with
  | nil => intro places held vs names _ _ _ _ key; simp at names; subst names; simp [kept_slots]
  | cons first captured ih =>
    obtain ⟨name, type⟩ := first
    intro places held vs names count size at_ stand key
    cases places with | nil => simp at count | cons place places =>
    cases vs with | nil => simp at size | cons v vs =>
    cases held with | nil => simp at names | cons entry held =>
    obtain ⟨name', value⟩ := entry
    simp only [List.map_cons, List.cons.injEq] at names
    obtain ⟨rfl, names⟩ := names
    simp only [List.length_cons, Nat.add_right_cancel_iff] at count size
    have more := ih names count size (fun j p w a b => at_ (j + 1) p w (by simpa using a) (by simpa using b)) (fun i n t e w a b c => stand (i + 1) n t e w (by simpa using a) (by simpa using b) (by simpa using c)) key
    show (List.lookup key ((.own name', place, type) :: kept_slots captured places) = none → _) ∧ ∀ p t, List.lookup key ((.own name', place, type) :: kept_slots captured places) = some (p, t) → _
    by_cases same : key = .own name'
    · subst same
      simp only [List.lookup_cons, beq_self_eq_true, reduceCtorEq, false_implies, true_and, Option.some.injEq, Prod.mk.injEq]
      rintro _ _ ⟨rfl, rfl⟩
      exact ⟨name', value, v, rfl, by simp, at_ 0 _ _ rfl rfl, stand 0 name' type (name', value) v rfl rfl rfl⟩
    · have no : (key == .own name') = false := by simpa using same
      simp only [List.lookup_cons, no]
      refine ⟨fun none n is => ?_, fun p t is => ?_⟩
      · subst is
        have : (n == name') = false := by simpa using fun e => same (by rw [e])
        rw [this]; exact more.1 none n rfl
      · obtain ⟨n, value, w, rfl, a, b, c⟩ := more.2 p t is
        have : (n == name') = false := by simpa using fun e => same (by rw [e])
        exact ⟨n, value, w, rfl, by rw [this]; exact a, b, c⟩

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
    rw [List.length_cons, passed, straight_get (value := v) (by simpa using there 0 v rfl), ih fun j w is => by have := there (j + 1) w (by simpa using is); rw [Nat.add_assoc, Nat.add_comm 1]; exact this]
    simp
end Language.Wasm
