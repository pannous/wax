/- Both halves of a loaded module, the program and the runtime that keeps its big ints, over the one store its start leaves: that they are
   apart, and that each finds there what its functions ask for, as equations a kernel computes. -/
import started
import runtime
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false

/-! ### Types that differ -/

/-- How many types its group has, and which of them it is. -/
def spot : deftype → Nat × Nat | ._DEF (.REC group) place => (group.length, place)
/-- What of a type's fields is looked at to tell it from another, with what is looked at of the types they refer to. -/
def field_mark (of : typeuse → List Nat) : fieldtype → List Nat
  | .mk writes (.valtype (.reftype (.REF null held))) => (if writes.isSome then 1 else 0) :: (if null.isSome then 3 else 2) :: match held with
    | .typeuse type => of type
    | _ => []
  | .mk writes (.valtype (.numtype (.inn .I32))) => [if writes.isSome then 1 else 0, 4]
  | .mk writes _ => [if writes.isSome then 1 else 0, 5]
def sub_mark (of : typeuse → List Nat) : subtype → List Nat
  | .SUB final supers (.STRUCT fields) => (if final.isSome then 1 else 0) :: supers.length :: fields.flatMap (field_mark of)
  | _ => []
/-- What of a type is looked at, to a depth of types its fields refer to. -/
def mark : Nat → deftype → List Nat
  | 0, _ => []
  | depth + 1, type => (spot type).1 :: (spot type).2 :: match unrolldt type with
    | some written => sub_mark (fun | .deftype type => mark depth type | _ => []) written
    | none => []
/-- The types of a half's objects and texts are none of the types whose structs nobody writes. -/
def separated (types : Array deftype) (places : Places) : Bool :=
  (places.classes.map (·.2.place) ++ places.lists.map (·.2.place) ++ places.spelling.toList.map (·.place)).all fun place => (frozenOf places.cases places.closing places.closures places.boxes).all fun other =>
    match types[place.toNat]?, types[other.toNat]? with
    | some one, some two => mark 2 one != mark 2 two
    | _, _ => true
theorem holder_in {classes : List (String × Class)} {lists : List (Ty × Listing)} (is : holder classes lists object = some place) : place ∈ classes.map (·.2.place) ++ lists.map (·.2.place) := by
  unfold holder at is
  split at is <;> try cases is
  all_goals
    obtain ⟨one, known, rfl⟩ := Option.map_eq_some_iff.mp is
    simp only [List.mem_append, List.mem_map]
  · exact .inl ⟨_, lookup_mem known, rfl⟩
  · exact .inr ⟨_, lookup_mem known, rfl⟩
theorem separate_of {m : moduleinst} {places : Places} (check : separated m.TYPES places = true) {place other : typeidx} {type : deftype} (is : Changing places.classes places.lists places.spelling place)
    (typed : m.TYPES[place.toNat]? = some type) (member : other ∈ frozenOf places.cases places.closing places.closures places.boxes) : m.TYPES[other.toNat]? ≠ some type := by
  intro same
  have inside : place ∈ places.classes.map (·.2.place) ++ places.lists.map (·.2.place) ++ places.spelling.toList.map (·.place) := by
    rcases is with ⟨_, is⟩ | ⟨made, known, rfl⟩
    · exact List.mem_append_left _ (holder_in is)
    · exact List.mem_append_right _ (by simp [known])
  have differ := List.all_eq_true.mp (List.all_eq_true.mp check _ inside) _ member
  simp [typed, same] at differ

/-! ### Two halves of one store -/

/-- The module's memory is there, a whole number of pages. -/
def memory_there (s : store) (m : moduleinst) : Bool := match (m.MEMS[0]?).bind (s.MEMS[·]?) with
  | some kept => decide (kept.TYPE.at_ = .I32) && decide (kept.BYTES.size % Language.Host.page = 0) && decide (kept.BYTES.size / Language.Host.page ≤ 65536)
  | none => false
/-- What a program shares with its host when it begins: the module's memory, and nothing seen yet. -/
def first_world (s : store) (m : moduleinst) : Language.Host.World where
  memory := (((m.MEMS[0]?).bind (s.MEMS[·]?)).map (·.BYTES.data.toList)).getD []
  seen := []
  answers n := Hosted.answers (s.DATAS.size + n)
theorem first_outside {s : store} {m : moduleinst} (there : memory_there s m = true) : Outside ((m.MEMS[0]?).getD 0) s.DATAS s (first_world s m) := by
  unfold memory_there at there
  split at there <;> try cases there
  next kept is =>
  obtain ⟨address, at_, found⟩ := Option.bind_eq_some_iff.mp is
  simp only [Bool.and_eq_true, decide_eq_true_eq] at there
  refine ⟨⟨kept, kept.BYTES.size / Language.Host.page, by rw [at_]; exact found, by simp [first_world, is], there.1.1, ?_, there.2⟩, by simp [first_world], rfl⟩
  have := Nat.div_add_mod kept.BYTES.size Language.Host.page
  rw [there.1.2, Nat.add_zero, Nat.mul_comm] at this; exact this.symm

theorem memory_at {s : store} {m : moduleinst} (there : memory_there s m = true) : m.MEMS[0]? = some ((m.MEMS[0]?).getD 0) := by
  unfold memory_there at there
  split at there <;> try cases there
  next kept is =>
  obtain ⟨address, at_, _⟩ := Option.bind_eq_some_iff.mp is
  rw [at_]; rfl

/-- What the start of a module leaves for the two halves of its program. -/
structure Begins (s : store) (m : moduleinst) (program runtime : Places) : Prop where
  separate : separated m.TYPES program = true
  globals : distinct ((program.globals ++ runtime.globals).map (Layout.address m)) = true
  there : (program.globals ++ runtime.globals).all (fun x => (value_at s m x).isSome) = true
  started : (program.started ++ runtime.started).all (fun x => !(marked ((program.globals ++ runtime.globals).map (Layout.address m))).testBit (Layout.address m x)) = true
  same : runtime.spelling = program.spelling ∧ runtime.cases = program.cases ∧ runtime.classes = program.classes ∧ runtime.lists = program.lists ∧ runtime.closing = program.closing ∧ runtime.boxes = program.boxes
  known : (frozenOf program.cases program.closing runtime.closures program.boxes).all (frozenOf program.cases program.closing program.closures program.boxes).contains = true
  memory : memory_there s m = true
  one : Began s m program
  two : Began s m runtime

/-- A store before its program has made anything. -/
def _root_.Wasm.store.fresh (s : store) : Memory := { s with placed := [], arrays := [], others := [], otherArrays := [], ints := [] }

namespace Begins
variable {s : store} {m : moduleinst} {program runtime : Places} (begins : Begins s m program runtime)
include begins
theorem nodups : ((program.globals.map (Layout.address m)).Nodup ∧ (runtime.globals.map (Layout.address m)).Nodup) ∧ ∀ a ∈ program.globals.map (Layout.address m), a ∉ runtime.globals.map (Layout.address m) := by
  have := distinct_is begins.globals
  rw [List.map_append, List.nodup_append] at this
  exact ⟨⟨this.1, this.2.1⟩, fun a one two => this.2.2 a one a two rfl⟩
def layout : Layout := Layout.of m program 0 s.DATAS (separate_of begins.separate)
def mine : begins.layout.Side := .of begins.layout m program (fun _ is => is) begins.nodups.1.1
def other : begins.layout.Side := .of begins.layout m runtime (fun _ is => List.contains_iff_mem.mp (List.all_eq_true.mp begins.known _ is)) begins.nodups.1.2
theorem apart (address : globaladdr) (one : begins.mine.has address) : ¬ begins.other.has address := fun two => begins.nodups.2 _ (Layout.Side.of_has one) (Layout.Side.of_has two)
theorem there_at (member : x ∈ program.globals ++ runtime.globals) : ∃ address kept, m.GLOBALS[x.toNat]? = some address ∧ s.GLOBALS[address]? = some kept ∧ Layout.address m x = address := by
  obtain ⟨v, is⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp begins.there x member)
  obtain ⟨address, kept, a, b, _, c⟩ := value_at_is is
  exact ⟨address, kept, a, b, c⟩
theorem inside (member : x ∈ program.globals ++ runtime.globals) : x.toNat < m.GLOBALS.size := let ⟨_, _, is, _⟩ := begins.there_at member; (Array.getElem?_eq_some_iff.mp is).1
theorem started_apart (member : x ∈ program.started ++ runtime.started) : ¬ begins.mine.has (Layout.address m x) ∧ ¬ begins.other.has (Layout.address m x) := by
  have none_ := List.all_eq_true.mp begins.started x member
  simp only [Bool.not_eq_true', marked_is, decide_eq_false_iff_not, List.map_append, List.mem_append, not_or] at none_
  exact ⟨fun h => none_.1 (Layout.Side.of_has h), fun h => none_.2 (Layout.Side.of_has h)⟩

variable {functions : Array funcinst} {sources : List subtype}
/-- The program's half finds what it asks for. -/
theorem half (outward : Layout.Outward functions m program) (numbers : begins.layout.Numbers begins.mine begins.other functions s.fresh) (loaded : Loaded sources m.TYPES.toList) (shapes : shapes_written sources program = true)
    (raising : ∀ place, program.raise = some place → Layout.Raising functions m s place) (catching : Layout.Catching m program) (refusing : Layout.Refusing program) (joining : Layout.Joined functions m program)
    (telling : ∀ place, program.tells = some place → Telling functions m program place) : begins.layout.Half numbers m program where
  named := Layout.named _ numbers (fun _ is => begins.inside (List.mem_append_left _ is)) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  shaped := Layout.shaped numbers (Layout.named _ numbers (fun _ is => begins.inside (List.mem_append_left _ is)) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl loaded shapes
  starts := Layout.started numbers (Layout.named _ numbers (fun _ is => begins.inside (List.mem_append_left _ is)) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl loaded shapes rfl (memory_at begins.memory) outward begins.one ⟨rfl, rfl⟩
    fun _ is => begins.started_apart (List.mem_append_left _ is)
  tag := rfl
  raising := raising
  catching := catching
  refusing := refusing
  joining := joining
  telling := telling
/-- And the runtime's half. -/
theorem other_half (outward : Layout.Outward functions m runtime) (numbers : begins.layout.Numbers begins.other begins.mine functions s.fresh.turned) (loaded : Loaded sources m.TYPES.toList) (shapes : shapes_written sources runtime = true)
    (raising : ∀ place, runtime.raise = some place → Layout.Raising functions m s place) (catching : Layout.Catching m runtime) (refusing : Layout.Refusing runtime) (joining : Layout.Joined functions m runtime)
    (telling : ∀ place, runtime.tells = some place → Telling functions m runtime place) : begins.layout.Half numbers m runtime where
  named := Layout.named _ numbers (fun _ is => begins.inside (List.mem_append_right _ is)) begins.same
  shaped := Layout.shaped numbers (Layout.named _ numbers (fun _ is => begins.inside (List.mem_append_right _ is)) begins.same) rfl loaded shapes
  starts := Layout.started numbers (Layout.named _ numbers (fun _ is => begins.inside (List.mem_append_right _ is)) begins.same) rfl loaded shapes rfl (memory_at begins.memory) outward begins.two ⟨rfl, rfl⟩
    fun _ is => (begins.started_apart (List.mem_append_right _ is)).symm
  tag := rfl
  raising := raising
  catching := catching
  refusing := refusing
  joining := joining
  telling := telling

/-- The start leaves the store in order. -/
theorem in_order : begins.layout.InOrder begins.mine begins.other s.FUNCS s.fresh s.fresh where
  functions := rfl
  since := ⟨rfl, ⟨#[], Array.append_empty.symm⟩, rfl, fun _ _ _ => rfl, fun _ _ h => h, fun _ _ h _ => h, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
  there address own := by
    have member : address ∈ (program.globals ++ runtime.globals).map (Layout.address m) := by
      rw [List.map_append]; exact List.mem_append.mpr (own.imp Layout.Side.of_has Layout.Side.of_has)
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨_, kept, _, there, rfl⟩ := begins.there_at inside
    exact ⟨kept, there⟩
  placed _ is := by cases is
  apart := .nil
  arrays _ is := by cases is
  arrays_apart _ is := by cases is
end Begins

/-- A flag the start leaves is off. -/
theorem Began.off (began : Began s m places) (member : x ∈ places.flags) : ∃ kept, s.GLOBALS[Layout.address m x]? = some kept ∧ kept.VALUE = number (.I32 0) := by
  obtain ⟨address, kept, _, there, is, rfl⟩ := value_at_is (List.map_inj_left.mp began.flags x member)
  exact ⟨kept, there, is⟩
/-- No constant is there yet. -/
theorem Began.kept {layout : Layout} {known apart} (began : Began s m places) (there : ∀ x ∈ places.globals, ∃ kept, s.GLOBALS[Layout.address m x]? = some kept) {now : Memory} (same : ∀ x ∈ places.globals, now.GLOBALS[Layout.address m x]? = s.GLOBALS[Layout.address m x]?) :
    (Layout.Side.of layout m places known apart).Kept holds now := by
  intro c member
  obtain ⟨one, inside, rfl⟩ := List.mem_map.mp member
  obtain ⟨two, there', off⟩ := began.off (x := one.filled) (by simp only [Places.flags, List.mem_append, List.mem_map]; exact .inl ⟨one, inside, rfl⟩)
  have own {x} (is : x ∈ [one.held, one.filled]) : x ∈ places.globals := List.mem_append_left _ (List.mem_flatMap.mpr ⟨one, inside, is⟩)
  obtain ⟨kept, there⟩ := there one.held (own (by simp))
  exact ⟨kept, two, 0, (same _ (own (by simp))).trans there, (same _ (own (by simp))).trans there', off, fun yes => absurd rfl yes⟩
/-- A program that has made nothing and set nothing stands in the store. -/
theorem Began.held {layout : Layout} {known apart} {mine : layout.Side} {functions : Array funcinst} {first now : Memory} (began : Began s m places) (numbers : layout.Numbers (Layout.Side.of layout m places known apart) mine functions first)
    (same : ∀ x ∈ places.globals, now.GLOBALS[Layout.address m x]? = s.GLOBALS[Layout.address m x]?) (nothing : now.placed = []) (outside : layout.outside now world) : Held (layout.heap numbers) [] [] world now where
  outside := outside
  size := by rw [nothing]; rfl
  shaped _ _ _ is := by cases is
  apart one _ _ _ _ _ _ _ _ is := by rw [nothing] at is; cases is
  shared key shared known := by
    refine ⟨(fun _ is => nomatch is), fun address is => ?_⟩
    obtain ⟨entry, inside, same_⟩ := List.mem_map.mp (lookup_mem known)
    cases same_
    obtain ⟨x, filled, rfl⟩ := Option.map_eq_some_iff.mp is
    obtain ⟨kept, there, off⟩ := began.off (x := x) (by simp only [Places.flags, List.mem_append, List.mem_filterMap]; exact .inr ⟨entry, inside, filled⟩)
    exact ⟨kept, (same x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨entry, inside, by simp [filled]⟩))).trans there, off⟩

/-- The function type written at this place is there, in the module's types. -/
theorem function_there_ {sources : List subtype} {m : moduleinst} (loaded : Loaded sources m.TYPES.toList) (check : function_written sources x takes gives = true) :
    ∃ type a b, m.TYPES[x.toNat]? = some type ∧ expanddt type = some (.FUNC a b) ∧ b.length = gives ∧ a.length = takes := by
  have := check
  unfold function_written function_type at this
  split at this <;> try cases this
  next written =>
  obtain ⟨type, known, _⟩ := loaded.each _ _ written
  have known : m.TYPES[x.toNat]? = some type := by simpa using known
  exact ⟨type, _, _, known, (function_is loaded check known).choose_spec.choose_spec⟩
/-- A function written so raises the text it is given. -/
theorem raising_from {s s' : store} {module : module_} {m : moduleinst} {eas : List externaddr} (is : leaves s module eas = some (s', m)) (types : types_right module.types = true) {x : funcidx} {place q : typeidx} {thrown : tagidx}
    (own : (funcsxa eas).length ≤ x.toNat) (written : module.funcs[x.toNat - (funcsxa eas).length]? = some ⟨place, [], [.LOCAL_GET 0, .LOCAL_GET 0, .THROW thrown]⟩)
    (takes : function_written (written_types module.types) place 1 gives = true) (tag : (tag_z (s', ⟨#[], m⟩) thrown).bind (as_deftype ·.TYPE) = m.TYPES[q.toNat]?)
    (tagged : function_written (written_types module.types) q 2 0 = true) (by_first : thrown = 0 := by rfl) : Layout.Raising s'.FUNCS m s' x := by
  subst by_first
  obtain ⟨address, type, at_address, found, known⟩ := left_function is own written
  obtain ⟨one, _, expands, _, length⟩ := function_is (leaves_typed is types) takes known
  obtain ⟨tag_type, two, none_, tag_known, tag_expands, no_results, both⟩ := function_there_ (leaves_typed is types) tagged
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp length
  obtain ⟨b, c, rfl⟩ : ∃ b c, two = [b, c] := by
    match two, both with
    | [b, c], _ => exact ⟨b, c, rfl⟩
  cases List.length_eq_zero_iff.mp no_results
  rw [tag_known] at tag
  obtain ⟨tag, at_tag, is_type⟩ := Option.bind_eq_some_iff.mp tag
  obtain ⟨own_tag, at_own, _⟩ := Option.bind_eq_some_iff.mp (show (m.TAGS[(0 : tagidx).toNat]?).bind (s'.TAGS[·]?) = some tag from at_tag)
  exact ⟨address, _, a, _, place, 0, tag, tag_type, b, c, at_address, found, rfl, expands, rfl, at_tag, is_type, tag_expands, at_own.trans (by simp [Layout.first_tag, show m.TAGS[0]? = some own_tag from at_own])⟩
rests_on raising_from
/-- A module that catches by its first tag, in blocks of a type written so, catches what is raised. -/
theorem catching_from {s s' : store} {module : module_} {m : moduleinst} {eas : List externaddr} {places : Places} (is : leaves s module eas = some (s', m)) (types : types_right module.types = true)
    (check : (match places.catching with | some (x, place) => x == 0 && (m.TAGS[0]?).isSome && function_written (written_types module.types) place 0 2 | none => true) = true) : Layout.Catching m places := by
  intro x place known
  simp only [known, Bool.and_eq_true, beq_iff_eq] at check
  obtain ⟨⟨rfl, there⟩, written⟩ := check
  obtain ⟨own, at_own⟩ := Option.isSome_iff_exists.mp there
  obtain ⟨type, takes, gives, at_type, expands, two, none_⟩ := function_there_ (leaves_typed is types) written
  cases List.length_eq_zero_iff.mp none_
  obtain ⟨a, b, rfl⟩ : ∃ a b, gives = [a, b] := by
    match gives, two with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  exact ⟨by simp [Layout.first_tag, at_own], type, a, b, at_type, expands⟩
/-- A function of the module is there with the code written for it. -/
theorem coded_from {s s' : store} {module : module_} {m : moduleinst} {eas : List externaddr} (is : leaves s module eas = some (s', m)) (types : types_right module.types = true) {x : funcidx} {place : typeidx} {declared : List local_} {code : List instr}
    (own : (funcsxa eas).length ≤ x.toNat) (written : module.funcs[x.toNat - (funcsxa eas).length]? = some ⟨place, declared, code⟩)
    (takes : function_written (written_types module.types) place taken given = true) : Coded s'.FUNCS m x taken given declared.length code := by
  obtain ⟨address, type, at_address, found, known⟩ := left_function is own written
  obtain ⟨takes, gives, expands, b, a⟩ := function_is (leaves_typed is types) takes known
  exact ⟨address, _, takes, gives, place, declared, at_address, found, rfl, expands, a, b, rfl, rfl⟩
rests_on coded_from
/-- A function written so compares two texts, where the code past its first line reads as the wax there. -/
def compared (signatures : Module) (declared : List local_) (code : List instr) : Bool :=
  match reads signatures [] (2 + declared.length) .truth 1000 true [] (entered 0 [Layout.firstText, Layout.secondText] [.text, .text]) [Kernel.Runtime.comparing] code with
  | some ([type], _, []) => decide (Ty.truth.or_never type.plain)
  | _ => false
theorem compares_from {s s' : store} {module : module_} {m : moduleinst} {eas : List externaddr} {signatures : Module} (is : leaves s module eas = some (s', m)) (types : types_right module.types = true) {x : funcidx} {place : typeidx} {declared : List local_} {code : List instr}
    (own : (funcsxa eas).length ≤ x.toNat) (written : module.funcs[x.toNat - (funcsxa eas).length]? = some ⟨place, declared, oneText ++ code⟩)
    (takes : function_written (written_types module.types) place 2 1 = true) (check : compared signatures declared code = true) : Layout.Compares s'.FUNCS m signatures x := by
  obtain ⟨address, type, at_address, found, known⟩ := left_function is own written
  obtain ⟨takes, gives, expands, b, a⟩ := function_is (leaves_typed is types) takes known
  unfold compared at check
  split at check <;> try cases check
  next ended after read =>
  obtain ⟨_, same, compiled⟩ := reads_compiled _ read
  rw [List.append_nil] at same; subst same
  exact ⟨address, _, takes, gives, _, _, _, _, after, at_address, found, rfl, expands, a, b, rfl, of_decide_eq_true check, .widened _ Ty.fits_plain compiled⟩
rests_on compares_from
rests_on Began.held

/-- Once the runtime has its variables and keeps no big int yet, the program's half is ready, with nothing made. -/
theorem Begins.numbered {s : store} {m : moduleinst} {program runtime : Places} (begins : Begins s m program runtime) {kept : List Int} {state : Language.Forms.State} {now : Memory}
    (ready : (begins.layout.heap (Layout.runtime_from (mine := begins.mine) (other := begins.other) (functions := s.FUNCS) (first := s.fresh) s.fresh)).ready now)
    (held : Held (begins.layout.heap (Layout.runtime_from (mine := begins.mine) (other := begins.other) (functions := s.FUNCS) (first := s.fresh) s.fresh)) state.objects state.globals state.world now) (numbering : Kernel.Runtime.Numbering state []) :
    (begins.layout.heap (Layout.machine (functions := s.FUNCS) (first := s.fresh) kept begins.apart)).ready now.turned ∧
      Held (begins.layout.heap (Layout.machine (functions := s.FUNCS) (first := s.fresh) kept begins.apart)) [] [] state.world now.turned := by
  obtain ⟨order, keeps, spares⟩ := ready
  have same : ∀ x ∈ program.globals, now.turned.GLOBALS[Layout.address m x]? = s.GLOBALS[Layout.address m x]? := fun x member =>
    spares.globals _ fun own => begins.nodups.2 _ (List.mem_map_of_mem member) (Layout.Side.of_has own)
  have there : ∀ x ∈ program.globals, ∃ kept, s.GLOBALS[Layout.address m x]? = some kept := fun x member => by
    obtain ⟨_, kept, _, there, rfl⟩ := begins.there_at (List.mem_append_left _ member); exact ⟨kept, there⟩
  have none_ : now.ints = [] := spares.ints
  have whole : Held (begins.layout.heap (Layout.runtime (mine := begins.mine) (other := begins.other) (functions := s.FUNCS) (first := s.fresh))) state.objects state.globals state.world now := by
    refine Layout.held_alike (one := Layout.runtime_from (mine := begins.mine) (other := begins.other) (functions := s.FUNCS) (first := s.fresh) s.fresh) ?_ held
    rfl
  refine ⟨⟨order.turned, begins.one.kept there same, state, ⟨order, keeps, trivial⟩, whole, ?_, ?_⟩, begins.one.held _ same spares.others (held.outside.as rfl rfl)⟩
  · show Kernel.Runtime.Numbering state now.ints; rw [none_]; exact numbering
  · show ∀ n ∈ now.ints, n ∈ kept; rw [none_]; exact fun _ is => nomatch is

section
open Language.Forms
variable {program : Program} {functions : Array funcinst} {m : moduleinst} {heap : Heap functions} {signatures : Module}
theorem gives_from {depth : Nat} {forms : List Form} {state after : State} {values : List Value} (h : runAll (run program depth) state forms = (after, .inl values)) (more : Nat) :
    runAll (run program (depth + more)) state forms = (after, .inl values) := by
  rw [runAll_deeper (run program depth) (run program (depth + more)) (fun s f d => run_from program depth more s f d) forms state (by rw [h]; simp), h]
/-- Forms that give values do not stop. -/
theorem gives_alone {forms : List Form} {state done after : State} {values : List Value} (gave : Give program state forms done values) (stops : Stops program state forms after ending) : False := by
  obtain ⟨a, gave⟩ := gave; obtain ⟨ended, b, stops⟩ := stops
  have one := gives_from gave b
  have two := stops_from stops ended a
  rw [Nat.add_comm] at two
  cases one.symm.trans two
theorem gives_same {forms : List Form} {state done done' : State} {values values' : List Value} (gave : Give program state forms done values) (gave' : Give program state forms done' values') : done = done' ∧ values = values' := by
  obtain ⟨a, gave⟩ := gave; obtain ⟨b, gave'⟩ := gave'
  have one := gives_from gave b
  have two := gives_from gave' a
  rw [Nat.add_comm] at two
  cases one.symm.trans two; exact ⟨rfl, rfl⟩

/-- Where forms give values, a function's run through their code goes on after it, in a store that stands for what they left. -/
theorem first_meets {forms : List Form} {types : List Ty} {code more : List instr} {slots after : Slots} {pins : Pins} {state done : State} {values : List Value} {s : Memory} {locals : Locals} {height : Nat} {between final : _root_.Wasm.state} {inside outcome : Outcome} {own : frame} {under rest : List instr}
    (carries : Carries program functions m heap signatures) (short : height ≤ 2 ^ 62)
    (compiled : Compiled signatures size gives false [] slots forms types code after) (gave : Give program state forms done values) (ready : heap.ready s) (start : Good heap pins size slots state s locals)
    (ends : Within height (s, ⟨locals, m⟩) [] (code ++ more) between inside)
    (called : ∀ type below vs address' callee' takes' gives', inside = .tail type (below ++ pushed vs ++ [.REF_FUNC_ADDR address']) → between.1.FUNCS[address']? = some callee' →
      expanddt callee'.TYPE = some (.FUNC takes' gives') → vs.length = takes'.length → Within height (between.1, own) (under ++ pushed vs ++ [.REF_FUNC_ADDR address']) (.CALL_REF type :: rest) final outcome) :
    ∃ (s' : Memory) (locals' : Locals) (vs : List val), heap.Later s s' ∧ Good heap pins size after done s' locals' ∧ StandAll heap s' types values vs ∧ Within height (s', ⟨locals', m⟩) (pushed vs) more between inside := by
  have calls : ∀ e ≤ height, CallsMeet program heap m signatures e := fun e low => (calls_meet carries e (Nat.le_trans low short)).1
  have applies : ∀ e ≤ height, AppliesMeet program heap m signatures e := fun e low => (calls_meet carries e (Nat.le_trans low short)).2
  rcases compiled_meets carries short calls applies compiled (stack := []) (Nat.le_refl _) ready start ends with
    ⟨state', s', locals', values', vs', give, stand', later, good, go⟩ | ⟨_, _, _, _, stop, _⟩ |
    (⟨_, state', s', at_final, key', signature', address', values', vs', kind, below, known', same_type, at_address', stand', held', later, same, go⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, said⟩) | ⟨done, said⟩
  · obtain ⟨rfl, rfl⟩ := gives_same gave give
    exact ⟨s', locals', vs', later, good, stand', by simpa using go⟩
  · exact (gives_alone gave stop).elim
  · obtain ⟨address'', callee', takes', _, at_address'', found', type', count', some_values'⟩ := carries.signed known'
    cases at_address'.symm.trans at_address''
    have next := called _ _ _ _ _ _ _ same (by rw [at_final, heap.functions_kept later.1]; exact found') type' (by rw [(stand'.length some_values').1, count'])
    rw [show between = (between.1, between.2) from rfl, at_final] at next
    obtain ⟨body', _, defined', fits, state2, s2, ending, ends, comes⟩ := calls height (Nat.le_refl _) known' at_address' later.1 held' stand' next
    have coming : Language.Forms.Comes (Language.Forms.called ending) := by
      rcases comes with said | ⟨_, _, ⟨_, _, is, _⟩ | ⟨_, fell⟩⟩
      · exact said ▸ .unsaid rfl
      · exact is ▸ .value
      · exact fell.comes
    obtain ⟨_, _, ⟨_, stop, _⟩ | ⟨no, _⟩⟩ := go _ _ _ _ _ defined' fits ends rfl coming
    · exact (gives_alone gave stop).elim
    · cases no
  all_goals
    rcases said with ⟨_, stop, _⟩ | ⟨no, _⟩
    · exact (gives_alone gave stop).elim
    · cases no
rests_on first_meets

/-- What the end of a function that gives nothing means for the run around its call. -/
structure Comes (own : frame) (under rest : List instr) (d : Nat) (final : _root_.Wasm.state) (outcome : Outcome) (between : _root_.Wasm.state) (inside : Outcome) : Prop where
  fallen : inside = .trap ∨ (∃ exception, inside = .thrown exception) → final = (between.1, own) ∧ outcome = inside
  valued : ∀ vs, vs.length = 0 → (inside = .values (pushed vs) ∨ ∃ below, inside = .returned (below ++ pushed vs)) → Within d (between.1, own) (under ++ pushed vs) rest final outcome
  called : ∀ type below vs address' callee' takes' gives', inside = .tail type (below ++ pushed vs ++ [.REF_FUNC_ADDR address']) → between.1.FUNCS[address']? = some callee' →
    expanddt callee'.TYPE = some (.FUNC takes' gives') → vs.length = takes'.length → Within d (between.1, own) (under ++ pushed vs ++ [.REF_FUNC_ADDR address']) (.CALL_REF type :: rest) final outcome
/-- Each call of the function that runs a program's statements comes past the first of them, which make the runtime's variables, to a store in which the
    program's heap is ready, with nothing made and no big int kept. -/
theorem Begins.opened {s s' : store} {module : module_} {eas : List externaddr} {program runtime : Places} {entries : List Entry} (begins : Begins s' m program runtime) (is : leaves s module eas = some (s', m))
    (types : types_right module.types = true) (check : compiles exported runtime entries = true) (installed : Installed s'.FUNCS m entries) (alone : runtime.equal = none ∧ runtime.digits = none)
    (half : ∀ numbers : begins.layout.Numbers begins.other begins.mine s'.FUNCS s'.fresh.turned, begins.layout.Half numbers m runtime)
    {x : Nat} {place : typeidx} {locals : List local_} {body further : List instr} (own_ : (funcsxa eas).length ≤ x) (there : module.funcs[x - (funcsxa eas).length]? = some ⟨place, locals, body⟩)
    (takes : function_written (written_types module.types) place 0 0 = true) {form : Form} {read : Ty} {after : Slots} {fuel : Nat}
    (reading : reads (moduleOf exported runtime entries) [] locals.length .nothing fuel false [] [] [form] body = some ([read], after, dropped read ++ further)) {done : State} {values : List Value} (gave : Give Kernel.inWords { world := first_world s' m } [form] done values)
    (numbering : Kernel.Runtime.Numbering done []) {kept : List Int} {d : Nat} {address : funcaddr} {own : frame} {under rest : List instr} {type : typeuse} {final : _root_.Wasm.state} {outcome : Outcome}
    (short : d ≤ 2 ^ 62) (at_address : m.FUNCS[x]? = some address) (h : Within d (s', own) (under ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) final outcome) :
    ∃ (lower : Nat) (s : Memory) (locals' : Locals) (between : _root_.Wasm.state) (inside : Outcome), lower < d ∧
      (begins.layout.heap (Layout.machine (first := s'.fresh) (functions := s'.FUNCS) kept begins.apart)).ready s ∧
      Good (begins.layout.heap (Layout.machine (first := s'.fresh) (functions := s'.FUNCS) kept begins.apart)) (fun _ => none) locals.length [] { world := done.world } s locals' ∧ Within lower (s, ⟨locals', m⟩) [] further between inside ∧
      Comes own under rest lower final outcome between inside := by
  let numbers : begins.layout.Numbers begins.other begins.mine s'.FUNCS s'.fresh.turned := Layout.runtime_from s'.fresh
  have carries : Carries Kernel.inWords s'.FUNCS m (begins.layout.heap numbers) (moduleOf exported runtime entries) :=
    compiles_carries (room := .words) check installed ((half numbers).serves (fun _ is => by cases is) (fun _ is => by rw [alone.2] at is; cases is) fun _ is => by rw [alone.1] at is; cases is)
  obtain ⟨address', declared, at_address', found, known⟩ := left_function is own_ there
  cases at_address.symm.trans at_address'
  obtain ⟨_, gives, expands, none_, nothing⟩ := function_is (leaves_typed is types) takes known
  obtain ⟨lower, between, inside, less, ends, fallen, valued, called⟩ := reference_ends (arguments := []) found expands rfl nothing.symm (by simpa [vals_to_instrs] using h)
  obtain ⟨used, body_is, compiled⟩ := reads_compiled fuel reading
  have there {x} (is : x ∈ runtime.globals) : ∃ kept, s'.GLOBALS[Layout.address m x]? = some kept := by
    obtain ⟨_, kept, _, there, rfl⟩ := begins.there_at (List.mem_append_right _ is); exact ⟨kept, there⟩
  have ready : (begins.layout.heap numbers).ready s'.fresh := ⟨begins.in_order.turned, begins.two.kept (fun _ is => there is) (fun _ _ => rfl), Layout.Spares.same⟩
  have start : Good (begins.layout.heap numbers) (fun _ => none) locals.length [] { world := first_world s' m } s'.fresh (([] : List val).map some ++ locals.map fun l => default_val l.t).toArray :=
    ⟨by simp, begins.two.held numbers (fun _ _ => rfl) rfl ((first_outside begins.memory).as rfl rfl), fun _ _ _ is => by cases is⟩
  obtain ⟨s, locals, vs, later, good, stand, go⟩ := first_meets carries (Nat.le_trans (Nat.le_of_lt less) short) (.dropped compiled) gave ready start (by rw [List.append_assoc, ← body_is]; exact ends) called
  obtain ⟨ready', held⟩ := begins.numbered (kept := kept) later.1 good.objects numbering
  cases stand with | cons one none =>
  cases none; cases one
  exact ⟨lower, s.turned, locals, between, inside, less, ready', ⟨good.size_is, held, nofun⟩, go, fallen, fun vs none => valued vs (by omega), called⟩
/-- And so the run of the whole program comes to what its other statements do, begun with nothing made: they give their value and the run goes on after the
    call, or they stop or raise and so does the run. -/
theorem Begins.ran {s s' : store} {module : module_} {eas : List externaddr} {program runtime : Places} {entries mine : List Entry} (begins : Begins s' m program runtime) (is : leaves s module eas = some (s', m))
    (types : types_right module.types = true) (check : compiles exported runtime entries = true) (installed : Installed s'.FUNCS m entries) (alone : runtime.equal = none ∧ runtime.digits = none)
    (half : ∀ numbers : begins.layout.Numbers begins.other begins.mine s'.FUNCS s'.fresh.turned, begins.layout.Half numbers m runtime)
    {x : Nat} {place : typeidx} {locals : List local_} {body further : List instr} (own_ : (funcsxa eas).length ≤ x) (there : module.funcs[x - (funcsxa eas).length]? = some ⟨place, locals, body⟩)
    (takes : function_written (written_types module.types) place 0 0 = true) {form others : Form} {read type' : Ty} {after last : Slots} {fuel fuel' : Nat}
    (reading : reads (moduleOf exported runtime entries) [] locals.length .nothing fuel false [] [] [form] body = some ([read], after, dropped read ++ further)) {done : State} {values : List Value}
    (gave : Give Kernel.inWords { world := first_world s' m } [form] done values) (numbering : Kernel.Runtime.Numbering done []) {kept : List Int}
    (carries : Carries (exported.within (.machine kept)) s'.FUNCS m (begins.layout.heap (Layout.machine (first := s'.fresh) (functions := s'.FUNCS) kept begins.apart)) (moduleOf exported program mine))
    (reading' : reads (moduleOf exported program mine) [] locals.length .nothing fuel' true [] [] [others] further = some ([type'], last, [])) (fits : Ty.nothing.or_never type')
    {d : Nat} {address : funcaddr} {own : frame} {under rest : List instr} {type : typeuse} {final : _root_.Wasm.state} {outcome : Outcome}
    (short : d ≤ 2 ^ 62) (at_address : m.FUNCS[x]? = some address) (h : Within d (s', own) (under ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) final outcome) :
    ∃ s : Memory, Returned (exported.within (.machine kept)) (begins.layout.heap (Layout.machine (first := s'.fresh) (functions := s'.FUNCS) kept begins.apart)) .nothing { world := done.world } others s own under rest d final outcome := by
  obtain ⟨lower, s, locals', between, inside, less, ready, good, go, comes⟩ := begins.opened is types check installed alone half own_ there takes reading gave numbering (kept := kept) short at_address h
  obtain ⟨used, body_is, compiled⟩ := reads_compiled fuel' reading'
  rw [List.append_nil] at body_is; subst body_is
  exact ⟨s, body_meets carries (by omega) (fun e low => (calls_meet carries e (by omega)).1) (fun e low => (calls_meet carries e (by omega)).2) rfl fits compiled ready good go (Nat.le_of_lt less) comes.fallen comes.valued comes.called⟩
rests_on Begins.ran
rests_on Begins.opened
end
rests_on Begins.numbered
rests_on Begins.other_half
rests_on Begins.in_order
end Language.Wasm
