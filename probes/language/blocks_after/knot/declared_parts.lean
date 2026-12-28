/- The declarations of a block, made once its ids are given: `block_declarations`. -/
import new_lists
import given_types
import headers
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {written : WrittenBlock} {names : List String} {ids : List Int} {w i e levels : Value} {own : Nat → Bool}

/-! ### What it declares -/

/-- How many ids the types before this one take: one each, and one for each of its cases. -/
def WrittenBlock.first (written : WrittenBlock) (at_ : Nat) : Nat := ((written.types.take at_).map fun type => 1 + type.cases.length).sum
/-- A type of the block as a constant at the block's own level parameters. -/
def WrittenBlock.constant (written : WrittenBlock) (names : List String) (ids : List Int) (at_ : Nat) : Term := .constant (ids.getD (written.first at_) 0) (names.map .parameter)
def WrittenBlock.constants (written : WrittenBlock) (names : List String) (ids : List Int) : List Term := (List.range written.types.length).map (written.constant names ids)
def fieldsFound (found : List (List CaseFound)) (at_ place : Nat) : Nat := ((found[at_]?.bind (·[place]?)).map (·.fields)).getD 0
/-- The type at this place with its cases, each by its id. -/
def WrittenBlock.family (written : WrittenBlock) (names : List String) (ids : List Int) (indices : List Nat) (found : List (List CaseFound)) (at_ : Nat) (type : WrittenType) : Family :=
  ⟨ids.getD (written.first at_) 0, indices.getD at_ 0, type.cases.mapIdx fun place case => ⟨ids.getD (written.first at_ + (1 + place)) 0, fieldsFound found at_ place, written.given case (written.constants names ids)⟩⟩
/-- The block as the logic has it. -/
def WrittenBlock.block (written : WrittenBlock) (names : List String) (ids : List Int) (indices : List Nat) (found : List (List CaseFound)) (plain : Bool) : Block :=
  ⟨names, written.parameters, written.types.mapIdx (written.family names ids indices found), plain⟩
/-- A type and its cases, each as it is declared. -/
def Family.declarations (names : List String) (type : Term) (family : Family) : List Declared := ⟨names, type, .postulate⟩ :: family.cases.map fun case => ⟨names, case.type, .case family.id case.fields⟩
def WrittenBlock.declarations (written : WrittenBlock) (names : List String) (ids : List Int) (indices : List Nat) (found : List (List CaseFound)) : List (List Declared) :=
  written.types.mapIdx fun at_ type => (written.family names ids indices found at_ type).declarations names type.type

/-! ### The places of its ids -/

macro "declaring% " name:str : term => `(variable% $name ∈ "block_declarations (Environment, InductiveBlock, list<int>) -> list<Declaration>")
macro "type_declaring% " name:str : term => `(variable% $name ∈ "λ (fn λ<InductiveBlock, list<Term>, InductiveFacts>, int) -> list<Declaration>" ∈ "block_declarations (Environment, InductiveBlock, list<int>) -> list<Declaration>")
/-- The ints from 1 on, by their places. -/
theorem ints_place {count place : Nat} {item : Value} (is : (ints 1 count)[place]? = some item) : place < count ∧ item = .int (1 + place) := by
  obtain ⟨low, is⟩ := List.getElem?_eq_some_iff.mp is; exact ⟨by simpa [ints] using low, by rw [← is]; simp [ints]⟩
theorem ints_long {count : Nat} : (ints 1 count).length = count := by simp [ints]
/-- A new list whose items are told apart by their places alone. -/
theorem NewList.is {count : Nat} {g : Nat → Value} {objects : List Object} {value : Value} (h : NewList count (fun place _ value => value = g place) objects value) : Items objects ((List.range count).map g) value := by
  obtain ⟨out, results, rfl, there, long, all⟩ := h
  refine ⟨out, rfl, ?_⟩
  rw [there]
  refine congrArg (fun items => some (Object.list items)) (List.ext_getElem? fun place => ?_)
  rcases at_ : results[place]? with _ | item
  · rw [List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp at_; simp; omega)]
  · rw [all place item at_, List.getElem?_map, List.getElem?_range (by have := (List.getElem?_eq_some_iff.mp at_).1; omega)]; rfl
/-- The types of a written block's record. -/
theorem Writes.types_there {objects : List Object} (h : Writes objects written w) : ∃ address l T items, w = .object address ∧ objects[address]? = some (.record "InductiveBlock" [("levels", l), ("parameters", .int written.parameters), ("types", .object T)]) ∧
    objects[T]? = some (.list items) ∧ items.length = written.types.length ∧ ∀ (place : Nat) type, written.types[place]? = some type → ∃ item, items[place]? = some item ∧ WritesType objects type item := by
  obtain ⟨address, l, _, rfl, there, T, items, rfl, listed, long, each⟩ := h; exact ⟨address, l, T, items, rfl, there, listed, long, each⟩

/-- The place of a type's own id. -/
theorem first_told {now : State} (old : Old own now.objects) (writes : Writes (hide own now.objects) written w) {place : Nat} (low : place < written.types.length) :
    Calls exported (key% "λ (fn λ<InductiveBlock>, int) -> int" ∈ "block_declarations (Environment, InductiveBlock, list<int>) -> list<Declaration>") [.int (1 + place)] now (Adds own now fun _ value => value = .int (1 + written.first place))
      [(declaring% "written", w)] := by
  obtain ⟨locals, globals, objects, world'⟩ := now
  obtain ⟨address, l, T, items, rfl, there, listed, long, each⟩ := writes.types_there
  have counts (type : WrittenType) (item : Value) (now : State) (writes : WritesType now.objects type item) : Calls exported (key% "λ (fn λ, BlockType) -> int" ∈ "λ (fn λ<InductiveBlock>, int) -> int") [item] now (Right fun value after => after = now ∧ value = .int (1 + type.cases.length)) := by
    obtain ⟨locals, globals, objects, world'⟩ := now
    obtain ⟨address, name, x, _, rfl, there, -, list, items, rfl, listed, long, -⟩ := writes
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [fun name locals => part_is there (State.mk locals globals objects world') name rfl, List.lookup]
    refine (case_list_count _ (by exact listed) _).mpr ?_
    straight [↓(added _ _).calls, long]
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [fun name locals => part_is (hide_sees there (by nofun)) (State.mk locals globals objects world') name rfl, List.lookup, ↓(subtracted _ _).calls, show (1 + (place : Int) - 1) = place by omega]
  onward family_list_taken (State.mk _ _ _ _) (by exact hide_sees listed (by nofun)) (n := place) (by omega)
  rintro _ _ ⟨more, taken, rfl, rfl, -, taken_there⟩
  straight []
  onward made_counts (own := own) (state := State.mk _ _ _ _) (fun address is => by have := old address is; simp at this ⊢; omega) (fun place _ value => value = .int (1 + ((written.types[place]?).elim 0 (·.cases.length) : Nat))) (fun _ is => is) (by exact taken_there) (by
    intro at_ item is now own' _ _ old' sees
    obtain ⟨within, is⟩ : at_ < place ∧ items[at_]? = some item := by rw [List.getElem?_take] at is; split at is <;> simp_all
    obtain ⟨type, type_is⟩ : ∃ type, written.types[at_]? = some type := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨_, same, writes⟩ := each at_ type type_is
    cases is.symm.trans same
    refine Calls.rightly (counts type item now (writes.seen (Sees.then (Sees.then (hide_grows old more) sees) hide_sees))) ?_
    rintro value _ ⟨rfl, rfl⟩
    exact ⟨[], by simp, by rw [type_is]; rfl⟩)
  rintro value _ ⟨more', rfl, counted⟩
  obtain ⟨list, rfl, summands⟩ := NewList.is (g := fun place => .int (1 + ((written.types[place]?).elim 0 (·.cases.length) : Nat))) counted
  straight []
  onward ints_summed (numbers := (List.range place).map fun at_ => 1 + ((written.types[at_]?).elim 0 (·.cases.length) : Nat)) (State.mk _ _ _ _) (by
    have := hide_sees summands (by nofun)
    rw [List.length_take, Nat.min_eq_left (by omega)] at this
    exact this.trans (by simp))
  rintro _ _ ⟨rfl, rfl⟩
  straight [↓(added _ _).calls]
  refine ⟨⟨more ++ more', by simp⟩, ?_⟩
  have sums : ∀ place ≤ written.types.length, (((List.range place).map fun at_ => (1 : Int) + ((written.types[at_]?).elim 0 (·.cases.length) : Nat))).sum = (written.first place : Int) := by
    intro place low
    induction place with
    | zero => simp [WrittenBlock.first]
    | succ place ih =>
      have at_ := List.getElem?_eq_getElem (show place < written.types.length by omega)
      have ih := ih (by omega)
      simp only [WrittenBlock.first] at ih ⊢
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      rw [List.map_take, List.map_take, List.take_add_one, List.sum_append]
      simp [at_]
  rw [sums place (by omega)]
rests_on first_told

theorem WrittenBlock.first_next {place : Nat} {type : WrittenType} (is : written.types[place]? = some type) : written.first (place + 1) = written.first place + (1 + type.cases.length) := by simp [first, List.take_add_one, is]
theorem WrittenBlock.first_grows {one other : Nat} (less : one ≤ other) : written.first one ≤ written.first other := by
  induction less with
  | refl => exact Nat.le_refl _
  | @step other _ ih =>
    refine Nat.le_trans ih ?_
    rcases at_ : written.types[other]? with _ | type
    · simp [first, List.take_add_one, at_]
    · rw [first_next at_]; omega
/-- Each id a type or a case takes is one of those given. -/
theorem WrittenBlock.first_within {place : Nat} {type : WrittenType} (is : written.types[place]? = some type) : written.first place + type.cases.length < written.first written.types.length := by
  have := first_grows (written := written) (show place + 1 ≤ written.types.length from (List.getElem?_eq_some_iff.mp is).1)
  rw [first_next is] at this; omega
/-- The levels in a written block's record. -/
theorem Writes.levelled {objects : List Object} (h : Writes objects written w) (levelled : Levelled objects levels w) : ∃ address T items, w = .object address ∧ objects[address]? = some (.record "InductiveBlock" [("levels", levels), ("parameters", .int written.parameters), ("types", .object T)]) ∧
    objects[T]? = some (.list items) ∧ items.length = written.types.length ∧ ∀ (place : Nat) type, written.types[place]? = some type → ∃ item, items[place]? = some item ∧ WritesType objects type item := by
  obtain ⟨address, l, T, items, rfl, there, listed, long, each⟩ := h.types_there
  obtain ⟨_, fields, same, there', is⟩ := levelled
  cases same; cases there.symm.trans there'
  cases (show some l = some levels from is)
  exact ⟨address, T, items, rfl, there, listed, long, each⟩
abbrev WrittenBlock.firsts (written : WrittenBlock) : List Value := (List.range written.types.length).map fun at_ => .int (1 + written.first at_)
theorem WrittenBlock.firsts_at {place : Nat} (low : place < written.types.length) : written.firsts[place]? = some (.int (1 + written.first place)) := by simp [firsts, List.getElem?_range low]
theorem ids_at {place : Nat} (low : place < ids.length) : (ids.map Value.int)[place]? = some (.int (ids.getD place 0)) := by simp [List.getElem?_eq_getElem low]
theorem Old.more {before more : List Object} (old : Old own before) : Old own (before ++ more) := fun address is => by have := old address is; simp; omega

/-- A type of the block as a constant. -/
theorem constant_told {now : State} (old : Old own now.objects) (writes : Writes (hide own now.objects) written w) (levelled : Levelled (hide own now.objects) levels w) (named : Items (hide own now.objects) (names.map .text) levels)
    (ids_ : Items (hide own now.objects) (ids.map .int) i) {f : Value} (firsts_ : Items (hide own now.objects) written.firsts f) (enough : ids.length = written.first written.types.length) {place : Nat} (low : place < written.types.length) :
    Calls exported (key% "λ (fn λ<InductiveBlock, list<int>, list<int>>, int) -> Term" ∈ "block_declarations (Environment, InductiveBlock, list<int>) -> list<Declaration>") [.int (1 + place)] now (Adds own now fun objects value => Held objects (written.constant names ids place) value)
      [(declaring% "written", w), (declaring% "ids", i), (declaring% "firsts", f)] := by
  obtain ⟨locals, globals, objects, world'⟩ := now
  obtain ⟨address, T, items, rfl, there, listed, long, each⟩ := writes.levelled levelled
  obtain ⟨l, rfl, names_there⟩ := named
  obtain ⟨n, rfl, ids_there⟩ := ids_
  obtain ⟨m, rfl, firsts_there⟩ := firsts_
  have type_is := List.getElem?_eq_getElem low
  obtain ⟨item, item_is, t, name, x, c, rfl, type_there, -⟩ := each place _ type_is
  have within := WrittenBlock.first_within type_is
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [fun name locals => part_is (hide_sees there (by nofun)) (State.mk locals globals objects world') name rfl, List.lookup]
  onward made_levels (key := key% "λ (fn λ, text) -> Level" ∈ "λ (fn λ<InductiveBlock, list<int>, list<int>>, int) -> Term") (caught := []) (own := own) (state := State.mk _ _ _ _) (by exact old) (fun place _ value => ∃ name, names[place]? = some name ∧ value = (Level.parameter name).held) (fun _ is => is) (by exact hide_sees names_there (by nofun)) (by
    intro at_ item is now own' _ _ _ _
    obtain ⟨name, name_is, rfl⟩ := by simpa using is
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    exact ⟨name, name_is, rfl⟩)
  rintro value _ ⟨more, rfl, out, results, rfl, levels_there, count, told⟩
  have grown : Sees (hide own objects) (hide own (objects ++ more)) := hide_grows old more
  straight []
  onward int_list_item _ (State.mk _ _ _ _) (by exact hide_sees (grown firsts_there (by nofun)) (by nofun))
  rintro _ _ ⟨rfl, -, is⟩
  have is := is (by omega)
  rw [show (1 + (place : Int) - 1).toNat = place by omega, WrittenBlock.firsts_at low] at is
  cases is
  straight []
  onward int_list_item _ (State.mk _ _ _ _) (by exact hide_sees (grown ids_there (by nofun)) (by nofun))
  rintro _ _ ⟨rfl, -, is⟩
  have is := is (by omega)
  rw [show (1 + (written.first place : Int) - 1).toNat = written.first place by omega, ids_at (by omega)] at is
  cases is
  straight [fun name locals => part_is (hide_sees (grown there (by nofun)) (by nofun)) (State.mk locals globals (objects ++ more) world') name rfl, List.lookup]
  onward family_list_item _ (State.mk _ _ _ _) (by exact hide_sees (grown listed (by nofun)) (by nofun))
  rintro _ _ ⟨rfl, -, is⟩
  have is := is (by omega)
  rw [show (1 + (place : Int) - 1).toNat = place by omega, item_is] at is
  cases is
  straight [fun name locals => part_is (hide_sees (grown type_there (by nofun)) (by nofun)) (State.mk locals globals (objects ++ more) world') name rfl, List.lookup]
  have levels_are : results = (names.map Level.parameter).map Level.held := List.ext_getElem? fun place => by
    rcases at_ : results[place]? with _ | result
    · rw [List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp at_; simp at count ⊢; omega)]
    · obtain ⟨name, is, rfl⟩ := told place result at_; simp [is]
  onward Calls.adds (own := own) (state := State.mk _ _ _ _) (holds := fun objects value => Held objects (written.constant names ids place) value) (Calls.among (places := own) (constant_made (levels := names.map .parameter) _ _ (State.hiding own (State.mk _ _ _ _)) ⟨out, rfl, by rw [← levels_are]; exact levels_there⟩) (fun sees held => held.seen sees) (by exact old.more))
  rintro value _ ⟨more', rfl, held⟩
  straight []
  exact ⟨⟨more ++ more', by simp⟩, held⟩
rests_on constant_told

/-- The ids of a type's cases. -/
theorem ids_told {now : State} (old : Old own now.objects) (writes : Writes (hide own now.objects) written w)
    (ids_ : Items (hide own now.objects) (ids.map .int) i) {f : Value} (firsts_ : Items (hide own now.objects) written.firsts f) (enough : ids.length = written.first written.types.length) {place : Nat} {type : WrittenType} (type_is : written.types[place]? = some type) :
    Calls exported (key% "λ (fn λ<InductiveBlock, list<int>, list<int>>, int) -> list<int>" ∈ "block_declarations (Environment, InductiveBlock, list<int>) -> list<Declaration>") [.int (1 + place)] now (Adds own now fun objects value => Items objects ((List.range type.cases.length).map fun at_ => .int (ids.getD (written.first place + (1 + at_)) 0)) value)
      [(declaring% "written", w), (declaring% "ids", i), (declaring% "firsts", f)] := by
  obtain ⟨locals, globals, objects, world'⟩ := now
  obtain ⟨address, l, T, items, rfl, there, listed, long, each⟩ := writes.types_there
  obtain ⟨n, rfl, ids_there⟩ := ids_
  obtain ⟨m, rfl, firsts_there⟩ := firsts_
  have low := (List.getElem?_eq_some_iff.mp type_is).1
  obtain ⟨item, item_is, t, name, x, _, rfl, type_there, -, c, cases_, rfl, cases_there, cases_long, -⟩ := each place _ type_is
  have within := WrittenBlock.first_within type_is
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [fun name locals => part_is (hide_sees there (by nofun)) (State.mk locals globals objects world') name rfl, List.lookup]
  onward family_list_item _ (State.mk _ _ _ _) (by exact hide_sees listed (by nofun))
  rintro _ _ ⟨rfl, -, is⟩
  have is := is (by omega)
  rw [show (1 + (place : Int) - 1).toNat = place by omega, item_is] at is
  cases is
  straight [fun name locals => part_is (hide_sees type_there (by nofun)) (State.mk locals globals objects world') name rfl, List.lookup]
  refine (case_list_count _ (by exact hide_sees cases_there (by nofun)) _).mpr ?_
  straight [cases_long]
  refine (range_makes _ _ _ _).mpr ?_
  straight []
  refine Calls.new (range_list 1 type.cases.length type.cases.length (by omega) _ _ (by simp [Ranges])) ?_
  rintro _ more ⟨places, rfl, places_there⟩
  straight []
  have grown : Sees (hide own objects) (hide own (objects ++ [Object.record "Range" [("from", .int 1), ("last", .int type.cases.length)]] ++ more)) := by rw [List.append_assoc]; exact hide_grows old _
  refine Calls.ends_so (made_ints (own := own) (state := State.mk _ _ _ _) (by exact old.more.more) (fun at_ _ value => value = .int (ids.getD (written.first place + (1 + at_)) 0)) (fun _ is => is) (by exact places_there) ?_) ?_
  · intro at_ item is now own' _ _ _ sees
    obtain ⟨locals, _, objects', _⟩ := now
    obtain ⟨within', rfl⟩ := ints_place is
    have sees : Sees (hide own objects) (hide own' objects') := Sees.then grown sees
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    onward int_list_item _ (State.mk _ _ _ _) (by exact hide_sees (sees firsts_there (by nofun)) (by nofun))
    rintro _ _ ⟨rfl, -, is⟩
    have is := is (by omega)
    rw [show (1 + (place : Int) - 1).toNat = place by omega, WrittenBlock.firsts_at low] at is
    cases is
    straight [↓(added _ _).calls]
    refine Calls.ends_so (int_list_item _ (State.mk _ _ _ _) (by exact hide_sees (sees ids_there (by nofun)) (by nofun))) ?_
    rintro _ _ ⟨rfl, -, is⟩
    have is := is (by omega)
    rw [show (1 + (written.first place : Int) + (1 + (at_ : Int)) - 1).toNat = written.first place + (1 + at_) by omega, ids_at (by omega)] at is
    cases is
    exact ⟨[], by simp, rfl⟩
  · rintro value _ ⟨more', rfl, listed⟩
    refine ⟨[Object.record "Range" [("from", .int 1), ("last", .int type.cases.length)]] ++ more ++ more', by simp, ?_⟩
    rw [ints_long] at listed
    exact listed.is
rests_on ids_told

/-! ### Its declarations -/

theorem declaration_makes (name levels type kind : Value) (state : State) (post : Post) : Calls exported (key% "Declaration (text, list<text>, Term, DeclarationKind) -> Declaration") [name, levels, type, kind] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Declaration" [("name", name), ("levels", levels), ("type", type), ("kind", kind)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
variable {type : WrittenType} {constants : List Term} {found : List (List CaseFound)} {t b k f g : Value} {facts : Nat} {fields : List (String × Value)}
/-- A case, declared. -/
theorem case_told {now : State} (old : Old own now.objects) (type_there : WritesType (hide own now.objects) type t) (writes : Writes (hide own now.objects) written b) (levelled : Levelled (hide own now.objects) levels b) (named : Items (hide own now.objects) (names.map .text) levels)
    (constants_ : AllHeld (hide own now.objects) constants k) (facts_there : (hide own now.objects)[facts]? = some (.record "InductiveFacts" fields)) (fields_is : fields.lookup "fields" = some g) (counts : Each (hide own now.objects) (PlacesHeld (hide own now.objects)) (found.map fun cases => cases.map (·.fields)) g)
    {at_ place : Nat} {id : Int} {given : List Level} {case : Term} (constant_is : constants[at_]? = some (.constant id given)) (case_is : type.cases[place]? = some case) (counted : ∃ cases, found[at_]? = some cases ∧ place < cases.length) :
    Calls exported (key% "λ (fn λ<BlockType, list<Term>, int, InductiveFacts, InductiveBlock>, int) -> Declaration" ∈ "λ (fn λ<InductiveBlock, list<Term>, InductiveFacts>, int) -> list<Declaration>") [.int (1 + place)] now (Adds own now fun objects value => Declares objects ⟨names, case, .case id (fieldsFound found at_ place)⟩ value)
      [(type_declaring% "type", t), (declaring% "constants", k), (type_declaring% "at", .int (1 + at_)), (declaring% "facts", .object facts), (declaring% "block", b)] := by
  obtain ⟨locals, globals, objects, world'⟩ := now
  obtain ⟨address, T, items, rfl, there, -, -, -⟩ := writes.levelled levelled
  obtain ⟨u, name, x, _, rfl, type_there, -, c, cases_, rfl, cases_there, cases_long, each⟩ := type_there
  obtain ⟨item, item_is, v, case_name, y, rfl, case_there, held⟩ := each place case case_is
  obtain ⟨m, constants', rfl, constants_there, constants_long, each_constant⟩ := constants_
  obtain ⟨constant, constant_at, constant_held⟩ := each_constant at_ _ constant_is
  obtain ⟨n, lists, rfl, lists_there, lists_long, each_list⟩ := counts
  obtain ⟨cases, cases_is, low⟩ := counted
  obtain ⟨list, list_is, o, rfl, list_there⟩ := each_list at_ (cases.map (·.fields)) (by simp [cases_is])
  have case_low := (List.getElem?_eq_some_iff.mp item_is).1
  have constant_low := (List.getElem?_eq_some_iff.mp constant_at).1
  have list_low := (List.getElem?_eq_some_iff.mp list_is).1
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [fun name locals => part_is (hide_sees type_there (by nofun)) (State.mk locals globals objects world') name rfl, List.lookup]
  onward case_list_item _ (State.mk _ _ _ _) (by exact hide_sees cases_there (by nofun))
  rintro _ _ ⟨rfl, -, is⟩
  have is := is (by omega)
  rw [show (1 + (place : Int) - 1).toNat = place by omega, item_is] at is
  cases is
  straight []
  onward term_list_item _ (State.mk _ _ _ _) (by exact hide_sees constants_there (by nofun))
  rintro _ _ ⟨rfl, -, is⟩
  have is := is (by omega)
  rw [show (1 + (at_ : Int) - 1).toNat = at_ by omega, constant_at] at is
  cases is
  straight [fun name locals => part_is (hide_sees facts_there (by nofun)) (State.mk locals globals objects world') name rfl, fields_is]
  onward places_list_item _ (State.mk _ _ _ _) (by exact hide_sees lists_there (by nofun))
  rintro _ _ ⟨rfl, -, is⟩
  have is := is (by omega)
  rw [show (1 + (at_ : Int) - 1).toNat = at_ by omega, list_is] at is
  cases is
  straight []
  onward int_list_item _ (State.mk _ _ _ _) (by exact hide_sees list_there (by nofun))
  rintro count _ ⟨rfl, -, is⟩
  have is := is (by omega)
  rw [show (1 + (place : Int) - 1).toNat = place by omega] at is
  obtain rfl : count = Value.int (fieldsFound found at_ place : Nat) := by
    have same : some count = some (.int (cases[place].fields : Nat)) := by rw [← is]; simp [List.getElem?_eq_getElem low]
    rw [Option.some.inj same]; simp [fieldsFound, cases_is, List.getElem?_eq_getElem low]
  straight [fun name locals => part_is (hide_sees case_there (by nofun)) (State.mk locals globals objects world') name rfl, fun name locals => part_is (hide_sees there (by nofun)) (State.mk locals globals objects world') name rfl, List.lookup]
  refine (declaration_makes _ _ _ _ _ _).mpr ?_
  have grown : Sees (hide own objects) _ := hide_grows (own := own) old [.record "Declaration" [("name", .text case_name), ("levels", levels), ("type", y), ("kind", .case (case% "Constructor") [constant, .int (1 + place), .int (fieldsFound found at_ place : Nat)])]]
  refine ⟨_, rfl, objects.length, case_name, levels, y, .case (case% "Constructor") [constant, .int (1 + place), .int (fieldsFound found at_ place : Nat)], rfl, shown_at (by simp) ?_, let ⟨l, is, there⟩ := named; ⟨l, is, grown there (by nofun)⟩, held.seen grown, .case (Named.is.mpr ⟨given, constant_held.seen grown⟩)⟩
  cases is : own objects.length
  · rfl
  · exact absurd (old _ is) (Nat.lt_irrefl _)
rests_on case_told

/-- The declaration of a type comes first and holds the block's facts. -/
def Heads (objects : List Object) (facts : Value) (group : List Value) : Prop := ∃ address rest name levels type, group = .object address :: rest ∧ objects[address]? = some (.record "Declaration" [("name", name), ("levels", levels), ("type", type), ("kind", .case (case% "Inductive") [facts])])
theorem Heads.seen {objects others : List Object} {facts : Value} {group : List Value} (sees : Sees objects others) (h : Heads objects facts group) : Heads others facts group := let ⟨address, rest, name, levels, type, is, there⟩ := h; ⟨address, rest, name, levels, type, is, sees there (by nofun)⟩
/-- Values that say these, one by one. -/
def Paired {α : Type} (holds : α → Value → Prop) (all : List α) (items : List Value) : Prop := items.length = all.length ∧ ∀ (place : Nat) one, all[place]? = some one → ∃ item, items[place]? = some item ∧ holds one item
theorem Paired.and {α : Type} {holds : α → Value → Prop} {one other : List α} {items others : List Value} (h : Paired holds one items) (next : Paired holds other others) : Paired holds (one ++ other) (items ++ others) := by
  refine ⟨by simp [h.1, next.1], fun place each is => ?_⟩
  rcases Nat.lt_or_ge place one.length with low | high
  · rw [List.getElem?_append_left low] at is; rw [List.getElem?_append_left (by rw [h.1]; exact low)]; exact h.2 place each is
  · rw [List.getElem?_append_right high] at is; rw [List.getElem?_append_right (by rw [h.1]; exact high), h.1]; exact next.2 _ each is
theorem Paired.flat {α : Type} {holds : α → Value → Prop} {all : List (List α)} {groups : List (List Value)} (long : groups.length = all.length) (each : ∀ (place : Nat) one group, all[place]? = some one → groups[place]? = some group → Paired holds one group) : Paired holds all.flatten groups.flatten := by
  induction all generalizing groups with
  | nil => obtain rfl := List.eq_nil_of_length_eq_zero long; exact ⟨rfl, by simp⟩
  | cons one rest ih =>
    cases groups with
    | nil => simp at long
    | cons group groups => exact (each 0 _ _ rfl rfl).and (ih (by simpa using long) fun place one group is is' => each (place + 1) one group is is')
theorem Paired.imp {α : Type} {holds holds' : α → Value → Prop} {all : List α} {items : List Value} (h : Paired holds all items) (so : ∀ one item, holds one item → holds' one item) : Paired holds' all items := ⟨h.1, fun place one is => let ⟨item, is, holds⟩ := h.2 place one is; ⟨item, is, so _ _ holds⟩⟩
/-- A type and its cases, declared. -/
theorem type_told {now : State} (old : Old own now.objects) (writes : Writes (hide own now.objects) written b) (levelled : Levelled (hide own now.objects) levels b) (named : Items (hide own now.objects) (names.map .text) levels)
    (constants_ : AllHeld (hide own now.objects) constants k) (facts_there : (hide own now.objects)[facts]? = some (.record "InductiveFacts" fields)) (fields_is : fields.lookup "fields" = some g) (counts : Each (hide own now.objects) (PlacesHeld (hide own now.objects)) (found.map fun cases => cases.map (·.fields)) g)
    {at_ : Nat} {id : Int} {given : List Level} (constant_is : constants[at_]? = some (.constant id given)) (type_is : written.types[at_]? = some type) (counted : ∃ cases, found[at_]? = some cases ∧ cases.length = type.cases.length) :
    Calls exported (key% "λ (fn λ<InductiveBlock, list<Term>, InductiveFacts>, int) -> list<Declaration>" ∈ "block_declarations (Environment, InductiveBlock, list<int>) -> list<Declaration>") [.int (1 + at_)] now
      (Adds own now fun objects value => ∃ group, Items objects group value ∧ Paired (Declares objects) (⟨names, type.type, .postulate⟩ :: type.cases.mapIdx fun place case => ⟨names, case, .case id (fieldsFound found at_ place)⟩) group ∧ Heads objects (.object facts) group)
      [(declaring% "block", b), (declaring% "constants", k), (declaring% "facts", .object facts)] := by
  obtain ⟨locals, globals, objects, world'⟩ := now
  obtain ⟨address, T, items, rfl, there, listed, long, each⟩ := writes.levelled levelled
  obtain ⟨item, item_is, type_writes⟩ := each at_ type type_is
  obtain ⟨u, name, x, _, rfl, type_there, type_held, c, cases_, rfl, cases_there, cases_long, each_case⟩ := (fun h => h : ∀ {p : Prop}, p → p) type_writes
  have item_low := (List.getElem?_eq_some_iff.mp item_is).1
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [fun name locals => part_is (hide_sees there (by nofun)) (State.mk locals globals objects world') name rfl, List.lookup]
  onward family_list_item _ (State.mk _ _ _ _) (by exact hide_sees listed (by nofun))
  rintro _ _ ⟨rfl, -, is⟩
  have is := is (by omega)
  rw [show (1 + (at_ : Int) - 1).toNat = at_ by omega, item_is] at is
  cases is
  straight [fun name locals => part_is (hide_sees type_there (by nofun)) (State.mk locals globals objects world') name rfl, List.lookup]
  refine (case_list_count _ (by exact hide_sees cases_there (by nofun)) _).mpr ?_
  straight [cases_long]
  refine (range_makes _ _ _ _).mpr ?_
  straight []
  refine Calls.new (range_list 1 type.cases.length type.cases.length (by omega) _ _ (by simp [Ranges])) ?_
  rintro _ more ⟨places, rfl, places_there⟩
  straight []
  have grown : Sees (hide own objects) (hide own (objects ++ [Object.record "Range" [("from", .int 1), ("last", .int type.cases.length)]] ++ more)) := by rw [List.append_assoc]; exact hide_grows old _
  onward made_declarations (own := own) (state := State.mk _ _ _ _) (by exact old.more.more) (fun place objects value => ∃ case, type.cases[place]? = some case ∧ Declares objects ⟨names, case, .case id (fieldsFound found at_ place)⟩ value)
    (fun sees ⟨case, is, says⟩ => ⟨case, is, says.seen sees⟩) (by exact places_there) (by
    intro place item is now own' _ _ old' sees
    obtain ⟨within, rfl⟩ := ints_place is
    have sees : Sees (hide own objects) (hide own' now.objects) := Sees.then grown sees
    have case_is := List.getElem?_eq_getElem within
    obtain ⟨cases, cases_is, same⟩ := counted
    refine Calls.rightly (case_told old' (type_writes.seen sees) (writes.seen sees) (levelled.seen sees) (let ⟨l, is, there⟩ := named; ⟨l, is, sees there (by nofun)⟩) (constants_.seen sees) (sees facts_there (by nofun)) fields_is (counts.seen sees fun _ _ is => is.seen sees)
      constant_is case_is ⟨cases, cases_is, by omega⟩) ?_
    rintro value _ ⟨more, rfl, says⟩
    exact ⟨more, rfl, _, case_is, says⟩)
  rintro value _ ⟨more', rfl, out, results, rfl, out_there, count, told⟩
  rw [ints_long] at count
  generalize objects2_is : objects ++ [Object.record "Range" [("from", .int 1), ("last", .int type.cases.length)]] ++ more ++ more' = objects2 at out_there told ⊢
  have old2 : Old own objects2 := by rw [← objects2_is]; exact old.more.more.more
  have grown2 : Sees (hide own objects) (hide own objects2) := by rw [← objects2_is]; exact Sees.then grown (hide_grows old.more.more _)
  straight [fun name locals => part_is (hide_sees (grown2 type_there (by nofun)) (by nofun)) (State.mk locals globals objects2 world') name rfl, fun name locals => part_is (hide_sees (grown2 there (by nofun)) (by nofun)) (State.mk locals globals objects2 world') name rfl, List.lookup]
  refine (declaration_makes _ _ _ _ _ _).mpr ?_
  generalize record_is : Object.record "Declaration" _ = record
  straight []
  onward declaration_list_joined (items := [.object objects2.length]) (others := results) (State.mk _ _ _ _) (by simp) (by
    show (objects2 ++ [record] ++ [_])[out]? = _
    exact kept _ (kept _ (hide_sees out_there (by nofun))))
  rintro _ _ ⟨more3, w, rfl, rfl, high, joined⟩
  have free (place : Nat) (high : objects2.length ≤ place) : own place = false := by
    cases is : own place
    · rfl
    · have := old2 _ is; omega
  have grown3 : Sees (hide own objects2) (hide own (objects2 ++ [record] ++ [.list [.object objects2.length]] ++ more3)) := by rw [List.append_assoc, List.append_assoc]; exact hide_grows old2 _
  have grown4 : Sees (hide own objects) _ := Sees.then grown2 grown3
  refine ⟨[Object.record "Range" [("from", .int 1), ("last", .int type.cases.length)]] ++ more ++ more' ++ [record] ++ [.list [.object objects2.length]] ++ more3, by rw [← objects2_is]; simp, _, ⟨w, rfl, shown_at joined (free _ (by simp at high; omega))⟩, ⟨by simp [count], ?_⟩,
    objects2.length, results, .text name, levels, x, rfl, shown_at (object := .record "Declaration" [("name", .text name), ("levels", levels), ("type", x), ("kind", .case (case% "Inductive") [.object facts])]) (by rw [← record_is]; simp) (free _ (Nat.le_refl _))⟩
  rintro (_ | place) declared is
  · cases is
    refine ⟨_, rfl, objects2.length, name, levels, x, _, rfl, shown_at (object := .record "Declaration" [("name", .text name), ("levels", levels), ("type", x), ("kind", .case (case% "Inductive") [.object facts])]) (by rw [← record_is]; simp) (free _ (Nat.le_refl _)), let ⟨l, is, there⟩ := named; ⟨l, is, grown4 there (by nofun)⟩, type_held.seen grown4, .type⟩
  · obtain ⟨case, case_is, rfl⟩ := by simpa [List.getElem?_mapIdx] using is
    have low : place < results.length := by rw [count]; exact (List.getElem?_eq_some_iff.mp case_is).1
    obtain ⟨case', same, says⟩ := told place _ (List.getElem?_eq_getElem low)
    cases case_is.symm.trans same
    exact ⟨results[place], by simp [low], says.seen grown3⟩
rests_on type_told

end Language.Kernel
