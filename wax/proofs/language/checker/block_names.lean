/- The names a block takes: those of its types and of their cases, and one for the recursor of each type made plain. -/
import new_lists
import headers
import parameters
import recursor_told
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {own : Nat → Bool}

macro "inductive_λ% " name:str : term => `(key% $name ∈ "λ (fn λ<InductiveBlock, Environment, bool>) -> InductiveFacts?")
list_news cases_named case_list "WrittenCase" text_list "text"
list_flattens names_joined written_family_list "BlockType" text_list "text"
list_news types_named written_family_list "BlockType" text_list "text"

/-- Values that are all texts are the texts of a list. -/
theorem texts_of {says : String → Prop} {found : List Value} (every : ∀ one ∈ found, ∃ name, one = .text name ∧ says name) : ∃ texts : List String, found = texts.map .text ∧ ∀ name ∈ texts, says name := by
  induction found with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons one rest ih =>
    obtain ⟨name, rfl, first⟩ := every one List.mem_cons_self
    obtain ⟨texts, rfl, others⟩ := ih fun one among => every one (List.mem_cons_of_mem _ among)
    exact ⟨name :: texts, rfl, fun one among => (List.mem_cons.mp among).elim (· ▸ first) (others one)⟩
/-- A new list whose values are all texts. -/
theorem NewList.texts {says : String → Prop} {count : Nat} {holds : Nat → List Object → Value → Prop} {objects : List Object} {value : Value} (h : NewList count holds objects value) (each : ∀ place result, holds place objects result → ∃ name, result = .text name ∧ says name) :
    ∃ texts : List String, texts.length = count ∧ (∀ name ∈ texts, says name) ∧ Items objects (texts.map .text) value := by
  obtain ⟨out, results, rfl, there, long, all⟩ := h
  obtain ⟨texts, rfl, each⟩ := texts_of fun one among => let ⟨place, is⟩ := List.getElem?_of_mem among; each place one (all place one is)
  exact ⟨texts, by simpa using long, each, out, rfl, there⟩
/-- What a block declares in turn, each told whether it is a type or a case. -/
def WrittenBlock.marks (types : List WrittenType) : List Bool := (types.map fun type => true :: type.cases.map fun _ => false).flatten
/-- A case written with a type has this name. -/
def TypeCase (objects : List Object) (type : Value) (name : String) : Prop := ∃ address label x cases many case y, type = .object address ∧ objects[address]? = some (.record "BlockType" [("name", label), ("type", x), ("cases", .object cases)]) ∧ objects[cases]? = some (.list many) ∧
  .object case ∈ many ∧ objects[case]? = some (.record "WrittenCase" [("name", .text name), ("type", y)])
/-- A case written with one of these types has this name. -/
def TypesCase (objects : List Object) (types : Value) (name : String) : Prop := ∃ list all, types = .object list ∧ objects[list]? = some (.list all) ∧ ∃ type ∈ all, TypeCase objects type name
/-- A case written with a block has this name. -/
def BlockCase (objects : List Object) (written : Value) (name : String) : Prop := ∃ address levels parameters types, written = .object address ∧ objects[address]? = some (.record "InductiveBlock" [("levels", levels), ("parameters", parameters), ("types", types)]) ∧ TypesCase objects types name
theorem texts_flat {says : String → Prop} : ∀ (types : List WrittenType) (groups : List (List Value)), groups.length = types.length →
    (∀ (place : Nat) group, groups[place]? = some group → ∀ type, types[place]? = some type → ∃ (first : String) (rest : List String), group = (first :: rest).map .text ∧ rest.length = type.cases.length ∧ ∀ name ∈ rest, says name) →
    ∃ names : List String, groups.flatten = names.map .text ∧ names.length = (types.map fun type => 1 + type.cases.length).sum ∧ ∀ (place : Nat) name, names[place]? = some name → (WrittenBlock.marks types)[place]? = some false → says name
  | [], [], _, _ => ⟨[], rfl, rfl, by simp⟩
  | type :: types, group :: groups, long, each => by
    obtain ⟨first, rest_, rfl, one, says_⟩ := each 0 _ rfl _ rfl
    obtain ⟨names, all, rest, told⟩ := texts_flat (says := says) types groups (by simpa using long) fun place group is type is' => each (place + 1) group is type is'
    refine ⟨first :: rest_ ++ names, by simp [all], by simp [one, rest]; omega, fun place name is mark => ?_⟩
    rw [WrittenBlock.marks, List.map_cons, List.flatten_cons] at mark
    rcases place with _ | place
    · simp at mark
    · simp only [List.cons_append, List.getElem?_cons_succ] at is mark
      rcases Nat.lt_or_ge place rest_.length with low | high
      · rw [List.getElem?_append_left low] at is; exact says_ _ (List.mem_of_getElem? is)
      · rw [List.getElem?_append_right high] at is
        rw [List.getElem?_append_right (by simpa [one] using high)] at mark
        exact told _ _ is (by simpa [one, WrittenBlock.marks] using mark)

/-- A type's name and those of its cases. -/
theorem type_named {type : WrittenType} {value0 : Value} {base : List Object} {now : State} (old : Old own now.objects) (sees : Sees base (hide own now.objects)) (written : WritesType base type value0) :
    Calls exported (inductive_λ% "λ (fn λ, BlockType) -> list<text>") [value0] now (Adds own now fun objects value => ∃ (first : String) (rest : List String), rest.length = type.cases.length ∧ (∀ name ∈ rest, TypeCase base value0 name) ∧ Items objects ((first :: rest).map .text) value) [] := by
  obtain ⟨locals, globals, objects, output⟩ := now
  obtain ⟨address, name, x, _, rfl, there0, -, c, cases_, rfl, listed0, long, each⟩ := written
  have there := sees there0 (by nofun)
  have listed := sees listed0 (by nofun)
  have part := fun name locals more => part_is (kept more (hide_sees there (by nofun))) (State.mk locals globals (objects ++ more) output) name rfl
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [fun name locals => part_is (hide_sees there (by nofun)) (State.mk locals globals objects output) name rfl, part, List.lookup]
  have grown : Sees (hide own objects) (hide own (objects ++ [Object.list [.text name]])) := hide_grows (own := own) old _
  onward cases_named (own := own) (state := State.mk _ _ _ _) (by exact old.more) (fun _ _ value => ∃ name, value = .text name ∧ ∃ case y, Value.object case ∈ cases_ ∧ base[case]? = some (Object.record "WrittenCase" [("name", .text name), ("type", y)])) (fun _ is => is) (by exact kept _ (hide_sees listed (by nofun))) (by
    intro place item is now own' _ _ _ sees'
    obtain ⟨other, is', address, name, y, rfl, case_there0, -⟩ := each place _ (List.getElem?_eq_getElem (by rw [← long]; exact (List.getElem?_eq_some_iff.mp is).1))
    have case_there := sees case_there0 (by nofun)
    cases is.symm.trans is'
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is (hide_sees (sees' (grown case_there (by nofun)) (by nofun)) (by nofun)), List.lookup]
    exact ⟨_, List.mem_of_getElem? is, _, case_there0⟩)
  rintro _ _ ⟨more, rfl, told⟩
  obtain ⟨texts, count, cased, out, rfl, out_there⟩ := told.texts fun _ _ is => is
  straight []
  ending text_list_joined (State.mk _ _ _ _) (a := objects.length) (items := [.text name]) (by show (objects ++ [Object.list [.text name]] ++ more)[objects.length]? = _; simp) (by exact hide_sees out_there (by nofun))
  rintro _ _ ⟨more', w, rfl, rfl, high, joined⟩
  have free : own w = false := by
    cases is : own w
    · rfl
    · have before := old _ is; simp only [List.length_append, List.length_cons, List.length_nil] at high before; have : w < objects.length := before; omega
  exact ⟨[.list [.text name]] ++ more ++ more', by simp, name, texts, by rw [count, long], fun name among => let ⟨case, y, inside, is⟩ := cased name among; ⟨address, _, _, c, _, case, y, rfl, there0, listed0, inside, is⟩, w, rfl, shown_at (by simpa using joined) free⟩
rests_on type_named
/-- As many names as there are types and cases. -/
theorem names_told {types : List WrittenType} {value0 : Value} {state : State} (old : Old own state.objects) (writes : Each (hide own state.objects) (WritesType (hide own state.objects)) types value0) :
    Calls exported (key% "flat_map (list<BlockType>, (BlockType) -> list<text>) -> list<text>") [value0, .function (inductive_λ% "λ (fn λ, BlockType) -> list<text>") []] state
      (Adds own state fun objects value => ∃ names : List String, names.length = (types.map fun type => 1 + type.cases.length).sum ∧ (∀ (place : Nat) name, names[place]? = some name → (WrittenBlock.marks types)[place]? = some false → TypesCase (hide own state.objects) value0 name) ∧ Items objects (names.map .text) value) := by
  obtain ⟨list, items, rfl, listed, long, each⟩ := writes
  refine Calls.rightly (names_joined (own := own) old (fun place _ group => ∀ type, types[place]? = some type → ∃ (first : String) (rest : List String), group = (first :: rest).map .text ∧ rest.length = type.cases.length ∧ ∀ name ∈ rest, TypesCase (hide own state.objects) (.object list) name) (fun _ is => is) (hide_sees listed (by nofun)) fun place item is now own' _ _ old' sees => ?_) ?_
  · have type_is := List.getElem?_eq_getElem (show place < types.length by rw [← long]; exact (List.getElem?_eq_some_iff.mp is).1)
    obtain ⟨other, is', writes⟩ := each place _ type_is
    cases is.symm.trans is'
    refine (type_named old' sees writes).rightly ?_
    rintro value _ ⟨more, rfl, first, rest, count, cased, items_⟩
    exact ⟨more, rfl, _, items_, fun type is => by cases type_is.symm.trans is; exact ⟨first, rest, rfl, count, fun name among => ⟨list, items, rfl, listed, _, List.mem_of_getElem? is', cased name among⟩⟩⟩
  · rintro value _ ⟨more, rfl, out, groups, rfl, there, count, told⟩
    obtain ⟨names, all, long', cased⟩ := texts_flat types groups (by rw [count, long]) told
    exact ⟨more, rfl, names, long', cased, out, rfl, by rw [← all]; exact there⟩
rests_on names_told

/-- One name for the recursor of each type. -/
theorem recursor_names_told {types : List WrittenType} {value : Value} {state : State} (old : Old own state.objects) (writes : Each (hide own state.objects) (WritesType (hide own state.objects)) types value) :
    Calls exported (key% "map (list<BlockType>, (BlockType) -> text) -> list<text>") [value, .function (inductive_λ% "λ (fn λ, BlockType) -> text") []] state
      (Adds own state fun objects value => ∃ names : List String, names.length = types.length ∧ (∀ name ∈ names, ∃ type, name = type ++ ".recursor") ∧ Items objects (names.map .text) value) := by
  obtain ⟨list, items, rfl, listed, long, each⟩ := writes
  refine Calls.rightly (types_named (own := own) old (fun _ _ value => ∃ name, value = .text name ∧ ∃ type, name = type ++ ".recursor") (fun _ is => is) (hide_sees listed (by nofun)) fun place item is now own' _ _ old' sees => ?_) ?_
  · obtain ⟨other, is', address, name, x, c, rfl, there, -⟩ := each place _ (List.getElem?_eq_getElem (show place < types.length by rw [← long]; exact (List.getElem?_eq_some_iff.mp is).1))
    cases is.symm.trans is'
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is (hide_sees (sees there (by nofun)) (by nofun)), List.lookup, ↓(recursor_word _).calls]
  · rintro value _ ⟨more, rfl, told⟩
    obtain ⟨names, count, named, items⟩ := told.texts fun _ _ is => is
    exact ⟨more, rfl, names, by rw [count, long], named, items⟩
rests_on recursor_names_told
end Language.Kernel
