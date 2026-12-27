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
theorem texts_of {found : List Value} (every : ∀ one ∈ found, ∃ name, one = .text name) : ∃ texts : List String, found = texts.map .text := by
  induction found with
  | nil => exact ⟨[], rfl⟩
  | cons one rest ih =>
    obtain ⟨name, rfl⟩ := every one List.mem_cons_self
    obtain ⟨texts, rfl⟩ := ih fun one among => every one (List.mem_cons_of_mem _ among)
    exact ⟨name :: texts, rfl⟩
/-- A new list whose values are all texts. -/
theorem NewList.texts {count : Nat} {holds : Nat → List Object → Value → Prop} {objects : List Object} {value : Value} (h : NewList count holds objects value) (each : ∀ place result, holds place objects result → ∃ name, result = .text name) :
    ∃ texts : List String, texts.length = count ∧ Items objects (texts.map .text) value := by
  obtain ⟨out, results, rfl, there, long, all⟩ := h
  obtain ⟨texts, rfl⟩ := texts_of fun one among => let ⟨place, is⟩ := List.getElem?_of_mem among; each place one (all place one is)
  exact ⟨texts, by simpa using long, out, rfl, there⟩
theorem texts_flat : ∀ (types : List WrittenType) (groups : List (List Value)), groups.length = types.length →
    (∀ (place : Nat) group, groups[place]? = some group → ∀ type, types[place]? = some type → ∃ texts : List String, group = texts.map .text ∧ texts.length = 1 + type.cases.length) →
    ∃ names : List String, groups.flatten = names.map .text ∧ names.length = (types.map fun type => 1 + type.cases.length).sum
  | [], [], _, _ => ⟨[], rfl, rfl⟩
  | type :: types, group :: groups, long, each => by
    obtain ⟨texts, rfl, one⟩ := each 0 _ rfl _ rfl
    obtain ⟨names, all, rest⟩ := texts_flat types groups (by simpa using long) fun place group is type is' => each (place + 1) group is type is'
    exact ⟨texts ++ names, by simp [all], by simp [one, rest]⟩

/-- A type's name and those of its cases. -/
theorem type_named {type : WrittenType} {value : Value} {now : State} (old : Old own now.objects) (writes : WritesType (hide own now.objects) type value) :
    Calls exported (inductive_λ% "λ (fn λ, BlockType) -> list<text>") [value] now (Adds own now fun objects value => ∃ texts : List String, texts.length = 1 + type.cases.length ∧ Items objects (texts.map .text) value) [] := by
  obtain ⟨locals, globals, objects, output⟩ := now
  obtain ⟨address, name, x, _, rfl, there, -, c, cases_, rfl, listed, long, each⟩ := writes
  have part := fun name locals more => part_is (kept more (hide_sees there (by nofun))) (State.mk locals globals (objects ++ more) output) name rfl
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [fun name locals => part_is (hide_sees there (by nofun)) (State.mk locals globals objects output) name rfl, part, List.lookup]
  have grown : Sees (hide own objects) (hide own (objects ++ [Object.list [.text name]])) := hide_grows (own := own) old _
  onward cases_named (own := own) (state := State.mk _ _ _ _) (by exact old.more) (fun _ _ value => ∃ name, value = .text name) (fun _ is => is) (by exact kept _ (hide_sees listed (by nofun))) (by
    intro place item is now own' _ _ _ sees
    obtain ⟨other, is', address, name, y, rfl, case_there, -⟩ := each place _ (List.getElem?_eq_getElem (by rw [← long]; exact (List.getElem?_eq_some_iff.mp is).1))
    cases is.symm.trans is'
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is (hide_sees (sees (grown case_there (by nofun)) (by nofun)) (by nofun)), List.lookup])
  rintro _ _ ⟨more, rfl, told⟩
  obtain ⟨texts, count, out, rfl, out_there⟩ := told.texts fun _ _ is => is
  straight []
  ending text_list_joined (State.mk _ _ _ _) (a := objects.length) (items := [.text name]) (by show (objects ++ [Object.list [.text name]] ++ more)[objects.length]? = _; simp) (by exact hide_sees out_there (by nofun))
  rintro _ _ ⟨more', w, rfl, rfl, high, joined⟩
  have free : own w = false := by
    cases is : own w
    · rfl
    · have before := old _ is; simp only [List.length_append, List.length_cons, List.length_nil] at high before; have : w < objects.length := before; omega
  exact ⟨[.list [.text name]] ++ more ++ more', by simp, name :: texts, by simp [count, long]; omega, w, rfl, shown_at (by simpa using joined) free⟩
rests_on type_named
/-- As many names as there are types and cases. -/
theorem names_told {types : List WrittenType} {value : Value} {state : State} (old : Old own state.objects) (writes : Each (hide own state.objects) (WritesType (hide own state.objects)) types value) :
    Calls exported (key% "flat_map (list<BlockType>, (BlockType) -> list<text>) -> list<text>") [value, .function (inductive_λ% "λ (fn λ, BlockType) -> list<text>") []] state
      (Adds own state fun objects value => ∃ names : List String, names.length = (types.map fun type => 1 + type.cases.length).sum ∧ Items objects (names.map .text) value) := by
  obtain ⟨list, items, rfl, listed, long, each⟩ := writes
  refine Calls.rightly (names_joined (own := own) old (fun place _ group => ∀ type, types[place]? = some type → ∃ texts : List String, group = texts.map .text ∧ texts.length = 1 + type.cases.length) (fun _ is => is) (hide_sees listed (by nofun)) fun place item is now own' _ _ old' sees => ?_) ?_
  · have type_is := List.getElem?_eq_getElem (show place < types.length by rw [← long]; exact (List.getElem?_eq_some_iff.mp is).1)
    obtain ⟨other, is', writes⟩ := each place _ type_is
    cases is.symm.trans is'
    refine (type_named old' (writes.seen sees)).rightly ?_
    rintro value _ ⟨more, rfl, texts, count, items⟩
    exact ⟨more, rfl, _, items, fun type is => by cases type_is.symm.trans is; exact ⟨texts, rfl, count⟩⟩
  · rintro value _ ⟨more, rfl, out, groups, rfl, there, count, told⟩
    obtain ⟨names, all, long'⟩ := texts_flat types groups (by rw [count, long]) told
    exact ⟨more, rfl, names, long', out, rfl, by rw [← all]; exact there⟩
rests_on names_told

/-- One name for the recursor of each type. -/
theorem recursor_names_told {types : List WrittenType} {value : Value} {state : State} (old : Old own state.objects) (writes : Each (hide own state.objects) (WritesType (hide own state.objects)) types value) :
    Calls exported (key% "map (list<BlockType>, (BlockType) -> text) -> list<text>") [value, .function (inductive_λ% "λ (fn λ, BlockType) -> text") []] state
      (Adds own state fun objects value => ∃ names : List String, names.length = types.length ∧ Items objects (names.map .text) value) := by
  obtain ⟨list, items, rfl, listed, long, each⟩ := writes
  refine Calls.rightly (types_named (own := own) old (fun _ _ value => ∃ name, value = .text name) (fun _ is => is) (hide_sees listed (by nofun)) fun place item is now own' _ _ old' sees => ?_) ?_
  · obtain ⟨other, is', address, name, x, c, rfl, there, -⟩ := each place _ (List.getElem?_eq_getElem (show place < types.length by rw [← long]; exact (List.getElem?_eq_some_iff.mp is).1))
    cases is.symm.trans is'
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is (hide_sees (sees there (by nofun)) (by nofun)), List.lookup, ↓(recursor_word _).calls]
  · rintro value _ ⟨more, rfl, told⟩
    obtain ⟨names, count, items⟩ := told.texts fun _ _ is => is
    exact ⟨more, rfl, names, by rw [count, long], items⟩
rests_on recursor_names_told
end Language.Kernel
