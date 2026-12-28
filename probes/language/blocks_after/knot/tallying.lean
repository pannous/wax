/- What the checks of a block's cases found, as the lists the block's facts keep: how many fields each case has, and which of them hold a type of the block. -/
import finding
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)}

list_words tally_list "list<list<int>>"
list_maps fields_listed facts_list "CaseFacts" int_list "int"
list_maps recursive_listed facts_list "CaseFacts" places_list "list<int>"
list_maps types_fields_listed cases_list "list<CaseFacts>" places_list "list<int>"
list_maps types_recursive_listed cases_list "list<CaseFacts>" tally_list "list<list<int>>"

/-- A list of these places of fields. -/
def PlacesHeld (objects : List Object) (places : List Nat) (value : Value) : Prop := Items objects (places.map fun (place : Nat) => .int place) value
theorem PlacesHeld.seen {places : List Nat} {objects others : List Object} {value : Value} (sees : Sees objects others) (h : PlacesHeld objects places value) : PlacesHeld others places value := Items.seen h sees
theorem _root_.Language.Kernel.Itemwise.is {α : Type} {all : List α} {g : α → Value} {results : List Value} {types : List Term} {objects : List Object} (h : Itemwise all (fun one _ value => value = g one) results types objects) (long : results.length = all.length) : results = all.map g := by
  refine List.ext_getElem? fun place => ?_
  rcases at_ : results[place]? with _ | item
  · rw [List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp at_; simp; omega)]
  · obtain ⟨one, is, rfl⟩ := h place item at_; simp [is]
/-- How many fields each case of a type has. -/
theorem fields_tallied {found : List CaseFound} {value : Value} {state : State} (h : Beside world types s held state.objects) (facts : Each ((s.by held).seen state.objects) (FindsCase ((s.by held).seen state.objects)) found value) :
    Calls exported (key% "λ (fn λ, list<CaseFacts>) -> list<int>" ∈ "inductive_checked (Environment, InductiveBlock, list<Term>) -> InductiveFacts") [value] state (ComesBeside world types s held state fun _ objects value => PlacesHeld objects (found.map (·.fields)) value) := by
  obtain ⟨list, items, rfl, listed, long, each⟩ := facts
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  refine Calls.ends_so (fields_listed (depth := 0) (Itemwise found fun (one : CaseFound) _ value => value = .int one.fields) (Itemwise.lasts (fun _ is => is)) (state := State.mk _ _ _ _) h (by exact listed) (by intro place item at_; simp at at_) ?_) ?_
  · rintro out results item types1 ⟨locals, _, _, _⟩ at_ h1 rfl rfl grown sees told
    have few : results.length < found.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
    have one_is := List.getElem?_eq_getElem few
    obtain ⟨other, at_other, address, places, rfl, there, placed⟩ := each _ _ one_is
    cases at_.symm.trans at_other
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [fun name locals => part_is (hide_sees (sees there (by nofun)) (by nofun)) (State.mk locals state.globals _ state.world) name rfl, List.lookup]
    exact ⟨types1, .here h1.stands, h1, Itemwise.next (holds := fun (one : CaseFound) _ value => value = .int one.fields) (fun _ is => is) told (fun is _ => is) one_is rfl⟩
  · rintro value _ ⟨types1, objects1, rfl, since1, h1, out, results, rfl, there, count, told⟩
    exact ⟨types1, objects1, rfl, since1, h1, ⟨out, rfl, by rw [there, Itemwise.is told (by omega), List.map_map]; rfl⟩⟩
rests_on fields_tallied
/-- Which fields of each case of a type hold a type of the block. -/
theorem recursive_tallied {found : List CaseFound} {value : Value} {state : State} (h : Beside world types s held state.objects) (facts : Each ((s.by held).seen state.objects) (FindsCase ((s.by held).seen state.objects)) found value) :
    Calls exported (key% "λ (fn λ, list<CaseFacts>) -> list<list<int>>" ∈ "inductive_checked (Environment, InductiveBlock, list<Term>) -> InductiveFacts") [value] state (ComesBeside world types s held state fun _ objects value => Each objects (PlacesHeld objects) (found.map (·.recursive)) value) := by
  obtain ⟨list, items, rfl, listed, long, each⟩ := facts
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  refine Calls.ends_so (recursive_listed (depth := 0) (Itemwise found fun (one : CaseFound) objects value => PlacesHeld objects one.recursive value) (Itemwise.lasts (fun sees is => is.seen sees)) (state := State.mk _ _ _ _) h (by exact listed) (by intro place item at_; simp at at_) ?_) ?_
  · rintro out results item types1 ⟨locals, _, _, _⟩ at_ h1 rfl rfl grown sees told
    have few : results.length < found.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
    have one_is := List.getElem?_eq_getElem few
    obtain ⟨other, at_other, address, places, rfl, there, placed⟩ := each _ _ one_is
    cases at_.symm.trans at_other
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [fun name locals => part_is (hide_sees (sees there (by nofun)) (by nofun)) (State.mk locals state.globals _ state.world) name rfl, List.lookup]
    exact ⟨types1, .here h1.stands, h1, Itemwise.next (holds := fun (one : CaseFound) objects value => PlacesHeld objects one.recursive value) (fun sees is => is.seen sees) told (fun is _ => is) one_is ⟨places, rfl, sees placed (by nofun)⟩⟩
  · rintro value _ ⟨types1, objects1, rfl, since1, h1, out, results, rfl, there, count, told⟩
    exact ⟨types1, objects1, rfl, since1, h1, Itemwise.each _ told there (by omega) fun _ _ is => is⟩
rests_on recursive_tallied
/-- The same of every type. -/
theorem types_fields_tallied {found : List (List CaseFound)} {value : Value} {state : State} (h : Beside world types s held state.objects) (facts : Each ((s.by held).seen state.objects) (Each ((s.by held).seen state.objects) (FindsCase ((s.by held).seen state.objects))) found value) :
    Calls exported (key% "map (list<list<CaseFacts>>, (list<CaseFacts>) -> list<int>) -> list<list<int>>") [value, .function (key% "λ (fn λ, list<CaseFacts>) -> list<int>" ∈ "inductive_checked (Environment, InductiveBlock, list<Term>) -> InductiveFacts") []] state (ComesBeside world types s held state fun _ objects value => Each objects (PlacesHeld objects) (found.map fun cases => cases.map (·.fields)) value) := by
  obtain ⟨list, items, rfl, listed, long, each⟩ := facts
  refine Calls.then (types_fields_listed (depth := 0) (Itemwise found fun (one : List CaseFound) objects value => PlacesHeld objects (one.map (·.fields)) value) (Itemwise.lasts (fun sees is => is.seen sees)) (state := state) h (by exact listed) (by intro place item at_; simp at at_) ?_) ?_
  · rintro out results item types1 ⟨locals, _, _, _⟩ at_ h1 rfl rfl grown sees told
    have few : results.length < found.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
    have one_is := List.getElem?_eq_getElem few
    obtain ⟨other, at_other, facts⟩ := each _ _ one_is
    cases at_.symm.trans at_other
    refine (fields_tallied (state := State.mk _ _ _ _) (by exact h1) (by exact facts.seen sees fun _ _ is => is.seen sees)).then ?_
    rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
    obtain ⟨types2, objects2, rfl, since2, h2, is⟩ := given
    exact ⟨types2, objects2, rfl, since2, h2, Itemwise.next (holds := fun (one : List CaseFound) objects value => PlacesHeld objects (one.map (·.fields)) value) (fun sees is => by exact is.seen sees) told since2.sees one_is is⟩
  · rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
    obtain ⟨types1, objects1, rfl, since1, h1, out, results, rfl, there, count, told⟩ := given
    exact ⟨types1, objects1, rfl, since1, h1, Itemwise.each _ told there (by omega) fun _ _ is => is⟩
rests_on types_fields_tallied
/-- The same of every type. -/
theorem types_recursive_tallied {found : List (List CaseFound)} {value : Value} {state : State} (h : Beside world types s held state.objects) (facts : Each ((s.by held).seen state.objects) (Each ((s.by held).seen state.objects) (FindsCase ((s.by held).seen state.objects))) found value) :
    Calls exported (key% "map (list<list<CaseFacts>>, (list<CaseFacts>) -> list<list<int>>) -> list<list<list<int>>>") [value, .function (key% "λ (fn λ, list<CaseFacts>) -> list<list<int>>" ∈ "inductive_checked (Environment, InductiveBlock, list<Term>) -> InductiveFacts") []] state (ComesBeside world types s held state fun _ objects value => Each objects (Each objects (PlacesHeld objects)) (found.map fun cases => cases.map (·.recursive)) value) := by
  obtain ⟨list, items, rfl, listed, long, each⟩ := facts
  refine Calls.then (types_recursive_listed (depth := 0) (Itemwise found fun (one : List CaseFound) objects value => Each objects (PlacesHeld objects) (one.map (·.recursive)) value) (Itemwise.lasts (fun sees is => is.seen sees fun _ _ is => is.seen sees)) (state := state) h (by exact listed) (by intro place item at_; simp at at_) ?_) ?_
  · rintro out results item types1 ⟨locals, _, _, _⟩ at_ h1 rfl rfl grown sees told
    have few : results.length < found.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
    have one_is := List.getElem?_eq_getElem few
    obtain ⟨other, at_other, facts⟩ := each _ _ one_is
    cases at_.symm.trans at_other
    refine (recursive_tallied (state := State.mk _ _ _ _) (by exact h1) (by exact facts.seen sees fun _ _ is => is.seen sees)).then ?_
    rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
    obtain ⟨types2, objects2, rfl, since2, h2, is⟩ := given
    exact ⟨types2, objects2, rfl, since2, h2, Itemwise.next (holds := fun (one : List CaseFound) objects value => Each objects (PlacesHeld objects) (one.map (·.recursive)) value) (fun sees is => is.seen sees fun _ _ is => is.seen sees) told since2.sees one_is is⟩
  · rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
    obtain ⟨types1, objects1, rfl, since1, h1, out, results, rfl, there, count, told⟩ := given
    exact ⟨types1, objects1, rfl, since1, h1, Itemwise.each _ told there (by omega) fun _ _ is => is⟩
rests_on types_recursive_tallied
end Language.Kernel
