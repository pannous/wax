/- Lists of levels and of terms searched, folded and made anew by a function, and the texts searched for one. -/
import hashes
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000

/-- The function value answers so of what these items stand for and changes nothing. -/
def Answers {α : Type} (state : State) (items : List α) (value : α → Value) (key : String) (held : List (String × Value)) (answer : α → Value) : Prop :=
  ∀ item ∈ items, ∀ more now post, now.objects = state.objects ++ more → (Calls exported key [value item] now post held ↔ post (.value (answer item)) now)

/-- The count, the items and the search of a list whose words have these keys, by what they do in turn. -/
syntax "counts_items" : tactic
macro_rules
  | `(tactic| counts_items) => `(tactic| (
    intro items list objects there state same post
    obtain ⟨address, list_is, there⟩ := there
    subst list_is
    refine Calls.gives (Calls.of_does (function := _) (by exact Eq.refl _) (by exact Eq.refl _) ?_) post
    subst same
    body_does [State.items, there]))
def Counts (key : String) : Prop := ∀ (items : List Value) (list : Value) (objects : List Object), Items objects items list → ∀ (state : State), state.objects = objects → ∀ post,
  Calls exported key [list] state post ↔ post (.value (.int items.length)) state
def Picks (key : String) : Prop := ∀ (items : List Value) (list : Value) (objects : List Object), Items objects items list → ∀ (place : Nat) (item : Value), items[place]? = some item → ∀ (state : State), state.objects = objects → ∀ post,
  Calls exported key [list, .int (place + 1)] state post ↔ post (.value item) state
macro "picks_items" : tactic => `(tactic| (
  intro items list objects there place item is state same post
  obtain ⟨address, list_is, there⟩ := there
  subst list_is
  refine Calls.gives (Calls.of_does (function := _) (by exact Eq.refl _) (by exact Eq.refl _) ?_) post
  subst same
  have a : ¬ (place : Int) + 1 < 0 := by omega
  have b : ¬ (place : Int) < 0 := by omega
  body_does [↓(below _ _).calls, ↓(subtracted _ _).calls, State.items, there, is, a, b]))
theorem count_levels : Counts (key% "# (list<Level>) -> int") := by counts_items
theorem count_terms : Counts (key% "# (list<Term>) -> int") := by counts_items
theorem count_texts : Counts (key% "# (list<text>) -> int") := by counts_items
theorem pick_level : Picks (key% "# (list<Level>, int) -> Level") := by picks_items
theorem pick_term : Picks (key% "# (list<Term>, int) -> Term") := by picks_items
theorem pick_text : Picks (key% "# (list<text>, int) -> text") := by picks_items

/-- `index_where` gives a place past 0 where an item fits, and 0 where none does. -/
def Searches (key : String) : Prop := ∀ {α : Type} (items : List α) (value : α → Value) (list : Value) (state : State) (test : String) (held : List (String × Value)) (fits : α → Bool), Items state.objects (items.map value) list →
  Answers state items value test held (fun item => .truth (fits item)) → Calls exported key [list, .function test held] state (fun outcome after => ∃ found : Int, outcome = .value (.int found) ∧ after = state ∧ decide (found > 0) = items.any fits)
open Lean in
macro "searches " item:str count:term:max pick:term:max : tactic => do
  let key : TSyntax `str := Syntax.mkStrLit s!"index_where (list<{item.getString}>, ({item.getString}) -> bool) -> position"
  `(tactic| (
  intro α items value list state test held fits there answers
  refine Calls.of_does (function := _) (by exact Eq.refl _) (by exact Eq.refl _) ?_
  body_does
  refine Meets.loop (fun rest now => ∃ done : Nat, rest + done = items.length ∧ (items.take done).any fits = false ∧ now.read (variable% "xs" ∈ $key:str) = some list ∧ now.read (variable% "fits" ∈ $key:str) = some (.function test held) ∧
    now.read (variable% "at" ∈ $key:str) = some (.int done) ∧ now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects) ?_ items.length _ ⟨0, by omega, by simp, by reads, by reads, by reads, Eq.refl _, Eq.refl _, Eq.refl _⟩
  rintro rest now ⟨done, all, before, xs_is, fits_is, at_is, globals, world, objects⟩
  have there : Items now.objects (items.map value) list := by rw [objects]; exact there
  have long : (items.map value).length = items.length := List.length_map ..
  by_cases last : done = items.length
  · round_does [xs_is, at_is, ↓$count _ _ _ there, ↓(below _ _).calls, long, last, globals, world, objects]
    simpa [last] using before
  · have within : done < items.length := by omega
    have here := $pick _ _ _ there done (value items[done]) (by simp [List.getElem?_eq_getElem within])
    have more : (items.take (done + 1)).any fits = fits items[done] := by rw [List.take_succ_eq_append_getElem within, List.any_append, before]; simp
    round_does [xs_is, fits_is, at_is, ↓$count _ _ _ there, ↓(below _ _).calls, ↓(added _ _).calls, long, within]
    refine (here _ (by exact Eq.refl _) _).mpr ?_
    refine ⟨_, _, ⟨Eq.refl _, Eq.refl _⟩, ?_⟩
    refine (answers _ (List.getElem_mem within) [] _ _ (by simpa only [write_objects, List.append_nil] using objects)).mpr ?_
    by_cases fit : fits items[done] = true
    · round_does [fit, globals, world, objects]
      exact ⟨_, List.getElem_mem within, fit⟩
    · round_does [fit]
      exact ⟨rest - 1, by omega, done + 1, by omega, by have fits_none := more.trans (Bool.eq_false_iff.mpr fit); simpa using fits_none, xs_is, fits_is, by simp, globals, world, objects⟩))
set_option maxHeartbeats 2000000 in
theorem search_levels : Searches (key% "index_where (list<Level>, (Level) -> bool) -> position") := by searches "Level" count_levels pick_level
set_option maxHeartbeats 2000000 in
theorem search_terms : Searches (key% "index_where (list<Term>, (Term) -> bool) -> position") := by searches "Term" count_terms pick_term
/-- `any` says whether an item fits. -/
macro "any_is " search:term:max : tactic => `(tactic| (
  refine Calls.gives (Calls.of_does (function := _) (by exact Eq.refl _) (by exact Eq.refl _) ?_) _
  body_does
  refine Calls.then ($search _ _ _ (State.mk _ _ _ _) _ _ _ ‹_› ‹_›) ?_
  rintro _ _ ⟨found, outcome_is, after_is, some_fits⟩
  subst outcome_is after_is
  body_does [↓(above _ _).calls]
  exact some_fits))
section
variable {α : Type} {items : List α} {value : α → Value} {list : Value} {state : State} {test : String} {held : List (String × Value)} (fits : α → Bool) (there : Items state.objects (items.map value) list)
    (answers : Answers state items value test held fun item => .truth (fits item)) (post : Post)
include there answers
theorem any_level : Calls exported (key% "any (list<Level>, (Level) -> bool) -> bool") [list, .function test held] state post ↔ post (.value (.truth (items.any fits))) state := by any_is search_levels
theorem any_term : Calls exported (key% "any (list<Term>, (Term) -> bool) -> bool") [list, .function test held] state post ↔ post (.value (.truth (items.any fits))) state := by any_is search_terms
end

theorem level_added {objects : List Object} {items : List Value} {item : Value} (state : State) (same : state.objects = objects ++ [.list items]) (post : Post) :
    Calls exported (key% "add (list<Level>, Level) -> ø") [.object objects.length, item] state post ↔ post (.value .nothing) { state with objects := objects ++ [.list (items ++ [item])] } := by
  refine Calls.known (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  body_does [State.items, same]
macro "mapping% " name:str : term => `(variable% $name ∈ "map (list<Level>, (Level) -> Level) -> list<Level>")
/-- A list of levels made from another by a function that changes nothing. -/
theorem mapped_levels {α : Type} {items : List α} {value : α → Value} {list : Value} {state : State} {key : String} {held : List (String × Value)} (result : α → Value) (there : Items state.objects (items.map value) list) (answers : Answers state items value key held result) :
    Calls exported (key% "map (list<Level>, (Level) -> Level) -> list<Level>") [list, .function key held] state (New state (Items · (items.map result))) := by
  have walked (list : Value) (state : State) (post : Post) : Calls exported (key% "walked (list<Level>) -> list<Level>") [list] state post ↔ post (.value list) state := by
    refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
    body_does
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  body_does [↓walked]
  refine (count_levels _ _ _ (there.later _) _ rfl _).mpr ?_
  refine ⟨_, rfl, ?_⟩
  refine Meets.each (fun done now => now.read (mapping% "held·") = some list ∧ now.read (mapping% "f") = some (.function key held) ∧ now.read (mapping% "out") = some (.object state.objects.length) ∧
    now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ++ [.list ((items.take done).map result)]) items.length (by simp) ?_ ?_ ?_
  · rintro done now within ⟨held_is, f_is, out_is, globals, world, objects⟩
    have there : Items now.objects (items.map value) list := by rw [objects]; exact there.later _
    generalize ends : Post.onValue _ _ = post
    round_does [held_is, f_is, out_is, ↓on_round]
    refine (pick_level _ _ _ there done (value items[done]) (by simp [List.getElem?_eq_getElem within]) _ (by rfl) _).mpr ?_
    round_does [held_is, f_is, out_is, ↓on_round]
    refine ⟨_, _, ⟨rfl, rfl⟩, (answers _ (List.getElem_mem within) _ _ _ (by exact objects)).mpr ?_⟩
    round_does [held_is, f_is, out_is, ↓on_round]
    refine (level_added _ (by exact objects) _).mpr ?_
    round_does [held_is, f_is, out_is, ↓on_round]
    exact ⟨⟨by reads [held_is], by reads [f_is], by reads [out_is], globals, world, by rw [List.take_succ_eq_append_getElem (by simpa using within)]; simp⟩, by reads, by reads⟩
  · exact ⟨by reads, by reads, by reads, rfl, rfl, by simp [State.counting, State.write]⟩
  · rintro now ⟨held_is, f_is, out_is, globals, world, objects⟩
    round_does [out_is, globals, world, objects]
    have out_is : now.locals.lookup (mapping% "out") = some (.object state.objects.length) := out_is
    rw [out_is]
    exact ⟨_, [_], rfl, rfl, _, rfl, by simp⟩
macro "folds% " name:str : term => `(variable% $name ∈ "fold (list<Level>, int, (int, Level) -> int) -> int")
/-- A list of levels folded by a function that changes nothing: `sums done` is what stands after so many items. -/
theorem folded_levels {α : Type} {items : List α} {value : α → Value} {list : Value} {state : State} {key : String} {held : List (String × Value)} (sums : Nat → Value) (there : Items state.objects (items.map value) list)
    (gives : ∀ done (within : done < items.length) now post, now.objects = state.objects → (Calls exported key [sums done, value items[done]] now post held ↔ post (.value (sums (done + 1))) now)) (post : Post) :
    Calls exported (key% "fold (list<Level>, int, (int, Level) -> int) -> int") [list, sums 0, .function key held] state post ↔ post (.value (sums items.length)) state := by
  have walked (list : Value) (state : State) (post : Post) : Calls exported (key% "walked (list<Level>) -> list<Level>") [list] state post ↔ post (.value list) state := by
    refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
    body_does
  refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  body_does [↓walked]
  refine (count_levels _ _ _ there _ (by rfl) _).mpr ?_
  refine ⟨_, rfl, ?_⟩
  refine Meets.each (fun done now => now.read (folds% "held·") = some list ∧ now.read (folds% "combined") = some (.function key held) ∧ now.read (folds% "value") = some (sums done) ∧
    now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects) items.length (by simp) ?_ ?_ ?_
  · rintro done now within ⟨held_is, f_is, value_is, globals, world, objects⟩
    have there : Items now.objects (items.map value) list := by rw [objects]; exact there
    generalize ends : Post.onValue _ _ = post
    round_does [held_is, f_is, value_is, ↓on_round]
    refine (pick_level _ _ _ there done (value items[done]) (by simp [List.getElem?_eq_getElem within]) _ (by rfl) _).mpr ?_
    round_does [held_is, f_is, value_is, ↓on_round]
    refine ⟨_, _, ⟨rfl, rfl⟩, (gives done within _ _ (by exact objects)).mpr ?_⟩
    round_does [held_is, f_is, value_is, ↓on_round]
    exact ⟨⟨globals, world, objects⟩, by simp [limitOf]⟩
  · exact ⟨by reads, by reads, by reads, rfl, rfl, rfl⟩
  · rintro now ⟨held_is, f_is, value_is, globals, world, objects⟩
    round_does [value_is, globals, world, objects, locals_read]
end Language.Kernel
