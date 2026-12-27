/- An application taken apart: its head, and its arguments in order. -/
import fitting
import pairs
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-! ### A value that may be missing -/

syntax "missing_word " ident str : command
syntax "optional_words " ident str : command
set_option hygiene false in  -- rintro takes `rfl` for the equality only by its bare name
open Lean in
macro_rules
  | `(missing_word $name $item) => do
    let missing := Syntax.mkStrLit s!"missing ({item.getString}?) -> bool"
    `(theorem $(mkIdentFrom name (name.getId.appendAfter "_missing")) (is : value = .nothing ∧ b = true ∨ (∃ address, value = .object address) ∧ b = false) : Gives exported (key% $missing) [value] (.truth b) := by
        rcases is with ⟨rfl, rfl⟩ | ⟨⟨_, rfl⟩, rfl⟩ <;> word_does [])
set_option hygiene false in
open Lean in
macro_rules
  | `(optional_words $name $item) => do
    let of := item.getString
    let failed := Syntax.mkStrLit s!"failed ({of}) -> bool"
    let present := Syntax.mkStrLit s!"present ({of}?) -> bool"
    let named (part : String) := mkIdentFrom name (name.getId.appendAfter part)
    `(missing_word $name $item
      theorem $(named "_absent") : Gives exported (key% $present) [.nothing] (.truth false) := by word_does [↓($(named "_missing") (.inl ⟨rfl, rfl⟩)).calls, ↓(inverted _).calls]
      theorem $(named "_there") (address : Nat) : Gives exported (key% $present) [.object address] (.truth true) := by
        have fails (value : Value) : Gives exported (key% $failed) [value] (.truth false) := by word_does []
        word_does [↓($(named "_missing") (.inr ⟨⟨address, rfl⟩, rfl⟩)).calls, ↓(inverted _).calls, ↓(fails _).calls])
optional_words term "Term"
optional_words listed_ints "list<int>"

/-! ### Lists of terms -/

macro "extending% " name:str : term => `(variable% $name ∈ "extend (list<Term>, list<Term>) -> ø")
theorem extended_is {a b : Nat} {items others : List Value} (state : State) (apart : a ≠ b) (there : state.objects[a]? = some (.list items)) (beside : state.objects[b]? = some (.list others)) :
    Calls exported (key% "extend (list<Term>, list<Term>) -> ø") [.object a, .object b] state (Right fun _ after => after = state.listed a (items ++ others)) := by
  have walks (value : Value) : Gives exported (key% "walked (list<Term>) -> list<Term>") [value] value := by word_does []
  have low := (List.getElem?_eq_some_iff.mp there).1
  have unchanged : state.objects = state.objects.set a (.list items) := by have := (List.getElem?_eq_some_iff.mp there).2; rw [← this, List.set_getElem_self]
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(walks _).calls]
  refine (term_list_count _ (by exact beside) _).mpr ?_
  refine ⟨_, rfl, Meets.each (fun done now => now.read (extending% "xs") = some (.object a) ∧ now.read (extending% "held·") = some (.object b) ∧ now.globals = state.globals ∧ now.world = state.world ∧
    now.objects = state.objects.set a (.list (items ++ others.take done))) others.length rfl ?_ ⟨by reads, by reads, rfl, rfl, by simpa [State.counting, write_objects] using unchanged⟩ ?_⟩
  · rintro done ⟨locals, _, _, _⟩ within ⟨xs_is, held_is, rfl, rfl, rfl⟩
    turning [xs_is, held_is]
    onward term_list_item _ _ (by show (List.set _ _ _)[_]? = _; rw [List.getElem?_set_ne apart]; exact beside)
    rintro item _ ⟨rfl, -, is⟩
    have is := is (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega] at is
    turning [xs_is, held_is]
    onward term_list_add _ _ (List.getElem?_set_self low)
    rintro _ _ rfl
    turning [read_made, write_made, State.listed]
    exact ⟨⟨xs_is, held_is, by rw [List.take_add_one, is, List.append_assoc]; rfl⟩, rfl⟩
  · rintro ⟨locals, _, _, _⟩ ⟨xs_is, held_is, rfl, rfl, rfl⟩
    turning [State.listed]

macro "making% " name:str : term => `(variable% $name ∈ "map (list<int>, (int) -> Term) -> list<Term>")
/-- A list of what a function gives of each int of another. -/
theorem mapped_ints {items results : List Value} {list : Nat} {state : State} {key : String} {held : List (String × Value)} (long : results.length = items.length) (there : state.objects[list]? = some (.list items))
    (each : ∀ (place : Nat) item, items[place]? = some item → ∀ more now, now.objects = state.objects ++ more → Calls exported key [item] now (Right fun value after => after = now ∧ results[place]? = some value) held) :
    Calls exported (key% "map (list<int>, (int) -> Term) -> list<Term>") [.object list, .function key held] state (Right fun value after => Joined state results value after) := by
  have walks (value : Value) : Gives exported (key% "walked (list<int>) -> list<int>") [value] value := by word_does []
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(walks _).calls]
  refine (int_list_count _ (by exact kept _ there) _).mpr ?_
  refine ⟨_, rfl, Meets.each (fun done now => now.read (making% "held·") = some (.object list) ∧ now.read (making% "f") = some (.function key held) ∧ now.read (making% "out") = some (.object state.objects.length) ∧ now.globals = state.globals ∧ now.world = state.world ∧
    now.objects = state.objects ++ [.list (results.take done)]) items.length rfl ?_ ⟨by reads, by reads, by reads, rfl, rfl, by simp [State.counting, write_objects]⟩ ?_⟩
  · rintro done ⟨locals, _, _, _⟩ within ⟨held_is, f_is, out_is, rfl, rfl, rfl⟩
    generalize ends : Post.onValue _ _ = post
    turning [held_is, f_is, out_is]
    subst ends
    onward int_list_item _ _ (by exact kept _ there)
    rintro item _ ⟨rfl, -, is⟩
    have is := is (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega] at is
    turning [held_is, f_is, out_is]
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    onward each done item is _ _ (by rfl)
    rintro value _ ⟨rfl, is'⟩
    turning [held_is, f_is, out_is]
    onward term_list_add _ _ (List.getElem?_concat_length ..)
    rintro _ _ rfl
    turning [read_made, write_made, State.listed]
    exact ⟨⟨held_is, f_is, out_is, by rw [List.take_add_one, is']; rfl⟩, rfl⟩
  · rintro ⟨locals, _, _, _⟩ ⟨held_is, f_is, out_is, rfl, rfl, rfl⟩
    turning [out_is]
    rw [← long, List.take_length]; exact .new _

theorem reversed_is {items : List Value} {list : Nat} (state : State) (there : state.objects[list]? = some (.list items)) :
    Calls exported (key% "reverse (list<Term>) -> list<Term>") [.object list] state (Right fun value after => Joined state items.reverse value after) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  refine (term_list_count _ (by exact there) _).mpr ?_
  straight []
  refine (range_makes _ _ _ _).mpr ?_
  straight []
  refine Calls.new (range_list 1 items.length items.length (by omega) _ _ (by simp [Ranges])) ?_
  rintro _ more ⟨ints_at, rfl, ints_there⟩
  straight []
  refine (mapped_ints (items := ints 1 items.length) (results := items.reverse) (by simp [ints]) (by exact ints_there) ?_).ends_so ?_
  · intro place item is more now same
    obtain ⟨within, rfl⟩ : place < items.length ∧ item = .int (1 + place) := by
      have := List.getElem?_eq_some_iff.mp is; obtain ⟨low, is⟩ := this; exact ⟨by simpa [ints] using low, by rw [← is]; simp [ints]⟩
    have there' : now.objects[list]? = some (.list items) := by rw [same]; simp only [List.append_assoc]; exact kept _ there
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    refine (term_list_count _ (by exact there') _).mpr ?_
    straight [↓(added _ _).calls, ↓(subtracted _ _).calls]
    refine (term_list_item _ _ (by exact there')).ends_so ?_
    rintro value _ ⟨rfl, -, is⟩
    refine ⟨rfl, ?_⟩
    rw [List.getElem?_reverse within]
    rw [← is (by omega)]; congr 1; omega
  · rintro value _ ⟨more', address, rfl, rfl, high, there'⟩
    exact ⟨_, _, by simp only [List.append_assoc]; rfl, rfl, by simp at high; omega, there'⟩

/-! ### An application -/

/-- What is read of a term is read of it wherever these objects are seen, with new ones beside. -/
theorem Held.reads {seen objects : List Object} {term : Term} {value : Value} (sees : Sees seen objects) (h : Held seen term value) : ∃ shape, Shaped seen term shape ∧ ∀ (state : State) more, state.objects = objects ++ more →
    state.part "shape" value = some shape ∧ state.part "loose" value = some (.int term.loose) ∧ state.part "holds_free" value = some (.truth term.holdsFree) ∧ state.part "holds_parameter" value = some (.truth term.holdsParameter) := by
  obtain ⟨_, shape, _, rfl, there, shaped⟩ := Held.is.mp h
  refine ⟨shape, shaped, fun state more same => ?_⟩
  simp [State.part, same, kept more (sees there (by simp [Term.object])), Term.object, Object.fields, List.lookup]
/-- The same with none beside. -/
theorem Held.sight {seen objects : List Object} {term : Term} {value : Value} (sees : Sees seen objects) (h : Held seen term value) : ∃ shape, Shaped seen term shape ∧ ∀ state : State, state.objects = objects →
    state.part "shape" value = some shape ∧ state.part "loose" value = some (.int term.loose) ∧ state.part "holds_free" value = some (.truth term.holdsFree) ∧ state.part "holds_parameter" value = some (.truth term.holdsParameter) := by
  obtain ⟨shape, shaped, reads⟩ := h.reads sees
  exact ⟨shape, shaped, fun state same => reads state [] (by simpa using same)⟩
theorem on_value_left {next : Value → State → Prop} {post : Post} {state : State} : Post.onValue next post .left state ↔ post .left state := .rfl
theorem on_rounds_left {more : State → Prop} {post : Post} {state : State} : Rounds more post .left state ↔ post (.value .nothing) state := .rfl

/-- What is applied, all arguments off. -/
def Term.head : Term → Term
  | .apply function _ => function.head
  | term => term
/-- What it is applied to, the first argument first. -/
def Term.arguments : Term → List Term
  | .apply function argument => function.arguments ++ [argument]
  | _ => []
theorem Term.taken_apart (term : Term) : term.head.applied term.arguments = term := by
  induction term with
  | apply _ _ ih _ =>
    simp only [Term.applied] at ih
    simp only [Term.head, Term.arguments, Term.applied, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
  | _ => rfl
theorem head_there : exported.function (key% "head (Term) -> Term") = some (function% "head (Term) -> Term") := by known
theorem head_is {seen : List Object} (term : Term) : ∀ (x : Value) (state : State), Sees seen state.objects → Held seen term x → Calls exported (key% "head (Term) -> Term") [x] state (Right fun value after => after = state ∧ Held seen term.head value) := by
  induction term with
  | apply function argument ih _ =>
    intro x state sees hx
    obtain ⟨shape, shaped, reads⟩ := hx.sight sees
    refine Calls.plainly head_there (by rfl) ?_
    obtain ⟨y, z, rfl, one, _⟩ := shaped
    straight [reads]
    exact (ih y _ (by exact sees) (by exact one)).ends_so fun _ _ ⟨is, holds⟩ => ⟨by rw [is], by simpa only [Term.head] using holds⟩
  | _ =>
    intro x state sees hx
    obtain ⟨shape, shaped, reads⟩ := hx.sight sees
    refine Calls.plainly head_there (by rfl) ?_
    simp only [Shaped] at shaped
    first
      | subst shaped
      | obtain ⟨_, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
    straight [reads]; exact hx

theorem getElem?_after {objects : List Object} {object : Object} (more : List Object) : (objects ++ (.list items :: more) ++ [object])[objects.length + (more.length + 1)]? = some object := by
  rw [show objects.length + (more.length + 1) = (objects ++ (.list items :: more)).length by simp, List.getElem?_concat_length]
/-- These items are the terms. -/
def Holding (objects : List Object) (terms : List Term) (items : List Value) : Prop := items.length = terms.length ∧ ∀ (place : Nat) (term : Term), terms[place]? = some term → ∃ item, items[place]? = some item ∧ Held objects term item
theorem Holding.and {objects : List Object} {terms : List Term} {items : List Value} {term : Term} {item : Value} (h : Holding objects terms items) (is : Held objects term item) : Holding objects (terms ++ [term]) (items ++ [item]) := by
  refine ⟨by simp [h.1], fun place other at_ => ?_⟩
  by_cases low : place < terms.length
  · rw [List.getElem?_append_left low] at at_; rw [List.getElem?_append_left (h.1 ▸ low)]; exact h.2 place other at_
  · have end_ : place = terms.length := by have := (List.getElem?_eq_some_iff.mp at_).1; simp at this; omega
    subst end_
    simp only [List.getElem?_concat_length, Option.some.injEq] at at_
    subst at_
    exact ⟨item, by rw [← h.1, List.getElem?_concat_length], is⟩
theorem Holding.reverse {objects : List Object} {terms : List Term} {items : List Value} (h : Holding objects terms items) : Holding objects terms.reverse items.reverse := by
  refine ⟨by simp [h.1], fun place term at_ => ?_⟩
  have low : place < terms.length := by simpa using (List.getElem?_eq_some_iff.mp at_).1
  rw [List.getElem?_reverse low] at at_
  rw [List.getElem?_reverse (h.1 ▸ low), h.1]
  exact h.2 _ _ at_
macro "taking% " name:str : term => `(variable% $name ∈ "arguments (Term) -> list<Term>")
theorem added_term {a b : Nat} {items others : List Value} (state : State) (apart : a ≠ b) (there : state.objects[a]? = some (.list items)) (beside : state.objects[b]? = some (.list others)) :
    Calls exported (key% "+= (list<Term>, list<Term>) -> list<Term>") [.object a, .object b] state (Right fun value after => value = .object a ∧ after = state.listed a (items ++ others)) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward extended_is _ apart (by exact there) (by exact beside)
  rintro _ _ rfl
  straight [State.listed]
theorem arguments_is {seen : List Object} (term : Term) (x : Value) (state : State) (sees : Sees seen state.objects) (hx : Held seen term x) :
    Calls exported (key% "arguments (Term) -> list<Term>") [x] state (Right fun value after => ∃ items, Joined state items value after ∧ Holding seen term.arguments items) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  refine Meets.loop (fun rest now => ∃ (left : Term) (y : Value) (taken : List Term) (items : List Value) (more : List Object), rest = sizeOf left ∧ now.read (taking% "rest") = some y ∧ now.read (taking% "found") = some (.object state.objects.length) ∧ Held seen left y ∧
    term.arguments = left.arguments ++ taken.reverse ∧ Holding seen taken items ∧ now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ++ .list items :: more) ?_ _ _ ⟨term, x, [], [], [], rfl, by reads, by reads, hx, by simp, ⟨rfl, by simp⟩, rfl, rfl, by simp [write_objects]⟩
  rintro rest ⟨locals, _, _, _⟩ ⟨left, y, taken, items, more, rfl, rest_is, found_is, hy, apart, listed, rfl, rfl, rfl⟩
  obtain ⟨shape, shaped, reads⟩ := hy.reads sees
  have reads := fun now => reads now (.list items :: more)
  cases left with
  | apply function argument =>
    obtain ⟨f, a, rfl, hf, ha⟩ := shaped
    turning [rest_is, found_is, reads]
    onward added_term _ (by simp) (items := items) (by simp) (others := [a]) (by exact getElem?_after _)
    rintro _ _ ⟨rfl, rfl⟩
    turning [read_made, write_made, State.listed, rest_is, found_is]
    refine ⟨_, by omega, function, rfl, hf, taken ++ [argument], by rw [apart]; simp [Term.arguments], items ++ [a], listed.and ha, more ++ [.list [a]], by simp⟩
  | _ =>
    have apart : term.arguments = taken.reverse := by simpa [Term.arguments] using apart
    simp only [Shaped] at shaped
    first
      | subst shaped
      | obtain ⟨_, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
    turning [rest_is, found_is, reads, ↓on_value_left, ↓on_rounds_left]
    have turned := fun locals => reversed_is (items := items) (list := state.objects.length) (State.mk locals state.globals (state.objects ++ Object.list items :: more) state.world) (by simp)
    onward turned _
    rintro _ _ ⟨new, address, rfl, rfl, high, there⟩
    straight []
    exact ⟨items.reverse, ⟨.list items :: more ++ new, _, by simp, rfl, by simp at high; omega, there⟩, by rw [apart]; exact listed.reverse⟩
rests_on arguments_is
end Language.Kernel
