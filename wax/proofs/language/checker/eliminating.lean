/- The words an elimination is made of: which constant a term's head is, its last arguments, lists of terms cut and joined, a list's first item that fits. -/
import stands
import joined_lists
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
variable {world : World} {types : List Term} {s : Site}

/-! ### Which constant a term is -/

/-- The id of the constant a term is, 0 for any other. -/
def Term.id : Term → Int
  | .constant id _ => id
  | _ => 0
/-- Whether the term is the constant of this id, at any levels. -/
def Term.is (term : Term) (id : Int) : Prop := ∃ levels, term = .constant id levels ∧ id ≠ 0
theorem Term.is_id {term : Term} {id : Int} : (term.id ≠ 0 ∧ term.id = id) ↔ term.is id := by
  constructor
  · rintro ⟨some, rfl⟩
    cases term <;> first | exact ⟨_, rfl, some⟩ | exact absurd rfl some
  · rintro ⟨levels, rfl, some⟩; exact ⟨some, rfl⟩
theorem constant_id_of {seen : List Object} {term : Term} {x : Value} (state : State) (sees : Sees seen state.objects) (hx : Held seen term x) :
    Calls exported (key% "constant_id (Term) -> int") [x] state (Right fun value after => after = state ∧ value = .int term.id) := by
  obtain ⟨shape, shaped, reads⟩ := hx.sight sees
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  cases term <;> simp only [Shaped] at shaped
  all_goals
    first
      | subst shaped
      | obtain ⟨_, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
    straight [reads, Term.id]
theorem named_id_of {seen : List Object} {id : Int} {x : Value} (state : State) (sees : Sees seen state.objects) (hx : Named seen id x) :
    Calls exported (key% "constant_id (Term) -> int") [x] state (Right fun value after => after = state ∧ value = .int id) := by
  obtain ⟨a, name, list, hash, levels, rfl, there, -⟩ := hx
  have part := part_is (sees there (by nofun))
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part, List.lookup]
open Classical in
theorem is_constant_of {seen : List Object} {term : Term} {id : Int} {x y : Value} (state : State) (sees : Sees seen state.objects) (hx : Held seen term x) (hy : Named seen id y) :
    Calls exported (key% "is_constant (Term, Term) -> bool") [x, y] state (Right fun value after => after = state ∧ value = .truth (decide (term.is id))) := by
  have ids := fun locals => constant_id_of (State.mk locals state.globals state.objects state.world) sees hx
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward ids _
  rintro _ _ ⟨rfl, rfl⟩
  straight [↓(differ _ _).calls]
  refine ⟨fun some => ?_, fun zero is => (Term.is_id.mpr is).1 zero⟩
  onward ids _
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  onward named_id_of _ (by exact sees) hy
  rintro _ _ ⟨rfl, rfl⟩
  straight [↓(same_ints _ _).calls]
  exact ⟨fun is => Term.is_id.mp ⟨some, is⟩, fun is => (Term.is_id.mpr is).2⟩

/-! ### Lists of terms -/

list_joined term_list "Term"
theorem AllHeld.holding {objects : List Object} {terms : List Term} {list : Value} : AllHeld objects terms list ↔ ∃ address items, list = .object address ∧ objects[address]? = some (.list items) ∧ Holding objects terms items := .rfl
/-- A new list of terms the checker sees is one it sees. -/
theorem Joined.comes {state after : State} {terms : List Term} {items : List Value} {value : Value} (h : Stands world types s state.objects) (new : Joined state items value after) (all : Holding (s.seen state.objects) terms items) :
    ∃ types' objects', after = { state with objects := objects' } ∧ Since world types s state.objects types' objects' ∧ AllHeld (s.seen objects') terms value := by
  obtain ⟨more, address, rfl, rfl, high, there⟩ := new
  have since := h.beside more
  refine ⟨types, _, rfl, since, address, items, rfl, ?_, all.1, fun place term is => let ⟨item, at_, held⟩ := all.2 place term is; ⟨item, at_, held.seen since.sees⟩⟩
  have : s.own address = false := by
    by_cases owned : s.own address = true
    · exact absurd (h.checking.inside _ (s.own_is.mp owned)) (by omega)
    · simpa using owned
  simpa [Site.seen, hide, there] using this
theorem Holding.append {objects : List Object} {terms others : List Term} {items more : List Value} (one : Holding objects terms items) (two : Holding objects others more) : Holding objects (terms ++ others) (items ++ more) := by
  refine ⟨by simp [one.1, two.1], fun place term is => ?_⟩
  by_cases low : place < terms.length
  · rw [List.getElem?_append_left low] at is; rw [List.getElem?_append_left (one.1 ▸ low)]; exact one.2 _ _ is
  · rw [List.getElem?_append_right (by omega)] at is; rw [List.getElem?_append_right (by have := one.1; omega), one.1]; exact two.2 _ _ is
theorem joined_comes {terms others : List Term} {x y : Value} {state : State} (h : Stands world types s state.objects) (hx : AllHeld (s.seen state.objects) terms x) (hy : AllHeld (s.seen state.objects) others y) :
    Calls exported (key% "+ (list<Term>, list<Term>) -> list<Term>") [x, y] state (Comes world types s state fun _ => (AllHeld · (terms ++ others))) := by
  obtain ⟨a, items, rfl, there, all⟩ := hx
  obtain ⟨b, more, rfl, there', all'⟩ := hy
  refine (term_list_joined state (hide_sees there (by nofun)) (hide_sees there' (by nofun))).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
  refine Joined.comes h given ?_
  exact Holding.append all all'
theorem taken_comes {terms : List Term} {x : Value} {count : Nat} {state : State} (h : Stands world types s state.objects) (within : count ≤ terms.length) (hx : AllHeld (s.seen state.objects) terms x) :
    Calls exported (key% "take (list<Term>, int) -> list<Term>") [x, .int count] state (Comes world types s state fun _ => (AllHeld · (terms.take count))) :=
  h.makes (taken_is (state := state.hiding s.own) count hx within) fun sees held => held.seen sees
theorem dropped_comes {terms : List Term} {x : Value} {count : Nat} {state : State} (h : Stands world types s state.objects) (within : count ≤ terms.length) (hx : AllHeld (s.seen state.objects) terms x) :
    Calls exported (key% "drop (list<Term>, int) -> list<Term>") [x, .int count] state (Comes world types s state fun _ => (AllHeld · (terms.drop count))) :=
  h.makes (dropped_is (state := state.hiding s.own) count hx within) fun sees held => held.seen sees
theorem AllHeld.counts {objects : List Object} {terms : List Term} {list : Value} (h : AllHeld objects terms list) (state : State) (sees : Sees objects state.objects) (post : Post) :
    Calls exported (key% "# (list<Term>) -> int") [list] state post ↔ post (.value (.int terms.length)) state := by
  obtain ⟨address, items, rfl, there, long, -⟩ := h
  rw [← long]; exact term_list_count state (sees there (by nofun)) post
/-- The item at a place counted from 1. -/
theorem AllHeld.item {objects : List Object} {terms : List Term} {list : Value} (h : AllHeld objects terms list) (at_ : Int) (low : 0 < at_) (state : State) (sees : Sees objects state.objects) :
    Calls exported (key% "# (list<Term>, int) -> Term") [list, .int at_] state (Right fun value after => after = state ∧ ∃ term, terms[(at_ - 1).toNat]? = some term ∧ Held objects term value) := by
  obtain ⟨address, items, rfl, there, long, each⟩ := h
  refine (term_list_item at_ state (sees there (by nofun))).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
  obtain ⟨rfl, -, is⟩ := given
  have is := is low
  have inside := (List.getElem?_eq_some_iff.mp is).1
  obtain ⟨item, at', held⟩ := each _ _ (List.getElem?_eq_getElem (long ▸ inside))
  rw [is] at at'; cases at'
  exact ⟨rfl, _, List.getElem?_eq_getElem (long ▸ inside), held⟩

/-! ### Made by a constant -/

open Classical in
theorem made_by_comes {term : Term} {id : Int} {count : Int} {x y : Value} {state : State} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) term x) (hy : Named (s.seen state.objects) id y) :
    Calls exported (key% "made_by (Term, Term, int) -> bool") [x, y, .int count] state (Comes world types s state fun _ _ value => value = .truth (decide ((term.arguments.length : Int) = count ∧ term.head.is id))) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward arguments_comes (by exact h) hx
  rintro given _ ⟨types1, objects1, rfl, since1, all⟩
  straight []
  refine (all.counts _ (by exact hide_sees) _).mpr ?_
  straight [↓(same_ints _ _).calls]
  refine ⟨fun is => ?_, fun is => ⟨⟨types1, since1⟩, fun same => absurd same is⟩⟩
  onward head_is term x _ (by exact hide_sees) (hx.seen since1.sees)
  rintro lead _ ⟨rfl, hl⟩
  straight []
  refine (is_constant_of (State.mk _ _ _ _) (by exact hide_sees) hl (hy.seen since1.sees)).ends_so ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨types1, _, rfl, since1, by simp [is]⟩
rests_on made_by_comes
end Language.Kernel
