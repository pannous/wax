/- Terms over a block's variables turned back: the variables of its types replaced by its constants, `instead_of`. -/
import opened
import variables
import joined_lists
import reducing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The term with each of these variables replaced by what stands beside it, one after the other. -/
def Term.instead (standing : List (Int × Term)) (term : Term) : Term := standing.foldl (fun term one => Term.replaced one.1 one.2 term) term
theorem Term.replaced_loose {id : Int} {value : Term} (closed : value.loose = 0) (term : Term) : (Term.replaced id value term).loose ≤ term.loose := by
  induction term with
  | free held => by_cases same : held = id <;> simp [Term.replaced, same, closed]
  | _ => simp_all [Term.replaced, Term.loose] <;> omega
theorem Term.instead_loose {standing : List (Int × Term)} (closed : ∀ one ∈ standing, one.2.loose = 0) : ∀ {term : Term}, term.loose = 0 → (term.instead standing).loose = 0 := by
  induction standing with
  | nil => intro term is; exact is
  | cons one rest ih => intro term is; exact ih (fun other among => closed other (List.mem_cons_of_mem _ among)) (Nat.le_zero.mp (is ▸ Term.replaced_loose (closed one List.mem_cons_self) term))
theorem Term.instead_next {standing : List (Int × Term)} {term : Term} {done : Nat} {one : Int × Term} (is : standing[done]? = some one) : term.instead (standing.take (done + 1)) = Term.replaced one.1 one.2 (term.instead (standing.take done)) := by
  simp [Term.instead, List.take_add_one, is]
/-- A variable's id, read of it. -/
theorem free_id {id : Int} {x : Value} (state : State) (hx : Held state.objects (.free id) x) (post : Post) :
    Calls exported (key% "variable_id (Term) -> int") [x] state post ↔ post (.value (.int id)) state := by
  obtain ⟨address, shape, hash, rfl, there, rfl⟩ := Held.is.mp hx
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [State.part, Object.fields, there, Term.object]

/-- An item of a list of ints, at a place it has. -/
theorem int_at {list : Nat} {items : List Value} {item : Value} (place : Nat) (state : State) (there : state.objects[list]? = some (.list items)) (at_ : items[place]? = some item) (post : Post) :
    Calls exported (key% "# (list<int>, int) -> int") [.object list, .int (place + 1)] state post ↔ post (.value item) state := by
  have count := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) there post
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  have : ¬ (place : Int) + 1 < 0 := by omega
  have : ¬ (place : Int) < 0 := by omega
  body_does [↓(below _ _).calls, ↓(subtracted _ _).calls, State.items, there, at_, ‹¬ (place : Int) + 1 < 0›, ‹¬ (place : Int) < 0›]

macro "insteads% " name:str : term => `(variable% $name ∈ "fold (list<int>, Term, (Term, int) -> Term) -> Term")
macro "instead% " name:str : term => `(variable% $name ∈ "instead_of (Term, list<Term>, list<Term>) -> Term")
macro "replacing% " : term => `(key% "λ (fn λ<list<Term>, list<Term>>, Term, int) -> Term" ∈ "instead_of (Term, list<Term>, list<Term>) -> Term")
/-- One of the variables replaced. -/
theorem instead_one_is {standing : List (Int × Term)} {term : Term} {x l c : Value} {done : Nat} {one : Int × Term} (state : State) (is : standing[done]? = some one) (hx : Held state.objects term x) (whole : term.loose = 0) (closed : one.2.loose = 0)
    (hv : AllHeld state.objects (standing.map fun one => .free one.1) l) (hs : AllHeld state.objects (standing.map (·.2)) c) :
    Calls exported replacing% [x, .int (1 + done)] state (New state (Held · (Term.replaced one.1 one.2 term))) [(instead% "variables", l), (instead% "standing", c)] := by
  rw [Int.add_comm]
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  refine Calls.new (state := State.mk _ _ _ _) (item_is (by exact hv) done (.free one.1) (by simp [is])) ?_
  intro v more free
  body_does
  refine (free_id (State.mk _ _ _ _) (by exact free) _).mpr ?_
  body_does
  refine Calls.new (state := State.mk _ _ _ _) (item_is (by exact hs.later more) done one.2 (by simp [is])) ?_
  intro w more' held
  body_does
  refine Calls.new (state := State.mk _ _ _ _) (replaced_by_is one.1 _ whole closed (by exact (hx.later more).later more') (by exact held)) ?_
  intro value more'' made
  body_does
  exact ⟨_, _, rfl, by simp only [List.append_assoc]; rfl, made⟩
rests_on instead_one_is
/-- `instead_of`. -/
theorem instead_of_is {standing : List (Int × Term)} {term : Term} {x l c : Value} (state : State) (hx : Held state.objects term x) (whole : term.loose = 0) (closed : ∀ one ∈ standing, one.2.loose = 0)
    (hv : AllHeld state.objects (standing.map fun one => .free one.1) l) (hs : AllHeld state.objects (standing.map (·.2)) c) :
    Makes (key% "instead_of (Term, list<Term>, list<Term>) -> Term") [x, l, c] state (term.instead standing) := by
  have walks (value : Value) : Gives exported (key% "walked (list<int>) -> list<int>") [value] value := by word_does []
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  refine (count_is hv _ (by rfl) _).mpr ?_
  body_does
  refine (range_makes _ _ _ _).mpr ?_
  body_does
  refine Calls.new (state := State.mk _ _ _ _) (range_list 1 standing.length standing.length (by omega) _ state.objects.length (by exact List.getElem?_concat_length)) ?_
  rintro _ more ⟨ones, rfl, listed⟩
  obtain ⟨n, n_is⟩ : ∃ n, Object.record "Range" [("from", .int 1), ("last", .int standing.length)] :: more = n := ⟨_, rfl⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append, n_is] at listed ⊢
  body_does
  refine Calls.new (state := State.mk _ _ _ _) (holds := (Held · (term.instead standing))) ?_ (by intro value more' is; body_does; exact ⟨_, _, rfl, by simp only [List.append_assoc]; rfl, is⟩)
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does [↓(walks _).calls]
  refine (int_list_count _ (by exact listed) _).mpr ?_
  refine ⟨_, rfl, ?_⟩
  refine Meets.each (fun done now => ∃ (value : Value) (more : List Object), now.read (insteads% "held·") = some (.object ones) ∧ now.read (insteads% "combined") = some (.function replacing% [(instead% "variables", l), (instead% "standing", c)]) ∧ now.read (insteads% "value") = some value ∧
    Held now.objects (term.instead (standing.take done)) value ∧ now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ++ n ++ more) standing.length (by simp [ints]) ?_ ⟨x, [], by reads, by reads, by reads, by simpa [Term.instead, State.counting, write_objects] using hx.later n, rfl, rfl, by simp [State.counting, write_objects]⟩ ?_
  · rintro done now within ⟨value, more, held_is, f_is, value_is, holds, globals, world, objects⟩
    have one_is := List.getElem?_eq_getElem within
    generalize standing[done] = one at one_is
    generalize ends : Post.onValue _ _ = post
    round_does [held_is, f_is, value_is, ↓on_round]
    refine (int_at done _ (by rw [objects_still, objects]; exact kept more listed) (item := .int (1 + done)) (by simp [ints, List.getElem?_range within]) _).mpr ?_
    round_does [held_is, f_is, value_is, ↓on_round]
    refine ⟨_, _, ⟨rfl, rfl⟩, Calls.new (instead_one_is (State.mk _ _ _ _) one_is (by exact holds) (Term.instead_loose (fun one among => closed one (List.mem_of_mem_take among)) whole) (closed one (List.mem_of_getElem? one_is))
      (by simp only [objects_still, objects, List.append_assoc]; exact hv.later _) (by simp only [objects_still, objects, List.append_assoc]; exact hs.later _)) ?_⟩
    intro value' more' is'
    round_does [held_is, f_is, value_is, read_beside, ↓on_round]
    exact ⟨⟨by rw [Term.instead_next one_is]; simpa only [write_objects] using is', globals, world, more ++ more', by simp only [objects, List.append_assoc]⟩, by rfl⟩
  · rintro now ⟨value, more, held_is, f_is, value_is, holds, globals, world, objects⟩
    round_does [value_is, globals, world, objects, locals_read]
    rw [List.take_length] at holds
    exact ⟨_, _, rfl, by rw [List.append_assoc], by simpa only [objects] using holds⟩
rests_on instead_of_is
end Language.Kernel
