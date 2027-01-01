/- A function applied to its arguments and computed: `apply_all` and `beta`. -/
import opened
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000

theorem read_beside {state : State} {globals : List (String × Value)} {objects : List Object} {world : Host.World} {name : String} : (State.mk state.locals globals objects world).read name = state.read name := rfl

/-! ### Lists of terms cut -/

/-- Terms held one by one are held as the list of them. -/
theorem AllHeld.cut {objects : List Object} {terms : List Term} {items : List Value} (long : items.length = terms.length)
    (each : ∀ (place : Nat) (term : Term), terms[place]? = some term → ∃ item, items[place]? = some item ∧ Held objects term item) {address : Nat} (from_ count : Nat)
    (there : objects[address]? = some (.list ((items.drop from_).take count))) : AllHeld objects ((terms.drop from_).take count) (.object address) := by
  refine ⟨address, _, rfl, there, by simp [long], fun place term is => ?_⟩
  by_cases within : place < count
  · simp only [List.getElem?_take, within, ↓reduceIte, List.getElem?_drop] at is ⊢; exact each _ _ is
  · simp [List.getElem?_take, within] at is

theorem ranged (first last : Int) (state : State) (post : Post) : Calls exported (key% "Range (int, int) -> Range") [.int first, .int last] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Range" [("from", .int first), ("last", .int last)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does

/-- The items from one place on, up to another. -/
theorem cut_is {terms : List Term} {list : Value} {state : State} {range from_ : Nat} {last : Int} (all : AllHeld state.objects terms list) (is : state.objects[range]? = some (.record "Range" [("from", .int from_), ("last", .int last)]))
    (count : Nat) (low : from_ ≤ terms.length) (counts : (count : Int) = min (last + 1) terms.length - from_) :
    Calls exported (key% "excerpt (list<Term>, Range) -> list<Term>") [list, .object range] state (New state (AllHeld · ((terms.drop from_).take count))) := by
  have counted := count_is all
  obtain ⟨address, items, rfl, there, long, each⟩ := all
  have ended (now : State) (same : now.objects = state.objects) (post : Post) : Calls exported (key% "slice_end (list<Term>, Range) -> int") [.object address, .object range] now post ↔ post (.value (.int (count + from_))) now := by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    body_does [State.part, Object.fields, same, is, ↓(below _ _).calls, ↓(added _ _).calls]
    refine (counted _ (by rfl) _).mpr ?_
    body_does [State.part, Object.fields, is, ↓(below _ _).calls, ↓(added _ _).calls]
    rw [← long] at low counts
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · exact ⟨by omega, by cases now; cases same; rfl⟩
    · refine (counted _ (by rfl) _).mpr ?_
      body_does [long]
      exact ⟨by omega, by cases now; cases same; rfl⟩
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does [State.part, Object.fields, is]
  refine (ended _ (by rfl) _).mpr ?_
  body_does [State.part, Object.fields, State.items, is, ↓(subtracted _ _).calls, there, long]
  have fits : (from_ : Int) + count ≤ terms.length := by omega
  simp only [fits, ↓reduceIte, State.made, called]
  exact ⟨by simp, by simp, _, _, rfl, rfl, AllHeld.cut long (fun place term at_ => let ⟨item, here, holds⟩ := each place term at_; ⟨item, here, holds.later _⟩) from_ count (by simp)⟩

theorem taken_is {terms : List Term} {list : Value} {state : State} (count : Nat) (all : AllHeld state.objects terms list) (within : count ≤ terms.length) :
    Calls exported (key% "take (list<Term>, int) -> list<Term>") [list, .int count] state (New state (AllHeld · (terms.take count))) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does [↓(subtracted _ _).calls]
  refine (ranged _ _ _ _).mpr ?_
  body_does
  refine Calls.new (cut_is (terms := terms) (from_ := 0) (last := count - 1) (all.later _) (by simp) count (by omega) (by omega)) ?_
  intro value more is
  body_does
  exact ⟨_, _, rfl, by simp only [List.append_assoc]; rfl, is⟩
theorem dropped_is {terms : List Term} {list : Value} {state : State} (count : Nat) (all : AllHeld state.objects terms list) (within : count ≤ terms.length) :
    Calls exported (key% "drop (list<Term>, int) -> list<Term>") [list, .int count] state (New state (AllHeld · (terms.drop count))) := by
  have counted := count_is all
  have least (a b : Int) : Gives exported (key% "min (int, int) -> int") [.int a, .int b] (.int (min a b)) := by
    word_does [↓(below _ _).calls]
    constructor <;> intro h <;> omega
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  refine (counted _ (by rfl) _).mpr ?_
  body_does [↓(least _ _).calls, show min (count : Int) terms.length = count by omega]
  refine (counted _ (by rfl) _).mpr ?_
  body_does [↓(subtracted _ _).calls]
  refine (ranged _ _ _ _).mpr ?_
  body_does
  refine Calls.new (cut_is (terms := terms) (from_ := count) (last := terms.length - 1) (all.later _) (by simp) (terms.length - count) (by omega) (by omega)) ?_
  intro value more is
  body_does
  rw [List.take_of_length_le (by simp)] at is
  exact ⟨_, _, rfl, by simp only [List.append_assoc]; rfl, is⟩

/-! ### A function applied -/

/-- The function applied to these arguments, the first one first. -/
def Term.applied (function : Term) (given : List Term) : Term := given.foldl .apply function
theorem Term.applied_next {function : Term} {values : List Term} {done : Nat} (within : done < values.length) : function.applied (values.take (done + 1)) = (function.applied (values.take done)).apply values[done] := by
  simp only [Term.applied, List.take_add_one, List.getElem?_eq_getElem within, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

macro "folding% " name:str : term => `(variable% $name ∈ "fold (list<Term>, Term, (Term, Term) -> Term) -> Term")
set_option maxHeartbeats 1000000 in
theorem apply_all_is {function : Term} {values : List Term} {f list : Value} (state : State) (hf : Held state.objects function f) (hv : AllHeld state.objects values list) :
    Makes (key% "apply_all (Term, list<Term>) -> Term") [f, list] state (function.applied values) := by
  have walked (list : Value) (state : State) (post : Post) : Calls exported (key% "walked (list<Term>) -> list<Term>") [list] state post ↔ post (.value list) state := by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    body_does
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  refine Calls.new (state := State.mk _ _ _ _) (holds := (Held · (function.applied values))) ?_ (by intro value more is; body_does; exact ⟨_, _, rfl, rfl, is⟩)
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does [↓walked]
  refine (count_is hv _ (by rfl) _).mpr ?_
  refine ⟨_, rfl, ?_⟩
  refine Meets.each (fun done now => ∃ (value : Value) (more : List Object), now.read (folding% "held·") = some list ∧ now.read (folding% "combined") = some (.function (key% "apply (Term, Term) -> Term") []) ∧ now.read (folding% "value") = some value ∧
    Held now.objects (function.applied (values.take done)) value ∧ now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ++ more) values.length rfl ?_ ⟨f, [], by reads, by reads, by reads, by simpa [Term.applied, State.counting, write_objects] using hf, rfl, rfl, by simp [State.counting, write_objects]⟩ ?_
  · rintro done now within ⟨value, more, held_is, f_is, value_is, holds, globals, world, objects⟩
    generalize ends : Post.onValue _ _ = post
    round_does [held_is, f_is, value_is, ↓on_round]
    refine Calls.new (item_is (state := State.mk _ _ _ _) (by simpa only [write_objects, objects] using hv.later more) done values[done] (by simp [List.getElem?_eq_getElem within])) ?_
    intro item more' is
    round_does [held_is, f_is, value_is, read_beside, ↓on_round]
    refine ⟨_, _, ⟨rfl, rfl⟩, Calls.new (apply_made (function := function.applied (values.take done)) (argument := values[done]) (State.mk _ _ _ _) (by simpa only [write_objects] using holds.later more') (by exact is)) ?_⟩
    intro value' more'' is'
    round_does [held_is, f_is, value_is, read_beside, ↓on_round]
    exact ⟨⟨by rw [Term.applied_next within]; simpa only [write_objects] using is', globals, world, more ++ more' ++ more'', by simp only [objects, List.append_assoc]⟩, by rfl⟩
  · rintro now ⟨value, more, held_is, f_is, value_is, holds, globals, world, objects⟩
    round_does [value_is, globals, world, objects, locals_read]
    rw [List.take_length] at holds
    exact ⟨_, _, rfl, rfl, by simpa only [objects] using holds⟩

/-- What stands under so many of a function's binders. -/
def Term.within : Nat → Term → Term
  | count + 1, .lambda _ body => body.within count
  | _, term => term
/-- How many binders a function begins with. -/
def Term.binders : Term → Nat
  | .lambda _ body => body.binders + 1
  | _ => 0
theorem Term.within_none (term : Term) : term.within 0 = term := by cases term <;> rfl
theorem Term.within_next {done : Nat} : ∀ {term domain inner : Term}, term.within done = .lambda domain inner → done ≤ term.binders → term.within (done + 1) = inner ∧ done + 1 ≤ term.binders := by
  induction done with
  | zero => intro term domain inner is _; rw [Term.within_none] at is; subst is; exact ⟨Term.within_none _, by simp [Term.binders]⟩
  | succ done ih =>
    intro term domain inner is low
    cases term with
    | lambda _ body => obtain ⟨one, two⟩ := ih (term := body) is (by simpa [Term.binders] using low); exact ⟨one, by simpa [Term.binders] using two⟩
    | _ => simp [Term.binders] at low
theorem Term.within_last {done : Nat} : ∀ {term : Term}, done ≤ term.binders → (∀ domain inner, term.within done ≠ .lambda domain inner) → term.binders = done := by
  induction done with
  | zero => intro term _ none_; rw [Term.within_none] at none_; cases term with | lambda => exact absurd rfl (none_ _ _) | _ => rfl
  | succ done ih =>
    intro term low none_
    cases term with
    | lambda _ body => simp only [Term.binders, Nat.add_right_cancel_iff]; exact ih (by simpa [Term.binders] using low) none_
    | _ => simp [Term.binders] at low
/-- A function given arguments, as many binders gone at once as there are of both, the arguments left over applied to the body. -/
def Term.given_all (function : Term) (given : List Term) : Term :=
  ((function.within (min function.binders given.length)).placed (given.take (min function.binders given.length)) 0).applied (given.drop (min function.binders given.length))

macro "beta% " name:str : term => `(variable% $name ∈ "beta (Term, list<Term>) -> Term")
set_option maxHeartbeats 4000000 in
theorem beta_is {function : Term} {given : List Term} {f list : Value} (state : State) (closed : ∀ value ∈ given, value.loose = 0) (hf : Held state.objects function f) (hv : AllHeld state.objects given list) :
    Makes (key% "beta (Term, list<Term>) -> Term") [f, list] state (function.given_all given) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  generalize ends : Post.onValue _ _ = post
  refine Meets.loop (fun rest now => ∃ (done : Nat) (value : Value), rest + done = given.length ∧ done ≤ function.binders ∧ Held state.objects (function.within done) value ∧ now.read (beta% "body") = some value ∧ now.read (beta% "eaten") = some (.int done) ∧
    now.read (beta% "given") = some list ∧ now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects) ?_ given.length _ ⟨0, f, rfl, by omega, by rwa [Term.within_none], by reads, by reads, by reads, rfl, rfl, rfl⟩
  rintro rest now ⟨done, value, all, low, holds, body_is, eaten_is, given_is, globals, world, objects⟩
  have finish (still : min function.binders given.length = done) : post (.value .nothing) now := by
    subst ends
    round_does [body_is, eaten_is, given_is, locals_read]
    refine Calls.new (taken_is (state := State.mk _ _ _ _) done (by simpa only [objects] using hv) (by omega)) ?_
    intro taken more is
    refine Calls.new (instantiated_all_is (state := State.mk _ _ _ _) (body := function.within done) (values := given.take done) (fun one inside => closed one (List.mem_of_mem_take inside)) (by simpa only [objects] using holds.later more) is) ?_
    intro placed more' placed_is
    round_does [body_is, eaten_is, given_is, read_beside, locals_read]
    refine Calls.new (dropped_is (state := State.mk _ _ _ _) (terms := given) done (by simpa only [objects, List.append_assoc] using hv.later (more ++ more')) (by omega)) ?_
    intro left more'' left_is
    round_does [read_beside, locals_read]
    refine Calls.new (apply_all_is (State.mk _ _ _ _) (by exact placed_is.later more'') (by exact left_is)) ?_
    intro all more''' all_is
    round_does [read_beside, locals_read]
    exact ⟨_, _, rfl, by simp only [objects, globals, world, List.append_assoc]; rfl, by rw [Term.given_all, still]; exact all_is⟩
  round_does [eaten_is, given_is, ↓(below _ _).calls]
  refine (count_is hv _ (by exact objects) _).mpr ?_
  round_does [eaten_is, ↓(below _ _).calls]
  refine ⟨fun short => ?_, fun long => finish (by omega)⟩
  obtain ⟨_, shape, facts⟩ := holds.read
  have facts := facts now objects
  generalize at_ : function.within done = inner at shape facts
  cases inner with
  | lambda domain body =>
    obtain ⟨next, deeper⟩ := Term.within_next at_ low
    obtain ⟨binder, d, b, rfl, hd, hb⟩ := shape
    round_does [body_is, eaten_is, facts, ↓(added _ _).calls]
    exact ⟨rest - 1, by omega, done + 1, by omega, deeper, b, by rw [next]; exact hb, rfl, by omega, given_is, globals, world, objects⟩
  | pi | apply | projection =>
    have out := finish (by rw [Term.within_last low (by simp [at_])]; omega)
    first | obtain ⟨_, _, _, rfl, _⟩ := shape | obtain ⟨_, _, rfl, _⟩ := shape
    round_does [body_is, eaten_is, facts]
    exact out
  | letIn =>
    have out := finish (by rw [Term.within_last low (by simp [at_])]; omega)
    obtain ⟨_, _, _, _, rfl, _⟩ := shape
    round_does [body_is, eaten_is, facts]
    exact out
  | constant =>
    have out := finish (by rw [Term.within_last low (by simp [at_])]; omega)
    obtain ⟨_, _, rfl, _⟩ := shape
    round_does [body_is, eaten_is, facts]
    exact out
  | large =>
    have out := finish (by rw [Term.within_last low (by simp [at_])]; omega)
    obtain ⟨_, _, rfl, _⟩ := shape
    round_does [body_is, eaten_is, facts]
    exact out
  | _ =>
    have out := finish (by rw [Term.within_last low (by simp [at_])]; omega)
    subst shape
    round_does [body_is, eaten_is, facts]
    exact out
rests_on apply_all_is
rests_on beta_is
end Language.Kernel
