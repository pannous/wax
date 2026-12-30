/- Two lists compared item by item, where each comparison may change what the checker keeps. -/
import bounds
import unfolding
import adding
import lists
import reducing
import making
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-! ### Every item of a list of ints -/

/-- What a test of the item after `done` ones leaves: one more is done where it says yes. -/
def Tested (kept : Nat → List Object → Prop) (done : Nat) (state : State) (value : Value) (after : State) : Prop :=
  ∃ (yes : Bool) (objects : List Object), value = .truth yes ∧ after = { state with objects := objects } ∧ kept (if yes then done + 1 else done) objects
/-- What `all` leaves: with a yes, all are done. -/
def Passed (kept : Nat → List Object → Prop) (count : Nat) (state : State) (value : Value) (after : State) : Prop :=
  ∃ (yes : Bool) (done : Nat) (objects : List Object), value = .truth yes ∧ after = { state with objects := objects } ∧ kept done objects ∧ (yes = true → done = count)
macro "finding% " name:str : term => `(variable% $name ∈ "index_where (list<int>, (int) -> bool) -> position")
theorem all_ints {depth list : Nat} {items : List Value} {key : String} {held : List (String × Value)} {kept : Nat → List Object → Prop} {state : State} (there : ∀ done objects, kept done objects → objects[list]? = some (.list items))
    (each : ∀ less, less < depth → ∀ done item (now : State), items[done]? = some item → kept done now.objects → now.globals = state.globals → now.world = state.world → Calls (checking less) key [item] now (Right (Tested kept done now)) held)
    (start : kept 0 state.objects) :
    Calls (checking depth) (key% "all (list<int>, (int) -> bool) -> bool") [.object list, .function key held] state (Right (Passed kept items.length state)) := by
  refine Calls.right (function := function% "all (list<int>, (int) -> bool) -> bool") (by known) (by known) (by rfl) fun before whole => ?_
  have inverse (less : Nat) (low : less < before) (done : Nat) (item : Value) (now : State) (at_ : items[done]? = some item) (is : kept done now.objects) (g : now.globals = state.globals) (w : now.world = state.world) :
      Calls (checking less) (key% "λ (fn λ<(int) -> bool>, int) -> bool" ∈ "all (list<int>, (int) -> bool) -> bool") [item] now (Right fun value after => ∃ (yes : Bool) (objects : List Object), value = .truth !yes ∧ after = { now with objects := objects } ∧ kept (if yes then done + 1 else done) objects)
        [(variable% "fits" ∈ "all (list<int>, (int) -> bool) -> bool", .function key held)] := by
    refine Calls.right (function := _) (by known) (by known) (by rfl) fun last _ => ?_
    straight []
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    onward each last (by omega) done item (State.mk _ _ _ _) at_ (by exact is) g w
    rintro _ _ ⟨yes, objects, rfl, rfl, is⟩
    straight [↓(inverted _).calls]
    exact is
  have searched (locals : List (String × Value)) : Calls (checking before) (key% "index_where (list<int>, (int) -> bool) -> position") [.object list, .function (key% "λ (fn λ<(int) -> bool>, int) -> bool" ∈ "all (list<int>, (int) -> bool) -> bool") [(variable% "fits" ∈ "all (list<int>, (int) -> bool) -> bool", .function key held)]]
      (State.mk locals state.globals state.objects state.world)
      (Right fun value after => ∃ (found : Int) (done : Nat) (objects : List Object), value = .int found ∧ after = State.mk locals state.globals objects state.world ∧ kept done objects ∧ (found = 0 → done = items.length)) := by
    refine Calls.right (function := function% "index_where (list<int>, (int) -> bool) -> position") (by known) (by known) (by rfl) fun last _ => ?_
    straight []
    refine Meets.turns (fun now => ∃ (done : Nat) (objects : List Object), now.objects = objects ∧ now.globals = state.globals ∧ now.world = state.world ∧ now.read (finding% "at") = some (.int done) ∧ now.read (finding% "xs") = some (.object list) ∧
      now.read (finding% "fits") = some (.function (key% "λ (fn λ<(int) -> bool>, int) -> bool" ∈ "all (list<int>, (int) -> bool) -> bool") [(variable% "fits" ∈ "all (list<int>, (int) -> bool) -> bool", .function key held)]) ∧ kept done objects ∧ done ≤ items.length) ?_ _
      ⟨0, _, rfl, rfl, rfl, by reads, by reads, by reads, start, by omega⟩
    rintro ⟨locals, _, _, _⟩ ⟨done, objects, rfl, rfl, rfl, at_is, xs_is, fits_is, is, few⟩
    have listed := there _ _ is
    turning [at_is, xs_is, fits_is]
    refine (int_list_count _ (by exact listed) _).mpr ?_
    turning [↓(below _ _).calls, ↓(added _ _).calls, at_is, xs_is, fits_is]
    refine ⟨fun inside => ?_, fun over => by have all : done = items.length := (by omega); subst all; exact is⟩
    onward int_list_item _ _ (by exact listed)
    rintro item _ ⟨rfl, -, at_item⟩
    have at_item := at_item (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega] at at_item
    turning [at_is, xs_is, fits_is]
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    onward inverse last (by omega) done item (State.mk _ _ _ _) at_item (by exact is) rfl rfl
    rintro _ _ ⟨yes, objects, rfl, rfl, is⟩
    cases yes
    · turning [read_made, write_made]
      exact ⟨done, by simpa using is, by omega⟩
    · turning [read_made, write_made]
      exact ⟨done + 1, by simp, xs_is, fits_is, by simpa using is, by omega⟩
  straight []
  onward searched _
  rintro _ _ ⟨found, done, objects, rfl, rfl, is, whole⟩
  straight [↓(same_ints _ _).calls]
  exact ⟨_, done, objects, rfl, rfl, is, by simpa using whole⟩

/-- The ints from 1 to a count, as `(1) .. count + 1` lists them. -/
theorem counted_item (count done : Nat) (item : Value) (is : (ints 1 count)[done]? = some item) : done < count ∧ item = .int (done + 1) := by
  have low := (List.getElem?_eq_some_iff.mp is).1
  simp [ints] at low is
  obtain ⟨place, is, rfl⟩ := is
  rw [List.getElem?_range low] at is; cases is
  exact ⟨low, by congr 1; omega⟩

/-! ### Lists of levels and of terms -/

section
variable {world : World} {types : List Term} {s : Site}
macro "leveling% " name:str : term => `(variable% $name ∈ "pairwise (list<Level>, list<Level>, (Level, Level) -> bool) -> bool")
/-- Lists of levels compared: yes only where they are as long and each level is the same as the other's. -/
theorem levels_paired (depth : Nat) {as bs : List Level} {x y : Value} {key : String} {held : List (String × Value)} (state : State) (hx : Items state.objects (as.map Level.held) x) (hy : Items state.objects (bs.map Level.held) y)
    (each : ∀ less (a b : Level) (now : State), Calls (checking less) key [a.held, b.held] now (Right (Yes (a.Same b) now)) held) :
    Calls (checking depth) (key% "pairwise (list<Level>, list<Level>, (Level, Level) -> bool) -> bool") [x, y, .function key held] state
      (Right (Yes (as.length = bs.length ∧ ∀ (place : Nat) one other, as[place]? = some one → bs[place]? = some other → one.Same other) state)) := by
  refine Calls.right (function := function% "pairwise (list<Level>, list<Level>, (Level, Level) -> bool) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  refine (count_levels _ _ _ hx _ (by rfl) _).mpr ?_
  straight []
  refine (count_levels _ _ _ hy _ (by rfl) _).mpr ?_
  straight [↓(same_ints _ _).calls]
  refine ⟨fun long => ?_, fun _ => ⟨_, [], rfl, by simp, by simp⟩⟩
  have long : as.length = bs.length := by omega
  refine (count_levels _ _ _ hx _ (by rfl) _).mpr ?_
  straight [↓(added _ _).calls, ↓(subtracted _ _).calls]
  refine (ranged _ _ _ _).mpr ?_
  straight []
  onward (range_list 1 as.length as.length (by omega) (State.mk _ _ _ _) state.objects.length (by simp [Ranges])).fresh
  rintro _ _ ⟨more, rfl, list, rfl, there⟩
  straight []
  refine Calls.go (all_ints (kept := fun done objects => ∃ more', objects = state.objects ++ more' ∧ objects[list]? = some (.list (ints 1 as.length)) ∧ ∀ place < done, ∀ one other, as[place]? = some one → bs[place]? = some other → one.Same other)
    (fun _ _ is => is.choose_spec.2.1) ?each ?start) ?easy ?post
  case easy => easily
  case start => exact ⟨_, List.append_assoc .., there, by nofun⟩
  case each =>
    rintro less _ done item ⟨locals, _, _, _⟩ at_ ⟨more', rfl, listed, before⟩ rfl rfl
    obtain ⟨low, rfl⟩ := counted_item _ _ _ at_
    refine Calls.right (function := _) (by known) (by known) (by rfl) fun last _ => ?_
    straight []
    refine (pick_level _ _ _ (hx.later more') done as[done].held (by simp [low]) _ (by rfl) _).mpr ?_
    straight []
    refine (pick_level _ _ _ (hy.later more') done bs[done].held (by simp [long ▸ low]) _ (by rfl) _).mpr ?_
    straight []
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    refine Calls.ends_so (each _ _ _ _) ?_
    rintro _ _ ⟨yes, others, rfl, rfl, means⟩
    refine ⟨yes, _, rfl, rfl, more' ++ others, by simp, kept _ listed, fun place less one other a b => ?_⟩
    cases yes with
    | false => exact before place (by simpa using less) one other a b
    | true =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using less) with less | rfl
      · exact before place less one other a b
      · obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp a; obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp b; exact means rfl
  case post =>
    rintro _ _ ⟨yes, done, _, rfl, rfl, ⟨more', rfl, _, all⟩, whole⟩
    straight []
    refine ⟨yes, more', rfl, rfl, fun is => ⟨long, fun place one other a b => all place ?_ one other a b⟩⟩
    rw [whole is]; simpa [ints] using (List.getElem?_eq_some_iff.mp a).1

/-- Two lists of terms the rules make equal, item by item. -/
def AllEqual (world : World) (types : List Term) (as bs : List Term) : Prop := as.length = bs.length ∧ ∀ (place : Nat) one other, as[place]? = some one → bs[place]? = some other → Equal world (typedBy types) one other
theorem AllEqual.applied {hypotheses : List Term} : ∀ {as bs : List Term} {one other : Term}, AllEqual world hypotheses as bs → Equal world (typedBy hypotheses) one other → Equal world (typedBy hypotheses) (one.applied as) (other.applied bs)
  | [], [], _, _, _, is => is
  | a :: as, b :: bs, one, other, ⟨long, each⟩, is => by
    have rest : AllEqual world hypotheses as bs := ⟨by simpa using long, fun place x y hx hy => each (place + 1) x y (by simpa using hx) (by simpa using hy)⟩
    exact rest.applied (one := .apply one a) (other := .apply other b) (.apply is (each 0 a b rfl rfl))
  | [], _ :: _, _, _, ⟨long, _⟩, _ => by simp at long
  | _ :: _, [], _, _, ⟨long, _⟩, _ => by simp at long
/-- Lists of terms compared by a function that keeps to the rules. -/
theorem pairwise_terms (depth : Nat) {as bs : List Term} {x y : Value} {key : String} {held : List (String × Value)} {state : State} (h : Stands world types s state.objects) (hx : AllHeld (s.seen state.objects) as x) (hy : AllHeld (s.seen state.objects) bs y)
    (each : ∀ less, less < depth → ∀ {types' : List Term} {now : State} {a b : Term} {u v : Value}, Since world types s state.objects types' now.objects → now.globals = state.globals → a ∈ as → b ∈ bs → Held (s.seen now.objects) a u → Held (s.seen now.objects) b v →
      Calls (checking less) key [u, v] now (Comes world types' s now (Equals world a b)) held) :
    Calls (checking depth) (key% "pairwise (list<Term>, list<Term>, (Term, Term) -> bool) -> bool") [x, y, .function key held] state
      (Comes world types s state fun types _ value => ∃ yes, value = .truth yes ∧ (yes = true → AllEqual world types as bs)) := by
  obtain ⟨one, xs, rfl, one_there, one_long, one_each⟩ := hx
  obtain ⟨two, ys, rfl, two_there, two_long, two_each⟩ := hy
  have raw_one := hide_sees one_there (by nofun)
  have raw_two := hide_sees two_there (by nofun)
  refine Calls.right (function := function% "pairwise (list<Term>, list<Term>, (Term, Term) -> bool) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  refine (term_list_count _ (by exact raw_one) _).mpr ?_
  straight []
  refine (term_list_count _ (by exact raw_two) _).mpr ?_
  straight [↓(same_ints _ _).calls]
  refine ⟨fun long => ?_, fun _ => ⟨types, .here h⟩⟩
  have long : as.length = bs.length := by omega
  refine (term_list_count _ (by exact raw_one) _).mpr ?_
  straight [↓(added _ _).calls, ↓(subtracted _ _).calls]
  rw [one_long]
  refine (ranged _ _ _ _).mpr ?_
  straight []
  have ranges := h.beside [.record "Range" [("from", .int 1), ("last", .int as.length)]]
  onward ranges.stands.makes (state := State.mk _ _ _ _) (range_list 1 as.length as.length (by omega) (State.hiding s.own _) state.objects.length (by exact h.fresh _)) fun sees items => items.seen sees
  rintro _ _ ⟨types1, objects1, rfl, since1, list, rfl, there⟩
  straight []
  refine Calls.go (all_ints (kept := fun done objects => ∃ types', Since world types s state.objects types' objects ∧ objects[list]? = some (.list (ints 1 as.length)) ∧ (s.seen objects)[list]? = some (.list (ints 1 as.length)) ∧
      ∀ place < done, ∀ one other, as[place]? = some one → bs[place]? = some other → Equal world (typedBy types') one other)
    (fun _ _ is => is.choose_spec.2.1) ?each ?start) ?easy ?post
  case easy => easily
  case start => exact ⟨types1, ranges.then since1, hide_sees there (by nofun), there, by nofun⟩
  case each =>
    rintro less _ done item ⟨locals, _, _, _⟩ at_ ⟨types', since, listed, seen, before⟩ rfl rfl
    obtain ⟨low, rfl⟩ := counted_item _ _ _ at_
    refine Calls.right (function := _) (by known) (by known) (by rfl) fun last _ => ?_
    obtain ⟨u, u_at, hu⟩ := one_each done as[done] (by simp [low])
    obtain ⟨v, v_at, hv⟩ := two_each done bs[done] (by simp [long ▸ low])
    straight []
    onward term_list_item _ _ (by exact hide_sees (since.sees one_there (by nofun)) (by nofun))
    rintro _ _ ⟨rfl, -, is⟩
    have is := is (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega, u_at] at is
    obtain rfl := Option.some.inj is
    straight []
    onward term_list_item _ _ (by exact hide_sees (since.sees two_there (by nofun)) (by nofun))
    rintro _ _ ⟨rfl, -, is⟩
    have is := is (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega, v_at] at is
    obtain rfl := Option.some.inj is
    straight []
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    refine Calls.ends_so (each last (by omega) (now := State.mk _ _ _ _) (by exact since) rfl (List.getElem_mem _) (List.getElem_mem _) (hu.seen since.sees) (hv.seen since.sees)) ?_
    rintro _ _ ⟨types'', objects, rfl, next, yes, rfl, means⟩
    have seen := next.sees seen (by nofun)
    refine ⟨yes, objects, rfl, rfl, types'', since.then next, hide_sees seen (by nofun), seen, fun place less one other a b => ?_⟩
    cases yes with
    | false => exact next.later (before place (by simpa using less) one other a b)
    | true =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using less) with less | rfl
      · exact next.later (before place less one other a b)
      · obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp a; obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp b; exact means rfl
  case post =>
    rintro _ _ ⟨yes, done, objects, rfl, rfl, ⟨types', since, _, _, all⟩, whole⟩
    straight []
    refine ⟨types', since, fun is => ⟨long, fun place one other a b => all place ?_ one other a b⟩⟩
    rw [whole is]; simpa [ints] using (List.getElem?_eq_some_iff.mp a).1
end
rests_on all_ints
rests_on pairwise_terms
end Language.Kernel
