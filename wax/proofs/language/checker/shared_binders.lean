/- What the recursors of a block share, as the kernel's `Making` keeps it: a type at the block's parameters, a type of the block at its indices, the indices and a value of it, what is to be shown of it. -/
import bound_locals
import recursing
import given_types
import eliminating
import replacing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)}

list_maps locals_varied local_list "Local" term_list "Term"

theorem Variables.of_each {objects : List Object} {entered : List (Int × Term)} {value : Value} (h : Each objects (Varies objects) (entered.map (·.1)) value) : Variables objects (entered.map (·.1)) value := h
/-- `variables`: what the binders' variables are. -/
theorem variables_goes {entered : List (Int × Term)} {l : Value} {state : State} (h : Beside world types s held state.objects) (bounds : Each ((s.by held).seen state.objects) (Binding ((s.by held).seen state.objects)) entered l) :
    Calls exported (key% "variables (list<Local>) -> list<Term>") [l] state (ComesBeside world types s held state fun _ objects value => AllHeld objects (variables_of entered) value ∧ Variables objects (entered.map (·.1)) value) := by
  obtain ⟨list, items, rfl, there, long, each⟩ := bounds
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  ending locals_varied (depth := 0) (Itemwise entered fun one objects value => Varies objects one.1 value) (Itemwise.lasts fun sees is => is.seen sees) (state := State.mk _ _ _ _) (by exact h) (by exact there) (by intro place item at_; simp at at_) (by
    rintro out results item types1 ⟨locals, _, _, _⟩ at_ h1 rfl rfl grown sees told
    have few : results.length < entered.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
    have one_is := List.getElem?_eq_getElem few
    obtain ⟨other, at_other, address, binder, d, v, rfl, there1, -, varies⟩ := each _ _ one_is
    cases at_.symm.trans at_other
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is (hide_sees (sees there1 (by nofun)) (by nofun)), List.lookup]
    exact ⟨types1, .here h1.stands, h1, told.next (fun sees is => is.seen sees) (fun is _ => is) one_is (varies.seen sees)⟩)
  rintro value _ ⟨types1, objects1, rfl, since1, h1, out, results, rfl, there1, long1, told⟩
  have varies : Variables ((s.by held).seen objects1) (entered.map (·.1)) (.object out) := .of_each (told.each (·.1) there1 (by omega) fun _ _ is => is)
  exact ⟨types1, objects1, rfl, since1, h1, by simpa [variables_of, Function.comp_def] using varies.held, varies⟩
rests_on variables_goes

variable {m : Making} {r : Nat} {fields : List (String × Value)}
theorem variables_of_closed {entered : List (Int × Term)} : ∀ value ∈ variables_of entered, value.loose = 0 := by
  intro value among
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp among
  rfl
/-- `with_parameters`. -/
theorem with_parameters_goes {t : Term} {x p : Value} {state : State} (h : Beside world types s held state.objects) (r_in : (r, .record "Making" fields) ∈ held) (p_is : fields.lookup "parameters" = some p)
    (bounds : Each ((s.by held).seen state.objects) (Binding ((s.by held).seen state.objects)) m.parameters p) (hx : Held ((s.by held).seen state.objects) t x) :
    Calls exported (key% "with_parameters (Making, Term) -> Term") [.object r, x] state (ComesBeside world types s held state fun _ objects value => Held objects (m.within t) value) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is (h.is r_in), p_is]
  onward variables_goes (state := State.mk _ _ _ _) (by exact h) (by exact bounds)
  rintro v _ ⟨types1, objects1, rfl, since1, h1, hv, -⟩
  straight []
  ending Beside.given_all (state := State.mk _ _ _ _) (by exact h1) variables_of_closed (by exact hx.seen since1.sees) (by exact hv)
  rintro value _ ⟨types2, objects2, rfl, since2, h2, made⟩
  exact ⟨types2, objects2, rfl, since1.then since2, h2, by simpa [Making.within, variables_of] using made⟩
rests_on with_parameters_goes
/-- Two lists of terms as one. -/
theorem terms_joined_goes {one other : List Term} {a b : Value} {state : State} (h : Beside world types s held state.objects) (ha : AllHeld ((s.by held).seen state.objects) one a) (hb : AllHeld ((s.by held).seen state.objects) other b) :
    Calls exported (key% "+ (list<Term>, list<Term>) -> list<Term>") [a, b] state (ComesBeside world types s held state fun _ objects value => AllHeld objects (one ++ other) value) := by
  obtain ⟨a, items, rfl, a_there, count, each⟩ := ha
  obtain ⟨b, items', rfl, b_there, count', each'⟩ := hb
  refine (term_list_joined state (hide_sees a_there (by nofun)) (hide_sees b_there (by nofun))).so ?_
  rintro _ _ ⟨more, out, rfl, rfl, high, there⟩
  obtain ⟨since1, h1⟩ := h.makes more
  refine ⟨types, _, rfl, since1, h1, out, _, rfl, h.stands.sees_new high there, by simp [count, count'], fun place term is => ?_⟩
  rw [List.getElem?_append] at is
  split at is
  · next low => obtain ⟨item, at_, held⟩ := each _ _ is; exact ⟨item, by rw [List.getElem?_append_left (by omega)]; exact at_, held.seen since1.sees⟩
  · next high => obtain ⟨item, at_, held⟩ := each' _ _ is; exact ⟨item, by rw [List.getElem?_append_right (by omega), count]; exact at_, held.seen since1.sees⟩
rests_on terms_joined_goes
/-- `type_applied`. -/
theorem type_applied_goes {place : Nat} {indices : List Term} {i t p : Value} {state : State} (h : Beside world types s held state.objects) (r_in : (r, .record "Making" fields) ∈ held) (t_is : fields.lookup "types" = some t) (p_is : fields.lookup "parameters" = some p)
    (standing : AllHeld ((s.by held).seen state.objects) m.types t) (bounds : Each ((s.by held).seen state.objects) (Binding ((s.by held).seen state.objects)) m.parameters p) (hi : AllHeld ((s.by held).seen state.objects) indices i) :
    Calls exported (key% "type_applied (Making, int, list<Term>) -> Term") [.object r, .int (1 + place), i] state (ComesBeside world types s held state fun _ objects value => place < m.types.length ∧ Held objects (m.type place indices) value) := by
  obtain ⟨list, items, rfl, there, count, each⟩ := standing
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is (h.is r_in), t_is]
  onward term_list_item (1 + place) (State.mk _ _ _ _) (by exact hide_sees there (by nofun))
  rintro item _ ⟨rfl, inside, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((1 : Int) + place - 1).toNat = place by omega] at item_at
  have low : place < m.types.length := by have := (List.getElem?_eq_some_iff.mp item_at).1; omega
  obtain ⟨item', at_, head⟩ := each _ _ (List.getElem?_eq_getElem low)
  cases item_at.symm.trans at_
  straight [part_is (h.is r_in), p_is]
  onward variables_goes (state := State.mk _ _ _ _) (by exact h) (by exact bounds)
  rintro v _ ⟨types1, objects1, rfl, since1, h1, hv, -⟩
  straight []
  onward terms_joined_goes (state := State.mk _ _ _ _) (by exact h1) (by exact hv) (by exact hi.seen since1.sees)
  rintro a _ ⟨types2, objects2, rfl, since2, h2, ha⟩
  straight []
  ending Beside.makes_term (state := State.mk _ _ _ _) (by exact h2) fun {seen} sees => apply_all_is seen ((head.seen (Sees.then since1.sees since2.sees)).seen sees) (ha.seen sees)
  rintro value _ ⟨types3, objects3, rfl, since3, h3, made⟩
  exact ⟨types3, objects3, rfl, since1.then (since2.then since3), h3, low, by simpa [Making.type, List.getElem?_eq_getElem low] using made⟩
rests_on type_applied_goes
/-- `motive_applied`. -/
theorem motive_applied_goes {place : Nat} {indices : List Term} {of : Term} {i x q : Value} {state : State} (h : Beside world types s held state.objects) (r_in : (r, .record "Making" fields) ∈ held) (q_is : fields.lookup "motives" = some q)
    (bounds : Each ((s.by held).seen state.objects) (Binding ((s.by held).seen state.objects)) m.motives q) (hi : AllHeld ((s.by held).seen state.objects) indices i) (hx : Held ((s.by held).seen state.objects) of x) :
    Calls exported (key% "motive_applied (Making, int, list<Term>, Term) -> Term") [.object r, .int (1 + place), i, x] state (ComesBeside world types s held state fun _ objects value => place < m.motives.length ∧ Held objects (m.motive place indices of) value) := by
  obtain ⟨list, items, rfl, there, count, each⟩ := bounds
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is (h.is r_in), q_is]
  onward local_list_item (1 + place) (State.mk _ _ _ _) (by exact hide_sees there (by nofun))
  rintro item _ ⟨rfl, inside, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((1 : Int) + place - 1).toNat = place by omega] at item_at
  have low : place < m.motives.length := by have := (List.getElem?_eq_some_iff.mp item_at).1; omega
  obtain ⟨item', at_, address, binder, d, v, rfl, there1, -, varies⟩ := each _ _ (List.getElem?_eq_getElem low)
  cases item_at.symm.trans at_
  straight [part_is (hide_sees there1 (by nofun)), List.lookup]
  obtain ⟨since1, h1⟩ := h.makes [.list [x]]
  have one : AllHeld ((s.by held).seen (state.objects ++ [.list [x]])) [of] (.object state.objects.length) := ⟨state.objects.length, [x], rfl, h.stands.sees_new (Nat.le_refl _) (by simp), rfl, fun place term is => by
    obtain _ | place := place
    · cases is; exact ⟨x, rfl, hx.seen since1.sees⟩
    · simp at is⟩
  onward terms_joined_goes (state := State.mk _ _ _ _) (by exact h1) (by exact hi.seen since1.sees) (by exact one)
  rintro a _ ⟨types2, objects2, rfl, since2, h2, ha⟩
  straight []
  ending Beside.makes_term (state := State.mk _ _ _ _) (by exact h2) fun {seen} sees => apply_all_is seen ((varies.held.seen (Sees.then since1.sees since2.sees)).seen sees) (ha.seen sees)
  rintro value _ ⟨types3, objects3, rfl, since3, h3, made⟩
  exact ⟨types3, objects3, rfl, since1.then (since2.then since3), h3, low, by simpa [Making.motive, variables_of, List.getElem?_eq_getElem low] using made⟩
rests_on motive_applied_goes
end Language.Kernel
