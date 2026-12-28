/- A type's binders gone into for a recursor: the kernel's `entered` and `opened`. -/
import enclosing
import parametered
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)}

list_extended local_list "Local"

theorem local_made (a b c : Value) (state : State) (post : Post) : Calls exported (key% "Local (text, Term, Term) -> Local") [a, b, c] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Local" [("binder", a), ("domain", b), ("variable", c)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
/-- `entered`: a variable supposed, beside its type and the binder it is to become. -/
theorem Beside.enters_local {type : Term} {x : Value} (binder : String) {state : State} (h : Beside world types s held state.objects) (hx : Held ((s.by held).seen state.objects) type x) (fits : Fit world types 0 type) :
    Calls exported (key% "entered (Checker, text, Term) -> Local") [.object s.checker, .text binder, x] state (ComesBeside world types s held state fun types' objects value =>
      ∃ id, typedBy types id = none ∧ Binding objects (id, type) value ∧ Fit world types' 0 (.free id) ∧ typedBy types' id = some type ∧ ∀ terms : List Term, (∀ term ∈ terms, term.Known types) → Fresh (typedBy types') id type terms) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward Beside.supposed binder (state := State.mk _ _ _ _) (by exact h) (by exact hx) fits
  rintro v _ ⟨types1, objects1, rfl, since1, h1, id, new, varies, free, known, fresh⟩
  straight [↓local_made]
  obtain ⟨since2, h2⟩ := h1.makes [.record "Local" [("binder", .text binder), ("domain", x), ("variable", v)]]
  exact ⟨types1, since1.then since2, h2, id, new, ⟨_, binder, x, v, rfl, h1.stands.sees_new (Nat.le_refl _) (by simp), hx.seen (Sees.then since1.sees since2.sees), varies.seen since2.sees⟩, free, known, fresh⟩
rests_on Beside.enters_local

macro "opening% " name:str : term => `(variable% $name ∈ "opened (Checker, Term, int) -> Opened")
/-- A type opened: its binders, as many as are asked for or all it has, and what is left in them. -/
def OpensUp (world : World) (types : List Term) (term : Term) (count : Nat) (types' : List Term) (objects : List Object) (value : Value) : Prop := ∃ entered rest address l y, value = .object address ∧ objects[address]? = some (.record "Opened" [("binders", l), ("rest", y)]) ∧
  Entrance world types types' term entered rest ∧ entered.length ≤ count ∧ (entered.length < count → ∀ domain body, rest ≠ .pi domain body) ∧ Each objects (Binding objects) entered l ∧ Held objects rest y
/-- What stands in the loop. -/
def OpeningUp (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (r count : Nat) (term : Term) (state : State) (objects : List Object) (left : Nat) (now : State) : Prop :=
  ∃ types' objects' entered rest value items, Since world types (s.with (r :: held.map Prod.fst)) objects types' objects' ∧ now.objects = objects' ∧ now.globals = state.globals ∧ now.world = state.world ∧
    now.read (opening% "c") = some (.object s.checker) ∧ now.read (opening% "binders") = some (.object r) ∧ now.read (opening% "rest") = some value ∧ now.read (opening% "count") = some (.int count) ∧
    Beside world types' s ((r, .list items) :: held) objects' ∧ Held ((s.with (r :: held.map Prod.fst)).seen objects') rest value ∧ Entrance world types types' term entered rest ∧ entered.length + left = count ∧ items.length = entered.length ∧
    ∀ (place : Nat) one, entered[place]? = some one → ∃ item, items[place]? = some item ∧ Binding ((s.with (r :: held.map Prod.fst)).seen objects') one item

theorem opened_goes {term : Term} {x : Value} {count : Nat} {state : State} (h : Beside world types s held state.objects) (hx : Held ((s.by held).seen state.objects) term x) (fits : Fit world types 0 term) :
    Calls exported (key% "opened (Checker, Term, int) -> Opened") [.object s.checker, x, .int count] state (ComesBeside world types s held state (OpensUp world types term count)) := by
  have made (a b : Value) (state : State) (post : Post) : Calls exported (key% "Opened (list<Local>, Term) -> Opened") [a, b] state post ↔
      post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Opened" [("binders", a), ("rest", b)]] } := by
    refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    body_does
  obtain ⟨locals0, globals, objects, output⟩ := state
  have since1 := Since.here h.stands
  have h2 := h.more [.list []] (place := objects.length) (object := .list []) (Nat.le_refl _) (by simp) (by nofun)
  have sees2 : Sees ((s.by held).seen objects) ((s.with ([objects.length] ++ held.map Prod.fst)).seen (objects ++ [.list []])) := Site.with_more (by simp) _
  have beyond {types' : List Term} {objects' : List Object} (next : Since world types (s.with ([objects.length] ++ held.map Prod.fst)) (objects ++ [.list []]) types' objects') : Since world types (s.by held) objects types' objects' := since1.beyond (news := [objects.length]) (more := [.list []]) (by simp) next
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  generalize objects.length = r at h2 sees2 beyond ⊢
  generalize objects ++ [Object.list []] = objects2 at h2 sees2 beyond ⊢
  have finish : ∀ {types' : List Term} {objects' : List Object} {entered : List (Int × Term)} {rest : Term} {value : Value} {items : List Value}, Since world types (s.with (r :: held.map Prod.fst)) objects2 types' objects' → Beside world types' s ((r, .list items) :: held) objects' →
      Held ((s.with (r :: held.map Prod.fst)).seen objects') rest value → Entrance world types types' term entered rest → entered.length ≤ count → (entered.length < count → ∀ domain body, rest ≠ .pi domain body) → items.length = entered.length →
      (∀ (place : Nat) one, entered[place]? = some one → ∃ item, items[place]? = some item ∧ Binding ((s.with (r :: held.map Prod.fst)).seen objects') one item) →
      ∃ types'', Since world types (s.by held) objects types'' (objects' ++ [.record "Opened" [("binders", .object r), ("rest", value)]]) ∧ Beside world types'' s held (objects' ++ [.record "Opened" [("binders", .object r), ("rest", value)]]) ∧
        OpensUp world types term count types'' ((s.by held).seen (objects' ++ [.record "Opened" [("binders", .object r), ("rest", value)]])) (.object objects'.length) := by
    intro types' objects' entered rest value items since3 h3 hv entrance few ends long each
    have dropped := h3.drops (news := [_])
    obtain ⟨since4, h4⟩ := dropped.makes [.record "Opened" [("binders", .object r), ("rest", value)]]
    have narrow : Sees ((s.with (r :: held.map Prod.fst)).seen objects') ((s.by held).seen objects') := Site.with_sees (fun _ is => List.mem_cons_of_mem _ is)
    have sees : Sees _ _ := Sees.then narrow since4.sees
    exact ⟨types', (beyond since3).then since4, h4, entered, rest, _, .object r, value, rfl, dropped.stands.sees_new (Nat.le_refl _) (by simp), entrance, few, ends,
      ⟨r, items, rfl, since4.sees (h3.outside (news := [_]) List.mem_cons_self) (by nofun), long, fun place one is => let ⟨item, is, bound⟩ := each place one is; ⟨item, is, bound.seen sees⟩⟩, hv.seen sees⟩
  refine Meets.loop (OpeningUp world types s held r count term (State.mk locals0 globals objects output) objects2) ?_ count _
      ⟨types, _, [], term, x, [], .here h2.stands, rfl, rfl, rfl, by reads, by reads, by reads, by reads, h2, hx.seen sees2, ⟨.rest, by simp, by simp, fits⟩, by simp, rfl, by simp⟩
  rintro left ⟨locals, _, _, _⟩ ⟨types3, objects3, entered, rest, value, items, since3, rfl, rfl, rfl, c_is, binders_is, rest_is, count_is, h3, hv, entrance, long, count', bound⟩
  turning [binders_is, count_is]
  refine (local_list_count _ (by exact h3.is List.mem_cons_self) _).mpr ?_
  turning [binders_is, count_is, ↓(below _ _).calls]
  refine ⟨fun less => ?_, fun more => ?_⟩
  · have hv' := hv
    obtain ⟨shape, shaped, reads, -⟩ := held_reads hv
    have reads := fun locals globals output => reads (State.mk locals globals _ output) hide_sees
    cases rest with
    | pi domain body =>
      obtain ⟨binder, y, z, rfl, hy, hz⟩ := shaped
      turning [rest_is, reads, c_is]
      onward Beside.enters_local binder (state := State.mk _ _ _ _) (by exact h3) (by exact hy) entrance.fits.1
      rintro inside _ ⟨types4, objects4, rfl, since4, h4, id, new, bound4, free, known, fresh⟩
      have fresh := fresh [body] (by simpa using entrance.fits.2.known)
      obtain ⟨sinceA, hA⟩ := h4.makes [.list [inside]]
      have r_low := (List.getElem?_eq_some_iff.mp (h4.is List.mem_cons_self)).1
      have b_reads : ∀ objects globals world, (State.mk locals globals objects world).read (opening% "binders") = some (.object r) := fun _ _ _ => binders_is
      turning [b_reads, read_made, write_made]
      onward local_list_extended (State.mk _ _ _ _) (a := r) (Nat.ne_of_lt r_low) (by exact hA.is List.mem_cons_self) (by exact List.getElem?_concat_length)
      rintro _ _ ⟨rfl, rfl⟩
      obtain ⟨sinceB, hB⟩ := hA.changes_at [] (.list (items ++ [inside])) (by nofun)
      rw [List.nil_append] at hB
      have sinceC := sinceA.then sinceB
      have boundC := bound4.seen sinceC.sees
      turning [State.listed]
      generalize (objects4 ++ [Object.list [inside]]).set r _ = objects5 at sinceC hB boundC ⊢
      have onto := since4.then sinceC
      have boundC' := boundC
      obtain ⟨at_, binder', d, v, rfl, there, hd, varies⟩ := boundC'
      turning [read_made, write_made, part_is (hide_sees there (by nofun)), List.lookup]
      onward Beside.placed (state := State.mk _ _ _ _) (by exact hB) rfl (by exact hz.seen onto.sees) (by exact varies.held)
      rintro w _ ⟨types6, objects6, rfl, since6, h6, hw⟩
      turning [read_made, write_made]
      have unseen : typedBy types id = none := by
        rcases before : typedBy types id with _ | type
        · rfl
        · exact absurd ((beyond since3).extends before) (by rw [new]; nofun)
      have apart_ : ∀ one ∈ entered, one.1 ≠ id := by
        rintro one within rfl
        exact absurd (entrance.news one within).2 (by rw [new]; nofun)
      have last := sinceC.then since6
      have all := onto.then since6
      refine ⟨left - 1, by omega, types6, objects6, entered ++ [(id, domain)], _, w, items ++ [.object at_], since3.then all, rfl, rfl, rfl, by carried c_is, by carried binders_is, by simp [State.read, State.write, lookup_replaced], by carried count_is, h6, hw,
        ⟨(entrance.opens.later all.extends).more (last.extends known) (fresh.later last.extends), ?_, fun one among => ?_, Fit.placed (values := [.free id]) (by simpa using last.fits free) (by simpa using all.fits entrance.fits.2)⟩, by simp; omega, by simp [count'], fun place one at_one => ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨entrance.apart, by simp, fun a in_ b in' => ?_⟩
        obtain ⟨one, among, rfl⟩ := List.mem_map.mp in_
        obtain rfl : b = id := by simpa using in'
        exact apart_ one among
      · rcases List.mem_append.mp among with among | among
        · exact ⟨(entrance.news one among).1, all.extends (entrance.news one among).2⟩
        · obtain rfl : one = (id, domain) := by simpa using among
          exact ⟨unseen, last.extends known⟩
      · rcases Nat.lt_or_ge place entered.length with low | high
        · rw [List.getElem?_append_left low] at at_one
          obtain ⟨item, at_item, is⟩ := bound place one at_one
          exact ⟨item, by rw [List.getElem?_append_left (by omega)]; exact at_item, is.seen all.sees⟩
        · have low := (List.getElem?_eq_some_iff.mp at_one).1
          obtain rfl : place = entered.length := by simp at low; omega
          obtain rfl : (id, domain) = one := by simpa using at_one
          exact ⟨_, by simp [← count'], boundC.seen since6.sees⟩
    | _ =>
      simp only [Shaped] at shaped
      first
        | subst shaped
        | obtain ⟨_, _, rfl, _⟩ := shaped
        | obtain ⟨_, _, _, rfl, _⟩ := shaped
        | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
      turning [rest_is, reads, binders_is, ↓on_value_left, ↓on_rounds_left, ↓made]
      exact finish since3 h3 hv' entrance (by omega) (fun _ => by nofun) count' bound
  · turning [rest_is, binders_is, ↓made]
    exact finish since3 h3 hv entrance (by omega) (fun few => absurd few (by omega)) count' bound
rests_on opened_goes
end Language.Kernel
