/- The parameters the types of a block share, taken from the first header: the kernel's `parameters_entered`. -/
import mapped
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site}

list_extended term_list "Term"

/-- One binder more gone into. -/
theorem Opens.more {hypotheses : Hypotheses} {term domain body : Term} {entered : List (Int × Term)} {key : Int} (h : Opens hypotheses term entered (.pi domain body)) (known : hypotheses key = some domain) (fresh : Fresh hypotheses key domain [body]) :
    Opens hypotheses term (entered ++ [(key, domain)]) (body.read key) := by
  generalize is : Term.pi domain body = rest at h
  induction h with
  | rest => subst is; exact .binder known fresh .rest
  | binder known' fresh' _ ih => exact .binder known' fresh' (ih is)
/-- `binder_entered`, beside objects that change. -/
theorem Beside.enters_one {held : List (Nat × Object)} {state : State} {term : Term} {x : Value} (h : Beside world types s held state.objects) (hx : Held ((s.by held).seen state.objects) term x) (fits : Fit world types 0 term) :
    Calls exported (key% "binder_entered (Checker, Term) -> Entered?") [.object s.checker, x] state (ComesBeside world types s held state (Inwards world types term)) :=
  h.goes fun places stands sees => binder_entered_comes (s := s.with places) stands (hx.seen sees) fits

macro "shares% " name:str : term => `(variable% $name ∈ "parameters_entered (Checker, InductiveBlock) -> list<Term>")
/-- Variables made since these types, each of its type, which open the term. -/
structure Entrance (world : World) (types types' : List Term) (term : Term) (entered : List (Int × Term)) (rest : Term) : Prop where
  opens : Opens (typedBy types') term entered rest
  apart : (entered.map (·.1)).Nodup
  news : ∀ one ∈ entered, typedBy types one.1 = none ∧ typedBy types' one.1 = some one.2
  fits : Fit world types' 0 rest
/-- What stands in the loop. -/
def Sharing (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (r : Nat) (term : Term) (written first : Value) (state : State) (objects : List Object) (base : List Term) (done : Nat) (now : State) : Prop :=
  ∃ types' objects' entered rest value items, Since world base (s.with (r :: held.map Prod.fst)) objects types' objects' ∧ now.objects = objects' ∧ now.globals = state.globals ∧ now.world = state.world ∧
    now.read (shares% "c") = some (.object s.checker) ∧ now.read (shares% "block") = some written ∧ now.read (shares% "first") = some first ∧ now.read (shares% "entered") = some (.object r) ∧ now.read (shares% "rest") = some value ∧ now.read (shares% "first·") = some (.int 1) ∧
    Beside world types' s ((r, .list items) :: held) objects' ∧ Held ((s.with (r :: held.map Prod.fst)).seen objects') rest value ∧ Entrance world types types' term entered rest ∧ entered.length = done ∧ items.length = done ∧
    ∀ (place : Nat) one, entered[place]? = some one → ∃ item, items[place]? = some item ∧ Varies ((s.with (r :: held.map Prod.fst)).seen objects') one.1 item

theorem parameters_entered_goes (depth : Nat) {held : List (Nat × Object)} {block : WrittenBlock} {w : Value} {state : State} (h : Beside world types s held state.objects)
    (writes : Writes ((s.by held).seen state.objects) block w) (fits : ∀ type ∈ block.types, Fit world types 0 type.type) :
    Calls (checking depth) (key% "parameters_entered (Checker, InductiveBlock) -> list<Term>") [.object s.checker, w] state
      (ComesBeside world types s held state fun types' objects value => ∃ first entered rest, block.types[0]? = some first ∧ Entrance world types types' first.type entered rest ∧ entered.length = block.parameters ∧ Variables objects (entered.map (·.1)) value) := by
  obtain ⟨written, levels, list_, rfl, there, list, items, rfl, listed, long, each⟩ := writes
  obtain ⟨headline, heads⟩ : ∃ t, Gives exported (key% "ENUM_HEADER () -> text") [] (.text t) := ⟨"enum header", by word_does []⟩
  refine Calls.right (function := function% "parameters_entered (Checker, InductiveBlock) -> list<Term>") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [fun name locals => part_is (hide_sees there (by nofun)) (State.mk locals state.globals state.objects state.world) name rfl, List.lookup]
  onward family_list_item _ _ (by exact hide_sees listed (by nofun))
  rintro item _ ⟨rfl, inside, item_at⟩
  have item_at := item_at (by omega)
  simp only [Int.reduceSub, Int.toNat_zero] at item_at
  obtain ⟨first, first_is_⟩ : ∃ first, block.types[0]? = some first := by
    have := (List.getElem?_eq_some_iff.mp item_at).1
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨other, at_other, address, name, x, cases_, rfl, there', hx, -⟩ := each 0 first first_is_
  cases item_at.symm.trans at_other
  have fits := fits _ (List.mem_of_getElem? first_is_)
  have typed {objects : List Object} (sees : Sees ((s.by held).seen state.objects) objects) := fun name locals => part_is (sees there' (by nofun)) (State.mk locals state.globals objects state.world) name rfl
  have wrote {objects : List Object} (sees : Sees ((s.by held).seen state.objects) objects) := fun name locals => part_is (sees there (by nofun)) (State.mk locals state.globals objects state.world) name rfl
  straight [typed hide_sees, List.lookup]
  have since1 := Since.here h.stands
  have h2 := h.more [.list []] (place := state.objects.length) (object := .list []) (Nat.le_refl _) (by simp) (by nofun)
  have sees2 : Sees ((s.by held).seen state.objects) ((s.with ([state.objects.length] ++ held.map Prod.fst)).seen (state.objects ++ [.list []])) := Site.with_more (by simp) _
  have beyond {types' : List Term} {objects : List Object} (next : Since world types (s.with ([state.objects.length] ++ held.map Prod.fst)) (state.objects ++ [.list []]) types' objects) : Since world types (s.by held) state.objects types' objects := since1.beyond (news := [state.objects.length]) (more := [.list []]) (by simp) next
  generalize state.objects.length = r at h2 sees2 beyond ⊢
  generalize state.objects ++ [Object.list []] = objects2 at h2 sees2 beyond ⊢
  have sees2' : Sees _ _ := Sees.then (Since.sees since1) sees2
  straight [typed (Sees.then sees2' hide_sees), wrote (Sees.then sees2' hide_sees), List.lookup, ↓(added _ _).calls, ↓(subtracted _ _).calls]
  refine Meets.times (Sharing world types s held r first.type (.object written) (.object address) state objects2 types) block.parameters (by omega) ?_
      ⟨types, _, [], first.type, x, [], .here h2.stands, rfl, rfl, rfl, by reads, by reads, by reads, by reads, by reads, by reads, h2, hx.seen sees2', ⟨.rest, by simp, by simp, since1.fits fits⟩, rfl, rfl, by simp⟩ ?_
  · rintro done ⟨locals, _, _, _⟩ within ⟨types3, objects3, entered, rest, value, items', since3, rfl, rfl, rfl, c_is, block_is, first_is, entered_is, rest_is, one_is, h3, hv, entrance, count, count', varies⟩
    turning [one_is, c_is, rest_is, ↓(added _ _).calls, ↓(subtracted _ _).calls]
    onward Beside.enters_one (state := State.mk _ _ _ _) (by exact h3) (by exact hv) entrance.fits
    rintro inner _ ⟨types4, objects4, rfl, since4, h4, ⟨rfl, rfl, -⟩ | ⟨domain, body, id, rfl, gone, new, known, fresh, fits1, fits2⟩⟩
    · turning [↓entered_absent.calls]
      exact ⟨refused_never (by rfl), by easily⟩
    obtain ⟨at_, y, v, w', _, rfl, gone_there, hy, id_varies, hw, rfl⟩ := gone
    have e_reads : ∀ objects, (State.mk locals state.globals objects state.world).read (shares% "entered") = some (.object r) := fun _ => entered_is
    turning [↓(entered_there _).calls, e_reads, read_made, write_made, part_is (hide_sees gone_there (by nofun)), List.lookup]
    obtain ⟨sinceA, hA⟩ := h4.makes [.list [v]]
    have r_low := (List.getElem?_eq_some_iff.mp (h4.is List.mem_cons_self)).1
    onward term_list_extended (State.mk _ _ _ _) (a := r) (Nat.ne_of_lt r_low) (by exact hA.is List.mem_cons_self) (by exact List.getElem?_concat_length)
    rintro _ _ ⟨rfl, rfl⟩
    obtain ⟨sinceB, hB⟩ := hA.changes_at [] (.list (items' ++ [v])) (by nofun)
    have sinceC := sinceA.then sinceB
    have gone_there := sinceC.sees gone_there (by nofun)
    turning [State.listed]
    generalize (objects4 ++ [Object.list [v]]).set r _ = objects5 at sinceC hB gone_there ⊢
    turning [read_made, write_made, part_is (hide_sees gone_there (by nofun)), List.lookup]
    have onto := since4.then sinceC
    have unseen : typedBy types id = none := by
      rcases before : typedBy types id with _ | type
      · rfl
      · exact absurd ((beyond since3).extends before) (by rw [new]; nofun)
    have apart_ : ∀ one ∈ entered, one.1 ≠ id := by
      rintro one within rfl
      exact absurd (entrance.news one within).2 (by rw [new]; nofun)
    refine ⟨⟨types4, objects5, entered ++ [(id, domain)], _, w', items' ++ [v], since3.then onto, rfl, rfl, rfl, by carried c_is, by carried block_is, by carried first_is, by carried entered_is, by simp [State.read, State.write, lookup_replaced], by carried one_is, hB, hw.seen sinceC.sees,
      ⟨(entrance.opens.later onto.extends).more (sinceC.extends known) (fresh.later sinceC.extends), ?_, fun one among => ?_, sinceC.fits fits2⟩, by simp [count], by simp [count'], fun place one at_one => ?_⟩, by simp [State.read, State.write, lookup_replaced, limitOf]⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨entrance.apart, by simp, fun a in_ b in' => ?_⟩
      obtain ⟨one, among, rfl⟩ := List.mem_map.mp in_
      obtain rfl : b = id := by simpa using in'
      exact apart_ one among
    · rcases List.mem_append.mp among with among | among
      · exact ⟨(entrance.news one among).1, onto.extends (entrance.news one among).2⟩
      · obtain rfl : one = (id, domain) := by simpa using among
        exact ⟨unseen, sinceC.extends known⟩
    · rcases Nat.lt_or_ge place done with low | high
      · rw [List.getElem?_append_left (by omega)] at at_one
        obtain ⟨item, at_item, is⟩ := varies place one at_one
        exact ⟨item, by rw [List.getElem?_append_left (by omega)]; exact at_item, is.seen onto.sees⟩
      · have low := (List.getElem?_eq_some_iff.mp at_one).1
        obtain rfl : place = done := by simp at low; omega
        rw [List.getElem?_append_right (by omega)] at at_one ⊢
        obtain rfl : (id, domain) = one := by simpa [count] using at_one
        exact ⟨v, by simp [count'], id_varies.seen sinceC.sees⟩
  · rintro ⟨locals, _, _, _⟩ ⟨types3, objects3, entered, rest, value, items', since3, rfl, rfl, rfl, c_is, block_is, first_is, entered_is, rest_is, one_is, h3, hv, entrance, count, count', varies⟩
    turning [entered_is]
    exact ⟨types3, beyond since3, h3.drops (news := [_]), first, first_is_, entered, ⟨rest, entrance⟩, count, r, items', rfl, h3.outside (news := [_]) List.mem_cons_self, by simp [count, count'], fun place key at_ => by
      obtain ⟨one, at_one, rfl⟩ : ∃ one, entered[place]? = some one ∧ one.1 = key := by rw [List.getElem?_map] at at_; simpa using at_
      obtain ⟨item, at_item, is⟩ := varies place one at_one
      exact ⟨item, at_item, is.seen (Site.with_sees (fun _ is => List.mem_cons_of_mem _ is))⟩⟩
rests_on parameters_entered_goes
end Language.Kernel
