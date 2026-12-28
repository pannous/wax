/- The motives of a block's recursors, as the kernel makes them: for each type a function of its indices and a value of it, whose result is what is to be shown. -/
import shared_binders
import enlarged
import hashes
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)}

/-- What the record of the recursors being made says once the block's parameters stand: the facts it is made from, the checker, the block, what stands for its types, the parameters. -/
structure Shares (world : World) (types : List Term) (s : Site) (m : Making) (written : WrittenBlock) (indices : List Nat) (anywhere : Bool) (objects : List Object) (fields : List (String × Value)) : Prop where
  facts : ∃ (f : Nat) (facts : List (String × Value)) (i : Value), fields.lookup "facts" = some (.object f) ∧ objects[f]? = some (.record "InductiveFacts" facts) ∧ facts.lookup "indices" = some i ∧ Items objects (indices.map fun (count : Nat) => .int count) i ∧
    facts.lookup "any_motive" = some (.truth anywhere)
  checker : fields.lookup "c" = some (.object s.checker)
  block : ∃ b, fields.lookup "block" = some b ∧ Writes objects written b
  standing : ∃ t, fields.lookup "types" = some t ∧ AllHeld objects m.types t
  parameters : ∃ p, fields.lookup "parameters" = some p ∧ Each objects (Binding objects) m.parameters p
  long : m.types.length = written.types.length
  known : ∀ one ∈ m.parameters, Fit world types 0 (.free one.1)
  fits : ∀ type ∈ m.types, Fit world types 0 type
  headers : ∀ type ∈ written.types, Fit world types 0 type.type
theorem Shares.seen {m : Making} {written : WrittenBlock} {indices : List Nat} {anywhere : Bool} {objects others : List Object} {fields : List (String × Value)} (h : Shares world types s m written indices anywhere objects fields) (sees : Sees objects others) (fit : ∀ {term}, Fit world types 0 term → Fit world types' 0 term) :
    Shares world types' s m written indices anywhere others fields := by
  obtain ⟨⟨f, facts, i, a, b, c, ⟨list, rfl, d⟩, e⟩, checker, ⟨w, w_is, writes⟩, ⟨t, t_is, standing⟩, ⟨p, p_is, bounds⟩, long, known, fits, headers⟩ := h
  exact ⟨⟨f, facts, _, a, sees b (by nofun), c, ⟨list, rfl, sees d (by nofun)⟩, e⟩, checker, ⟨w, w_is, writes.seen sees⟩, ⟨t, t_is, standing.seen sees⟩, ⟨p, p_is, bounds.seen sees fun _ _ is => is.seen sees⟩, long, fun one among => fit (known one among), fun type among => fit (fits type among), fun type among => fit (headers type among)⟩

/-- A variable not known later was not known before. -/
theorem Since.before {objects after : List Object} {id : Int} (h : Since world types s objects types' after) (new : typedBy types' id = none) : typedBy types id = none := by
  rcases was : typedBy types id with _ | type
  · rfl
  · exact absurd (h.extends was) (by rw [new]; nofun)

variable {m : Making} {block : WrittenBlock} {counts : List Nat} {anywhere : Bool} {r : Nat} {fields : List (String × Value)}
theorem Fit.over {function : Bool} {entered : List (Int × Term)} {body : Term} (domains : ∀ one ∈ entered, Fit world types 0 one.2) (fits : Fit world types 0 body) : Fit world types 0 (Term.over function entered body) := by
  induction entered with
  | nil => exact fits
  | cons one rest ih =>
    have ih := (ih fun one among => domains one (List.mem_cons_of_mem _ among)).enclosed one.1 false
    have domain := domains one List.mem_cons_self
    cases function <;> exact ⟨domain, ih⟩
theorem Fit.still {term : Term} (more : Later (typedBy types) (typedBy types')) : ∀ {depth}, Fit world types depth term → Fit world types' depth term := by
  induction term with
  | free => rintro _ ⟨type, is⟩; exact ⟨type, more is⟩
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ => ⟨ih a, jh b⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ => ⟨ih a, jh b, kh c⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ => ⟨one, ih a⟩
  | _ => exact fun h => h
theorem variables_fit {entered : List (Int × Term)} (known : ∀ one ∈ entered, Fit world types 0 (.free one.1)) : ∀ value ∈ variables_of entered, Fit world types 0 value := by
  intro value among
  obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
  exact known one inside
theorem Making.within_fit (known : ∀ one ∈ m.parameters, Fit world types 0 (.free one.1)) {term : Term} (fits : Fit world types 0 term) : Fit world types 0 (m.within term) :=
  Fit.placed (variables_fit known) (by simpa [variables_of] using fits.under m.parameters.length)
theorem Making.type_fit (known : ∀ one ∈ m.parameters, Fit world types 0 (.free one.1)) (fits : ∀ type ∈ m.types, Fit world types 0 type) {place : Nat} (low : place < m.types.length) {indices : List Term} (indexed : ∀ index ∈ indices, Fit world types 0 index) : Fit world types 0 (m.type place indices) := by
  refine Fit.applied (fun value among => ?_) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem low]; exact fits _ (List.getElem_mem low))
  exact (List.mem_append.mp among).elim (variables_fit known value) (indexed value)

/-- The binders of the type at this place past the parameters, entered. -/
def EntersIndices (world : World) (types : List Term) (m : Making) (block : WrittenBlock) (counts : List Nat) (place : Nat) (types' : List Term) (entered : List (Int × Term)) : Prop := ∃ type count rest, block.types[place]? = some type ∧ counts[place]? = some count ∧
  Entrance world types types' (m.within type.type) entered rest ∧ entered.length ≤ count ∧ (entered.length < count → ∀ domain body, rest ≠ .pi domain body) ∧ Later (typedBy types) (typedBy types')
/-- `indices_entered`: the type's own binders past the parameters. -/
theorem indices_entered_goes {place : Nat} {state : State} (h : Beside world types s held state.objects) (r_in : (r, .record "Making" fields) ∈ held) (shares : Shares world types s m block counts anywhere ((s.by held).seen state.objects) fields) :
    Calls exported (key% "indices_entered (Making, int) -> list<Local>") [.object r, .int (1 + place)] state (ComesBeside world types s held state fun types' objects value => ∃ entered, EntersIndices world types m block counts place types' entered ∧ Each objects (Binding objects) entered value) := by
  obtain ⟨⟨f, facts, _, f_is, f_there, i_is, ⟨i, rfl, i_there⟩, -⟩, c_is, ⟨w, w_is, writes⟩, -, ⟨p, p_is, bounds⟩, -, known, -, headers⟩ := id shares
  obtain ⟨b, levels, _, rfl, b_there, l, items, rfl, l_there, long, each⟩ := writes
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is (h.is r_in), c_is, w_is, part_is (hide_sees b_there (by nofun)), List.lookup]
  onward written_family_list_item (1 + place) (State.mk _ _ _ _) (by exact hide_sees l_there (by nofun))
  rintro item _ ⟨rfl, inside, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((1 : Int) + place - 1).toNat = place by omega] at item_at
  have low : place < block.types.length := by have := (List.getElem?_eq_some_iff.mp item_at).1; omega
  obtain ⟨item', at_, address, name, x, cases, rfl, there, hx, -⟩ := each _ _ (List.getElem?_eq_getElem low)
  cases item_at.symm.trans at_
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  onward with_parameters_goes (m := m) (state := State.mk _ _ _ _) (by exact h) (by exact r_in) p_is (by exact bounds) (by exact hx)
  rintro y _ ⟨types1, objects1, rfl, since1, h1, hy⟩
  have i_there := since1.sees i_there (by nofun)
  straight [part_is (h1.is r_in), f_is, part_is (hide_sees (since1.sees f_there (by nofun)) (by nofun)), i_is]
  onward int_list_item (1 + place) (State.mk _ _ _ _) (by exact hide_sees i_there (by nofun))
  rintro item _ ⟨rfl, inside', count_at⟩
  have count_at := count_at (by omega)
  rw [show ((1 : Int) + place - 1).toNat = place by omega, List.getElem?_map] at count_at
  obtain ⟨count, count_is, rfl⟩ := Option.map_eq_some_iff.mp count_at
  straight []
  onward opened_goes (count := count) (state := State.mk _ _ _ _) (by exact h1) (by exact hy) (since1.fits (Making.within_fit known (headers _ (List.getElem_mem low))))
  rintro _ _ ⟨types2, objects2, rfl, since2, h2, entered, rest, address, l', y', rfl, opened, entrance, few, ends, binds, -⟩
  straight [part_is (hide_sees opened (by nofun)), List.lookup]
  exact ⟨types2, since1.then since2, h2, entered, ⟨_, count, rest, List.getElem?_eq_getElem low, count_is, ⟨entrance.opens, entrance.apart, fun one among => ⟨since1.before (entrance.news one among).1, (entrance.news one among).2⟩, entrance.fits⟩, few, ends, (since1.then since2).extends⟩, binds⟩
rests_on indices_entered_goes

/-- `major_local`: a value of the type at these indices. -/
theorem major_local_goes {place : Nat} {indices : List (Int × Term)} {i : Value} {state : State} (h : Beside world types s held state.objects) (r_in : (r, .record "Making" fields) ∈ held) (shares : Shares world types s m block counts anywhere ((s.by held).seen state.objects) fields)
    (binds : Each ((s.by held).seen state.objects) (Binding ((s.by held).seen state.objects)) indices i) (indexed : ∀ one ∈ indices, Fit world types 0 (.free one.1)) :
    Calls exported (key% "major_local (Making, int, list<Local>) -> Local") [.object r, .int (1 + place), i] state (ComesBeside world types s held state fun types' objects value => place < m.types.length ∧
      ∃ id, typedBy types id = none ∧ Binding objects (id, m.type place (variables_of indices)) value ∧ Fit world types' 0 (.free id) ∧ typedBy types' id = some (m.type place (variables_of indices))) := by
  obtain ⟨-, c_is, -, ⟨t, t_is, standing⟩, ⟨p, p_is, bounds⟩, -, known, fits, -⟩ := id shares
  have named : ∃ name, Gives exported (key% "MAJOR () -> text") [] (.text name) := ⟨"t", by word_does []⟩
  obtain ⟨name, named⟩ := named
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is (h.is r_in), c_is, ↓named.calls]
  onward variables_goes (state := State.mk _ _ _ _) (by exact h) (by exact binds)
  rintro v _ ⟨types1, objects1, rfl, since1, h1, hv, -⟩
  straight []
  onward type_applied_goes (m := m) (state := State.mk _ _ _ _) (by exact h1) (by exact r_in) t_is p_is (by exact standing.seen since1.sees) (by exact bounds.seen since1.sees fun _ _ is => is.seen since1.sees) (by exact hv)
  rintro x _ ⟨types2, objects2, rfl, since2, h2, low, hx⟩
  straight []
  ending Beside.enters_local name (state := State.mk _ _ _ _) (by exact h2) (by exact hx) ((since1.then since2).fits (Making.type_fit known fits low (variables_fit indexed)))
  rintro value _ ⟨types3, objects3, rfl, since3, h3, key, new, bound, free, known', -⟩
  exact ⟨types3, objects3, rfl, since1.then (since2.then since3), h3, low, key, (since1.then since2).before new, bound, free, known'⟩
rests_on major_local_goes
end Language.Kernel
