/- A case of a block's type as a constant, seen among objects some of which are the environment's own. -/
import names_fixed
import projecting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A case of a type as a constant at the type's levels. -/
theorem block_case_told {block : Block} {family : Family} {case : Case} {place at_case : Nat} {levels : List Level} {value x : Value} {id : Int} {state : State} {own : Nat → Bool} (old : Old own state.objects) (says : Blocks (hide own state.objects) block value) (at_ : block.families[place]? = some family)
    (is : family.id = id) (case_at : family.cases[at_case]? = some case) (first : ∀ before < place, ∀ other, block.families[before]? = some other → other.id ≠ id) (real : id ≠ 0) (hx : Held (hide own state.objects) (.constant id levels) x) :
    Calls exported (key% "block_case (InductiveFacts, Term, int) -> Term") [value, x, .int (at_case + 1)] state (Adds own state fun seen value => Held seen (.constant case.id levels) value) := by
  have placed_at := fun locals => own_place_is (state := State.mk locals state.globals state.objects state.world) (by exact hide_sees) says at_ is first real (Named.is.mpr ⟨levels, hx⟩)
  obtain ⟨address, fields, written, block_levels, families, constants, indices, counts, ids, rfl, there, block_is, block_there, -, families_there, -, -, -, -, -, -, ids_is, ids_there, -⟩ := says
  obtain ⟨list, items, rfl, listed, -, each⟩ := families_there.item
  obtain ⟨list2, items2, rfl, listed2, -, each2⟩ := ids_there.item
  obtain ⟨shape, ⟨name, list3, rfl, listed3⟩, reads⟩ := hx.sight hide_sees
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward placed_at _
  rintro _ _ ⟨rfl, rfl⟩
  straight [part_is (hide_sees there (by nofun)), ids_is]
  onward places_list_item (place + 1) (State.mk _ _ _ _) (by exact hide_sees listed2 (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((place : Int) + 1 - 1).toNat = place by omega] at item_at
  obtain ⟨other, at', cases_there⟩ := each2 _ _ item_at
  cases at_.symm.trans at'
  obtain ⟨list4, items4, rfl, listed4, -, each4⟩ := cases_there.item
  straight []
  onward int_list_item (at_case + 1) (State.mk _ _ _ _) (by exact hide_sees listed4 (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  obtain ⟨other, at', rfl⟩ := each4 _ _ (item_at (by omega))
  rw [show ((at_case : Int) + 1 - 1).toNat = at_case by omega] at at'
  cases case_at.symm.trans at'
  straight [part_is (hide_sees there (by nofun)), block_is, part_is (hide_sees block_there (by nofun)), List.lookup]
  onward family_list_item (place + 1) (State.mk _ _ _ _) (by exact hide_sees listed (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((place : Int) + 1 - 1).toNat = place by omega] at item_at
  obtain ⟨other, at', address5, name5, type5, cases5, rfl, there5, -, cases_there⟩ := each _ _ item_at
  cases at_.symm.trans at'
  obtain ⟨list6, items6, rfl, listed6, -, each6⟩ := cases_there.item
  straight [part_is (hide_sees there5 (by nofun)), List.lookup]
  onward written_list_item (at_case + 1) (State.mk _ _ _ _) (by exact hide_sees listed6 (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  obtain ⟨other, at', address7, name7, type7, rfl, there7, -⟩ := each6 _ _ (item_at (by omega))
  rw [show ((at_case : Int) + 1 - 1).toNat = at_case by omega] at at'
  cases case_at.symm.trans at'
  have levels_is : ∀ locals, Calls exported (key% "constant_levels (Term) -> list<Level>") [x] ⟨locals, state.globals, state.objects, state.world⟩ (Right fun value after => after = ⟨locals, state.globals, state.objects, state.world⟩ ∧ value = .object list3) := fun locals => by
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [reads]
  straight [part_is (hide_sees there7 (by nofun)), List.lookup]
  onward levels_is _
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  ending (Calls.adds (own := own) (holds := (Held · (.constant case.id levels))) (Calls.among (places := own) (state := State.mk _ _ _ _) (constant_made (levels := levels) case.id name7 _ ⟨_, rfl, by exact listed3⟩) (fun sees held => held.seen sees) old))
  rintro value _ ⟨more, rfl, held1⟩
  exact ⟨more, rfl, held1⟩
rests_on block_case_told
end Language.Kernel
