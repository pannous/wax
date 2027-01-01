/- What is declared with a block, ready for the world: a type with the block it is of, a case, and a recursor. -/
import together
import belonging
import recursors_told
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {objects : List Object}

/-- What computes is no type of a block. -/
theorem Kinded.computes {kind : Value} {of : Kind} (h : Kinded objects kind of) (computes : of ≠ .postulate) (facts : Value) : kind ≠ .case (case% "Inductive") [facts] := by
  cases h <;> first
    | exact absurd rfl computes
    | (intro is; injection is with name; exact absurd name (by decide))
/-- A declaration that computes is of no block. -/
theorem Declares.readied {declared : Declared} {value : Value} (h : Declares objects declared value) (computes : declared.kind ≠ .postulate) : Readied objects (declared, none) value := by
  refine ⟨h, fun world id bare => ?_⟩
  obtain ⟨address, name, levels, type, kind, rfl, there, -, -, kinded⟩ := h
  exact ⟨address, _, levels, type, kind, rfl, there, fun facts is => absurd is (kinded.computes computes facts), fun _ => bare⟩
/-- A type is declared with its block. -/
theorem Declares.readied_type {declared : Declared} {block : Block} {address : Nat} {name levels type facts : Value} (h : Declares objects declared (.object address))
    (there : objects[address]? = some (.record "Declaration" [("name", name), ("levels", levels), ("type", type), ("kind", .case (case% "Inductive") [facts])])) (blocks : Blocks objects block facts) : Readied objects (declared, some block) (.object address) :=
  ⟨h, fun _ _ _ => ⟨address, name, levels, type, _, rfl, there, fun other is => by cases is; exact ⟨block, World.with_block, blocks⟩, fun other => absurd rfl (other facts)⟩⟩
/-- Every type and every case of the block. -/
theorem WrittenBlock.readied {written : WrittenBlock} {names : List String} {ids : List Int} {indices : List Nat} {found : List (List CaseFound)} {plain : Bool} {facts : Value} {groups : List (List Value)} (blocks : Blocks objects (written.block names ids indices found plain) facts)
    (long : groups.length = (written.declarations names ids indices found).length) (paired : ∀ (place : Nat) one group, (written.declarations names ids indices found)[place]? = some one → groups[place]? = some group → Paired (Declares objects) one group) (heads : ∀ group ∈ groups, Heads objects facts group) :
    Paired (Readied objects) (written.entries names ids indices found plain) groups.flatten := by
  rw [entries, added, List.map_flatten]
  refine Paired.flat (by simpa [WrittenBlock.groups, declarations] using long) fun place one group is is' => ?_
  obtain ⟨type, type_is, rfl⟩ := by simpa [WrittenBlock.groups, List.getElem?_mapIdx] using is
  have declares := paired place _ group (by simp [declarations, List.getElem?_mapIdx, type_is]; rfl) is'
  obtain ⟨address, rest, name, levels, type_, rfl, there⟩ := heads group (List.mem_of_getElem? is')
  refine ⟨by simpa [Family.added, Family.declarations] using declares.1, ?_⟩
  rintro (_ | at_) entry entry_is
  · obtain rfl := by simpa [Family.added] using entry_is
    obtain ⟨item, item_is, says⟩ := declares.2 0 _ rfl
    obtain rfl := by simpa using item_is
    exact ⟨_, rfl, says.readied_type there blocks⟩
  · obtain ⟨case, case_is, rfl⟩ := by simpa [Family.added] using entry_is
    obtain ⟨item, item_is, says⟩ := declares.2 (at_ + 1) ⟨names, case.type, .case (written.family names ids indices found place type).id case.fields⟩ (by simp [Family.declarations, case_is])
    exact ⟨item, item_is, says.readied (by nofun)⟩
rests_on WrittenBlock.readied
/-- A recursor as an entry of the world. -/
def Recursor.entry (names : List String) (one : Term × Recursor) : Entry := (⟨names, one.1, .recursor one.2⟩, none)
theorem RecursorAt.readied {world : World} {m : Making} {block : WrittenBlock} {counts : List Nat} {made : List (List (Term × Minor))} {names : List String} {ids : List Int} {k : Bool} {place : Nat} {types : List Term} {type : Term} {facts : Recursor} {value : Value}
    (h : RecursorAt world m block counts made names ids k place types objects type facts value) : Readied objects (Recursor.entry names (type, facts)) value := by
  obtain ⟨_, _, _, _, address, name, l, x, f, rfl, there, named, held, recurs⟩ := h
  exact Declares.readied ⟨address, name, l, x, _, rfl, there, named, held, .recursor recurs⟩ (by nofun)
rests_on RecursorAt.readied
end Language.Kernel
