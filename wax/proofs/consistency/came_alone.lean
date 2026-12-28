/- What `consistent.lean` says of worlds of declarations alone it says of `World.Came`: a world that came by the rules and has no block of types came by the step `declares` alone.
   This is said of `World.Came` itself, so it is checked beside the drafts of the checker theorem: check_drafts.py. -/
import history
import alone
namespace Language.Kernel

theorem World.grown_block {world : World} {added : List (Int × Entry)} (opens : world.Opens added) {id : Int} {block : Block} (is : world.block id = some block) : (world.grown added).block id = some block := opens.within.block is
/-- Each other step asks for a block that is there, or adds one, and what has a block keeps it. -/
theorem World.Came.alone {world : World} {all : Dependences} (came : world.Came all) (blockless : ∀ id, world.block id = none) : world.CameAlone all := by
  have never {id : Int} {block : Block} {Any : Prop} (is : world.block id = some block) : Any := absurd ((blockless id).symm.trans is) nofun
  induction came with
  | same => exact .same
  | declares _ free by_ licensed apart settled ih => exact .declares (ih blockless fun is => absurd ((blockless _).symm.trans is) nofun) free by_ licensed apart settled
  | @block _ _ _ _ names written _ blocked _ _ =>
    obtain ⟨_, _, _, rfl, ⟨ids, _, _, _, _, _, frame, found, taken, _, _, inducted, rfl, opens, _, _, _, _, opens'⟩, _⟩ := blocked
    obtain ⟨_, _, first, _⟩ := inducted.opened
    obtain ⟨type, first⟩ : ∃ type, written.types[0]? = some type := by
      cases is : written.types[0]? with
      | none => simp [WrittenBlock.over, WrittenBlock.turned, is] at first
      | some type => exact ⟨type, rfl⟩
    have among : ((written.family names ids frame.indices found 0 type).id, (⟨names, type.type, .postulate⟩, some (written.block names ids frame.indices found taken.plain))) ∈ written.added names ids frame.indices found taken.plain :=
      List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 0) (by rw [WrittenBlock.groups, List.getElem?_mapIdx, first]; rfl), List.mem_cons_self⟩
    exact never (opens'.within.block ((opens.added WrittenBlock.firm).here _ among).2)
  | quotients _ _ equates opens _ _ _ => obtain ⟨_, is, _⟩ := equates; exact never (World.grown_block opens is)
  | literals _ _ _ _ _ _ truths _ => obtain ⟨_, _, _, _, _, _, is | is⟩ := truths <;> exact never is
  | counts _ _ are _ _ => obtain ⟨_, _, _, _, _, _, _, _, is⟩ := are; exact never is
  | signs _ _ are _ _ => obtain ⟨_, _, _, _, _, _, _, _, is⟩ := are; exact never is
  | @binds _ _ _ kind _ _ binds _ => cases kind <;> obtain ⟨_, _, _, of, _⟩ := binds <;> (obtain ⟨_, is, _⟩ := of.equality; exact never is)
#print axioms World.Came.alone
end Language.Kernel
