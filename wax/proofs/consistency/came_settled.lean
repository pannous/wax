/- Every world that came by the rules is settled, whatever step came last: so what the rules say of a settled world they say of each world on the way.
   This is said of `World.Came` itself, so it is checked beside the kernel's rules: test/wax/test_checker_proof.sh. -/
import literals_settled
namespace Language.Kernel
variable {world : World} {all : Dependences} {waits : Int → Prop}

theorem World.Counted.blockless_grown {added : List (Int × Entry)} (counted : world.Counted) (opens : world.Opens added) (blockless : ∀ one ∈ added, one.2.2 = none) : (world.grown added).Counted := by
  have := counted.each opens blockless added.length
  rwa [List.take_length] at this
/-- So it is settled and each of its blocks has its counts, all the way. -/
theorem World.Came.settled_counted (came : world.Came all waits) : world.Settled ∧ world.Counted := by
  induction came with
  | same => exact ⟨by constructor <;> first | (constructor <;> simp [World.empty, World.single]) | simp [World.empty, World.single], by simp [World.Counted, World.empty]⟩
  | declares _ free _ _ _ _ settled ih | promises _ free _ _ _ _ settled ih => exact ⟨settled, ih.2.with free⟩
  | block _ _ blocked settled ih =>
    obtain ⟨_, _, _, rfl, ⟨_, _, _, _, _, _, _, _, _, _, enough, inducted, rfl, opens, _, _, _, rfl, opens', _⟩, _⟩ := blocked
    refine ⟨settled, World.Counted.blockless_grown (inducted.counted ih.2 enough opens.within (opens.added WrittenBlock.firm)) opens' fun one among => ?_⟩
    obtain ⟨_, _, is⟩ := List.mem_map.mp (List.of_mem_zip (a := one.1) (b := one.2) among).2
    rw [← is]; rfl
  | quotients _ _ _ opens _ _ settled ih => exact ⟨settled, World.Counted.blockless_grown ih.2 opens (by simp [Quotients.parts, Quotients.entries])⟩
  | literals _ _ _ known bare _ _ _ _ truths ih => exact ⟨ih.1.literals_told ih.2 known bare truths, ih.2⟩
  | counts _ _ _ settled ih | signs _ _ _ settled ih => exact ⟨settled, ih.2⟩
  | binds _ _ _ _ ih => exact ⟨ih.1.binding _ _, ih.2⟩
#print axioms World.Came.settled_counted
end Language.Kernel
