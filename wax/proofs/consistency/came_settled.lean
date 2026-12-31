/- Every world that came by the rules is settled, whatever step came last: so what the rules say of a settled world they say of each world on the way.
   This is said of `World.Came` itself, so it is checked beside the kernel's rules: test/wax/test_checker_proof.sh. -/
import history
import counts_noted
namespace Language.Kernel
variable {world : World} {all : Dependences} {waits : Int → Prop}

/-- What the texts are of, and which truths a comparison gives, is nothing that well-formed terms ask of. -/
theorem fit_literals {text : Option Term} {truths : Option (Term × Term)} {types : List Term} {depth : Nat} {term : Term} : Fit { world with text, truths } types depth term ↔ Fit world types depth term := by
  induction term generalizing depth <;> simp_all [Fit]
/-- The world stays settled where it is told of the texts. -/
theorem World.Settled.literals_told (settled : world.Settled) (counted : world.Counted) {text : Int} {declared : Declared} (known : world.declared text = some declared) (bare : declared.levels = []) {yes no : Term} (truths : world.Truths yes no) : ({ world with text := some (.constant text []), truths := some (yes, no) } : World).Settled := by
  have fits {types : List Term} {depth : Nat} {term : Term} (h : Fit world types depth term) : Fit { world with text := some (.constant text []), truths := some (yes, no) } types depth term := fit_literals.mpr h
  have whole := settled.whole
  have both : (Fit world [] 0 yes ∧ yes.Founded world) ∧ Fit world [] 0 no ∧ no.Founded world := by
    obtain ⟨_, one, two, _, rfl, rfl, is⟩ := truths
    have each : (∃ declared, world.declared one = some declared ∧ declared.levels = []) ∧ ∃ declared, world.declared two = some declared ∧ declared.levels = [] := by
      rcases is with is | is <;> obtain ⟨-, each⟩ := counted.bare settled is (.head _) rfl rfl
      · exact ⟨(each _ (.head _)).2, (each _ (.tail _ (.head _))).2⟩
      · exact ⟨(each _ (.tail _ (.head _))).2, (each _ (.head _)).2⟩
    obtain ⟨⟨_, one_, bare_⟩, _, two_, bare_'⟩ := each
    exact ⟨bare_formed one_ bare_, bare_formed two_ bare_'⟩
  exact {
    whole := {
      unnamed := whole.unnamed, types := fun _ _ is => fits (whole.types _ _ is), values := fun _ _ _ is kind => fits (whole.values _ _ _ is kind), rules := fun _ _ _ is kind _ among => fits (whole.rules _ _ _ is kind _ among),
      cases := whole.cases, singles := whole.singles, made := whole.made, plain := whole.plain, truths := fun _ _ is => by cases is; exact ⟨fits both.1.1, fits both.2.1⟩, counting := fun _ is _ among => fits (whole.counting _ is _ among),
      signs := fun _ _ is => ⟨fits (whole.signs _ _ is).1, fits (whole.signs _ _ is).2⟩
      structures := fun _ _ is => ⟨fits (whole.structures _ _ is).1, (whole.structures _ _ is).2⟩, literals := fun _ is => by cases is; exact fits (bare_formed known bare).1, bare := whole.bare, families := whole.families }
    types := settled.types, values := settled.values, rules := settled.rules, truths := fun _ _ is => by cases is; exact ⟨both.1.2, both.2.2⟩, counting := settled.counting, signs := settled.signs, structures := settled.structures
    literals := fun _ is => by cases is; exact (bare_formed known bare).2, owned := settled.owned, owners := settled.owners }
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
