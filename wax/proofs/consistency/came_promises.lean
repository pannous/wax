/- What waits for its declaration was promised, and the quotients never were.
   This is said of `World.Came` itself, so it is checked beside the kernel's rules: test/wax/test_checker_proof.sh. -/
import history
namespace Language.Kernel

/-- What waits for its declaration is supposed until then. -/
theorem World.Came.waits_known {world : World} {all : Dependences} {waits : Int → Prop} (came : world.Came all waits) : ∀ id, waits id → world.declared id ≠ none := by
  induction came with
  | same => exact fun _ => False.elim
  | declares _ _ _ _ _ _ _ ih => exact fun id ⟨is, apart⟩ => by rw [World.with_apart apart]; exact ih id is
  | @promises _ _ _ new _ _ _ _ _ _ _ _ ih =>
    intro id is
    by_cases same : id = new
    · rw [same, World.with_here]; nofun
    · rw [World.with_apart same]; exact ih id (is.resolve_right same)
  | block _ _ blocked _ ih => obtain ⟨_, _, _, rfl, _⟩ := blocked; exact fun id is => World.grown_declared (World.grown_declared (ih id is.1))
  | quotients _ _ _ _ _ _ _ ih => exact fun id is => World.grown_declared (added := Quotients.parts _ _ _ _ _) (ih id is)
  | literals _ _ _ _ _ _ _ _ _ _ ih | counts _ _ _ _ ih | signs _ _ _ _ ih | binds _ _ _ _ ih => exact ih
/-- What was not declared when the quotients came is no promise, so no step gives it a value later: `declares` asks that what it puts itself in the place of waits. -/
theorem World.Came.quotient_kept {world : World} {all : Dependences} {waits : Int → Prop} (came : world.Came all waits) {quotient : Int} (free : world.declared quotient = none) : ¬ waits quotient := fun waits => came.waits_known _ waits free
#print axioms World.Came.quotient_kept
end Language.Kernel
