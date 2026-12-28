/- A world of definitions, laws and opaque values alone, none left without its value, proves no falsehood. -/
import grounded
import alone
namespace Language.Kernel
open Metalean

/-- What a world of declarations alone has not. -/
structure World.Plain (world : World) : Prop where
  settled : world.Settled
  blockless : ∀ id, world.block id = none
  counts : world.counting = none
  texts : world.text = none
  truths : world.truths = none
  signs : world.signs = none
  shortcuts : ∀ id kind, ¬ world.shortcut id kind
/-- No word has a meaning. -/
def Meanings.nothing {ζ : Sigs} : Meanings ζ := ⟨fun _ _ _ => untyped, fun _ _ => untyped, fun _ _ => untyped, fun _ _ _ _ _ => untyped, rfl⟩
theorem World.empty_settled : World.empty.Settled := by
  constructor
  · constructor <;> simp [World.empty, World.single]
  all_goals simp [World.empty, World.single]
theorem World.CameAlone.plain {world : World} {all : Dependences} {waits : Int → Prop} (h : world.CameAlone all waits) : world.Plain ∧ world.Stepped all fun _ => False := by
  induction h with
  | same => exact ⟨⟨World.empty_settled, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩, by simp [World.empty], ⟨fun _ => ⟨_, fun _ names => by simp [Dependences.Names] at names⟩⟩⟩
  | declares _ free _ by_ licensed apart settled ih => exact ⟨⟨settled, ih.1.2, ih.1.3, ih.1.4, ih.1.5, ih.1.6, ih.1.7⟩, ih.2.with free by_ licensed apart⟩
  | @promises _ _ _ _ declared _ free _ kind licensed apart settled ih =>
    exact ⟨⟨settled, ih.1.2, ih.1.3, ih.1.4, ih.1.5, ih.1.6, ih.1.7⟩, ih.2.with (law := false) (offered := none) free (kind ▸ .supposed) licensed fun used ⟨term, among, uses⟩ => apart used (by simp at among; exact among ▸ uses)⟩
theorem World.Plain.told {world : World} {all : Dependences} (plain : world.Plain) (stepped : world.Stepped all fun _ => False) : world.Told all fun _ => False where
  toStepped := stepped
  brings := fun _ _ => False.elim
  counts := by simp [plain.counts]
  texts := by simp [plain.texts]
  recursors := fun _ _ _ known kind => by obtain ⟨_, _, by_, _⟩ := (stepped.each _ _ known).resolve_left id; rw [kind] at by_; cases by_
  singles := fun id known => known (by simp [World.single, plain.blockless id])
  shortcuts := plain.shortcuts
  truths := by simp [plain.truths]

/-- No term is a proof of `∀ A: Prop, A` in a world of definitions, laws and opaque values, some of them promised first, where a value of its type vouches for whatever is only supposed. -/
theorem consistent_alone_vouched {world : World} {all : Dependences} {waits : Int → Prop} {vouching : Int → Option Term} (came : world.CameAlone all waits) (vouched : world.Vouched all (fun _ => False) vouching) : ¬ ∃ proof, Typed world .none proof falsehood := by
  obtain ⟨plain, stepped⟩ := came.plain
  have told := plain.told (vouched.stepped stepped)
  have valued := vouched.valued (ground := fun _ => False) fun _ => id
  have single {id : Int} : world.single id = none := by simp [World.single, plain.blockless id]
  have shut : world.Shut := plain.settled.shut {
    types := fun _ _ known => let ⟨_, _, _, licensed, _⟩ := (stepped.each _ _ known).resolve_left id; licensed.owns _ (by simp)
    values := fun _ _ _ known kind => stepped.value_own known id kind
    rules := fun _ _ _ known kind => by obtain ⟨_, _, by_, _⟩ := (stepped.each _ _ known).resolve_left id; rw [kind] at by_; cases by_
    counting := by simp [plain.counts]
    signs := by simp [plain.signs]
    truths := by simp [plain.truths]
    text := by simp [plain.texts]
    singles := by simp [single] }
  refine consistent_standing .refl .refl ClassicalEnv.wf₇ shut (told.stands (words := Meanings.nothing) ClassicalEnv.wf₇ shut valued (fun _ _ _ _ _ _ => rfl) (fun _ => False.elim) fun _ _ _ known kind => ?_)
  obtain ⟨_, _, _, licensed, _⟩ := (stepped.each _ _ known).resolve_left id
  obtain ⟨_, _, is, _⟩ := licensed.row _ kind
  rw [plain.texts] at is; cases is
#print axioms consistent_alone_vouched
/-- No term is a proof of `∀ A: Prop, A` in a world of definitions, laws and opaque values, some of them promised first, where nothing is only supposed: then no promise waits either. -/
theorem consistent_alone {world : World} {all : Dependences} {waits : Int → Prop} (came : world.CameAlone all waits) (supposes_nothing : ∀ id declared, world.declared id = some declared → declared.kind ≠ .postulate) : ¬ ∃ proof, Typed world .none proof falsehood :=
  consistent_alone_vouched came (came.plain.2.vouched supposes_nothing)
#print axioms consistent_alone
end Language.Kernel
