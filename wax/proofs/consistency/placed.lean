/- An environment that declares all types of a world, one after the other. -/
import judged
namespace Language.Kernel
open Metalean

variable {ζ ζ' : Sigs} {ℓ n : Nat} {within : ζ ≤ ζ'}
variable {world : World} {chains : List Links} {layers : List Layer} {equalities : List Equating}
/-! ### One type after the other -/

/-- An environment without axioms of its own that declares all types of a world, each by the words of those before it. -/
theorem World.Linked.placed (linked : world.Linked chains layers equalities) (lets : world.Lets (grounds chains layers equalities)) (shut : world.Shut) : ∃ (ζ : Sigs) (E : Env ζ), (∃ since : Env.Prefix ClassicalEnv.E E, since.Forall (¬IsAxiom ·)) ∧ ∃ (placed : Placed world chains E) (M : Meanings ζ), Formed E (placed.words equalities) layers M := by
  suffices ∀ older, world.Laid chains equalities older → (∀ layer ∈ older, layer ∈ layers) → ∃ (ζ : Sigs) (E : Env ζ), (∃ since : Env.Prefix ClassicalEnv.E E, since.Forall (¬IsAxiom ·)) ∧ ∃ (placed : Placed world chains E) (M : Meanings ζ), Formed E (placed.words equalities) older M from
    this layers linked.laid fun _ => id
  intro older laid
  induction laid with
  | none => exact fun _ => let ⟨ζ, E, since, ⟨placed⟩⟩ := linked.placed_first; ⟨ζ, E, since, placed, _, .none⟩
  | @more layer older laid _ fits ih =>
    intro less
    have less_ := fun layer among => less layer (List.mem_cons_of_mem _ among)
    obtain ⟨ζ, E, ⟨since, axiomless⟩, placed, M, formed⟩ := ih less_
    cases layer with
    | value one => exact ⟨ζ, E, ⟨since, axiomless⟩, placed, _, .value formed⟩
    | types pattern =>
    obtain ⟨right, _, _, fits⟩ := fits
    have said := fits.right linked lets shut laid less_ formed right
    let opened := (pattern.text M).opening_said
    have sane : (E.snoc (.inductive opened.block)) ⊢ ok := .snoc placed.sane (.inductive (opened.block_right placed.sane said (Branching.Text.opening_placed said).toAllowed))
    let pre : Env.Prefix E (E.snoc (.inductive opened.block)) := .step .refl
    obtain ⟨M', formed', alike⟩ := formed.moved pre (placed.moved_alike (equalities := equalities) pre sane) fun _ among => (linked.patterned _ (less_ _ among)).1.said
    have same : (pattern.text M).map pre.sigs = pattern.text M' := (Pattern.text_same right.said (among := fun _ => True) .anything alike).is rfl rfl
    refine ⟨_, _, ⟨.step since, .step axiomless (by rintro ⟨⟩)⟩, placed.moved pre sane, _, .more (Branching.itself (pattern.text M).opening ((pattern.text M).map pre.sigs) .here) formed' ?_ Pattern.itself_numbered⟩
    rw [← same]
    exact Branching.itself_stays (opened.map pre.sigs) ((Branching.Text.opening_placed said).map pre) (.flat rfl ((congrArg Entry.block (Env.get_here E (.inductive opened.block))).trans (opened.block_map _))) (said.map pre)
#print axioms World.Linked.placed
/-- And one that has the quotients over the equality of these types besides. -/
theorem World.Linked.placed_divided (linked : world.Linked chains layers equalities) (lets : world.Lets (grounds chains layers equalities)) (shut : world.Shut) : ∃ (ζ : Sigs) (E : Env ζ), (∃ since : Env.Prefix ClassicalEnv.E E, since.Forall (¬IsAxiom ·)) ∧ ∃ (placed : Placed world chains E) (M : Meanings ζ) (η : Head ζ .init_quot), (E.get η).eqHead = placed.same ∧ Formed E (placed.words equalities) layers M := by
  obtain ⟨ζ, E, ⟨since, axiomless⟩, placed, M, formed⟩ := linked.placed lets shut
  have sane : (E.snoc (.init_quot placed.same)) ⊢ ok := .snoc placed.sane (.quot placed.same_at)
  let pre : Env.Prefix E (E.snoc (.init_quot placed.same)) := .step .refl
  obtain ⟨M', formed', _⟩ := formed.moved pre (placed.moved_alike (equalities := equalities) pre sane) fun _ among => (linked.patterned _ among).1.said
  exact ⟨_, _, ⟨.step since, .step axiomless (by rintro ⟨⟩)⟩, placed.moved pre sane, M', .here, congrArg Entry.eqHead (Env.get_here E (.init_quot placed.same)), formed'⟩
end Language.Kernel
