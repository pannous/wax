/- A world of definitions, laws and opaque values alone, each naming no level parameter but its own, proves no falsehood. -/
import sound
namespace Language.Kernel
open Metalean

/-- A world that came by the step of `World.Became` for one declaration alone, each declaration with a value for it. The last premise is not the
    rules': every level parameter named is the declaration's own. The kernel's `levels_declared` asks it, `Licensed` does not. -/
inductive World.OfValues : World → Dependences → Prop
  | empty : World.OfValues World.empty fun _ => none
  | declares {world : World} {all : Dependences} {id : Int} {declared : Declared} {own : Prop} {law : Bool} {value : Term} : World.OfValues world all → world.Free id declared → declared.kind.By law (some value) → Licensed world .none declared.type law (some value) →
      (∀ used, Uses (declared.type :: (some value).toList) used → ¬ all.Reaches used id) → (world.with id declared).Settled →
      (∀ term ∈ [declared.type, value], ∀ name ∈ term.parameters, name ∈ declared.levels) →
      World.OfValues (world.with id declared) (all.with id ⟨Uses (declared.type :: (some value).toList), own⟩)

variable {ζ : Sigs} {ℓ n : Nat} {given_ : String → Metalean.Level ℓ}
/-- The reading rests on the constants the term names alone. -/
theorem Term.meant_named {M M' : Meanings ζ} {t : Term} (same : ∀ part ∈ t.named, ∀ {ℓ : Nat} (levels : Nat → Metalean.Level ℓ), M part.1 levels = M' part.1 levels) :
    ∀ {n : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n}, t.meant M given_ free bound = t.meant M' given_ free bound := by
  induction t with
  | constant id levels => intros; simp only [Term.meant]; rw [same (id, levels.length) (by simp [Term.named])]
  | lambda _ _ ih jh | pi _ _ ih jh | apply _ _ ih jh => intros; simp only [Term.meant, ih fun _ is => same _ (List.mem_append_left _ is), jh fun _ is => same _ (List.mem_append_right _ is)]
  | letIn _ _ _ ih jh kh =>
    intros; simp only [Term.meant, ih fun _ is => same _ (List.mem_append_left _ (List.mem_append_left _ is)), jh fun _ is => same _ (List.mem_append_left _ (List.mem_append_right _ is)), kh fun _ is => same _ (List.mem_append_right _ is)]
  | _ => intros; rfl
theorem Term.uses_named {t : Term} {part : Int × Nat} (is : part ∈ t.named) : t.uses part.1 := by
  induction t <;> simp_all [Term.named, Term.uses] <;> grind
theorem Fit.bare {world : World} {t : Term} : ∀ {depth : Nat}, Fit world [] depth t → t.frees = [] := by
  induction t with
  | free id => intro depth ⟨type, is⟩; simp only [typedBy] at is; split at is <;> simp_all
  | lambda _ _ ih jh | pi _ _ ih jh | apply _ _ ih jh => intro depth ⟨a, b⟩; simp [Term.frees, ih a, jh b]
  | letIn _ _ _ ih jh kh => intro depth ⟨a, b, c⟩; simp [Term.frees, ih a, jh b, kh c]
  | projection _ _ _ ih => intro depth ⟨_, a⟩; exact ih a
  | _ => intros; rfl

/-- The meanings, with this one for one more constant. -/
def Meanings.with (M : Meanings ζ) (id : Int) (is : {ℓ : Nat} → (Nat → Metalean.Level ℓ) → Expr ζ ℓ 0) : Meanings ζ := fun other {_} levels => if other = id then is levels else M other levels
theorem Meanings.with_apart {M : Meanings ζ} {id : Int} {is : {ℓ : Nat} → (Nat → Metalean.Level ℓ) → Expr ζ ℓ 0} {t : Term} (apart : ∀ part ∈ t.named, part.1 ≠ id) {free : Int → Expr ζ ℓ n} : t.means (M.with id is) given_ free = t.means M given_ free :=
  Term.meant_named fun part among _ _ => by simp [Meanings.with, apart part among]

/-- Every such world stands in MetaLean, whatever is declared there. -/
theorem World.OfValues.stands {E : Env ζ} (sane : E ⊢ ok) {world : World} {all : Dependences} (h : world.OfValues all) : ∃ M : Meanings ζ, Stands E M world ∧ (world.Settled ∨ ∀ id, world.declared id = none) := by
  induction h with
  | empty => exact ⟨fun _ {_} _ => .prop, ⟨fun _ => rfl, rfl, rfl, by simp [World.empty], by simp [World.empty], by simp [World.empty]⟩, .inr fun _ => rfl⟩
  | @declares world all id declared own law value _ free by_ licensed apart settled own_levels ih =>
    obtain ⟨M, stands, before⟩ := ih
    have new : world.declared id = none := by
      cases known : world.declared id with
      | none => rfl
      | some old => have := stands.kinds _ _ known; rw [free.1 _ known] at this; simp at this
    let is {ℓ : Nat} (levels : Nat → Metalean.Level ℓ) : Expr ζ ℓ 0 := value.means M (fun name => levels (declared.levels.idxOf name)) fun _ => .prop
    -- what was declared before names nothing new
    have old {t : Term} (founded : t.Founded world) : ∀ part ∈ t.named, part.1 ≠ id := fun part among same => by
      obtain ⟨_, known⟩ := founded part among; rw [same, new] at known; cases known
    have old_types : ∀ other known, world.declared other = some known → known.type.Founded world := fun other known there => before.elim (·.types other known there) fun nothing => by simp [nothing] at there
    have old_values : ∀ other known v, world.declared other = some known → known.kind = .value v → v.Founded world := fun other known v there => before.elim (·.values other known v there) fun nothing => by simp [nothing] at there
    have unnamed {t : Term} (among : t ∈ [declared.type, value]) : ∀ part ∈ t.named, part.1 ≠ id := fun part named same => apart id ⟨t, by simpa using among, same ▸ Term.uses_named named⟩ .here
    have still {other : Int} (apart : other ≠ id) {ℓ : Nat} (levels : Nat → Metalean.Level ℓ) : M.with id is other levels = M other levels := by simp [Meanings.with, apart]
    have there {other : Int} {known : Declared} (is : world.declared other = some known) : other ≠ id := fun same => by rw [same, new] at is; cases is
    have stands' : Stands E (M.with id is) world := {
      blockless := stands.blockless, counts := stands.counts, texts := stands.texts, kinds := stands.kinds
      types := fun other known at_ => by
        obtain ⟨a, b, c, d⟩ := stands.types other known at_
        exact ⟨a, b, c, fun levels => by rw [Meanings.with_apart (old (old_types _ _ at_)), still (there at_)]; exact d levels⟩
      values := fun other known v at_ kind => by
        obtain ⟨a, b, c, d⟩ := stands.values other known v at_ kind
        exact ⟨a, b, c, fun levels => by rw [Meanings.with_apart (old (old_values _ _ _ at_ kind)), still (there at_)]; exact d levels⟩ }
    have value_is {ℓ : Nat} (levels : Nat → Metalean.Level ℓ) : M.with id is id levels = value.means (M.with id is) (fun name => levels (declared.levels.idxOf name)) fun _ => .prop := by
      rw [Meanings.with_apart (unnamed (by simp))]; simp [Meanings.with, is]
    have here : (world.with id declared).declared id = some declared := by simp [World.with]
    have elsewhere {other : Int} {known : Declared} (at_ : (world.with id declared).declared other = some known) : other = id ∧ known = declared ∨ world.declared other = some known := by
      simp only [World.with] at at_; split at at_
      · next same => exact .inl ⟨same, (Option.some.inj at_).symm⟩
      · exact .inr at_
    have typed {ℓ : Nat} (levels : Nat → Metalean.Level ℓ) : E[#t[]] ⊢ M.with id is id levels : declared.type.means (M.with id is) (fun name => levels (declared.levels.idxOf name)) fun _ => .prop := by
      have nothing {t : Term} : Holds E (M.with id is) (fun name => levels (declared.levels.idxOf name)) #t[] (fun _ => .prop) .none t := fun _ _ _ known => by simp [Hypotheses.none] at known
      obtain ⟨sort, level, type_typed, _, _⟩ := licensed.typed
      obtain ⟨given', value_typed, same⟩ := licensed.valued value rfl
      obtain ⟨v_, whole, _⟩ := value_typed.sound stands' sane .nil nothing
      obtain ⟨_, g_⟩ := v_.regular
      have t_ := (type_typed.sound stands' sane .nil nothing).1
      rw [value_is]
      exact .defeqDF (same.sound stands' sane .nil whole type_typed.whole nothing nothing g_ t_) v_
    refine ⟨M.with id is, ⟨stands.blockless, stands.counts, stands.texts, fun other known at_ => ?_, fun other known at_ => ?_, fun other known v at_ kind => ?_⟩, .inl settled⟩
    · rcases elsewhere at_ with ⟨_, rfl⟩ | at_
      · generalize known.kind = kind at by_; cases by_ <;> simp
      · exact stands.kinds _ _ at_
    · rcases elsewhere at_ with ⟨rfl, rfl⟩ | at_
      · obtain ⟨sort, level, type_typed, _, _⟩ := licensed.typed
        exact ⟨type_typed.whole, (settled.whole.types _ _ here).bare, own_levels _ (by simp), typed⟩
      · exact stands'.types _ _ at_
    · rcases elsewhere at_ with ⟨rfl, rfl⟩ | at_
      · obtain ⟨given', value_typed, _⟩ := licensed.valued value rfl
        obtain rfl : v = value := by rw [kind] at by_; cases by_; rfl
        exact ⟨value_typed.whole, (settled.whole.values _ _ _ here kind).bare, own_levels _ (by simp), value_is⟩
      · exact stands'.values _ _ _ at_ kind

/-- No term is a proof of `∀ A: Prop, A` in a world of definitions, laws and opaque values whose level parameters are each its declaration's own. -/
theorem consistent_of_values {world : World} {all : Dependences} (came : world.OfValues all) : ¬ ∃ proof, Typed world .none proof falsehood := by
  rintro ⟨proof, typed⟩
  obtain ⟨M, stands, _⟩ := came.stands ClassicalEnv.wf₇
  have none_ : Holds ClassicalEnv.E M (ℓ := 0) (fun _ => .zero) #t[] (fun _ => .prop) .none proof := fun _ _ _ known => by simp [Hypotheses.none] at known
  have proven := (typed.sound stands ClassicalEnv.wf₇ .nil none_).1
  have m := ClassicalEnv.model.{0}
  simpa using (m.soundness (m.separates ClassicalEnv.wf₇) (t := .falseTy) proven ![] .nil).mem
#print axioms consistent_of_values
end Language.Kernel
