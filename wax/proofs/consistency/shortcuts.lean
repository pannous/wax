/- A function computed at once: where its own value computes to the same by the other rules, those of the values it keeps to itself opened too, computing it at once adds nothing. -/
import sound
namespace Language.Kernel
open Metalean

/-- The world where nothing computes at once. -/
def World.unbound (world : World) : World := world.computing fun _ _ => False
/-- An opaque value opened, where it is known what it is. -/
def Declared.opened (declared : Declared) (inside : Option Term) : Declared := match declared.kind, inside with
  | .opaque, some value => { declared with kind := .value value }
  | _, _ => declared
/-- The world where each opaque value is a definition. -/
def World.opened (world : World) (inside : Int → Option Term) : World := { world with declared := fun id => (world.declared id).map (·.opened (inside id)) }
/-- What each function that is computed at once gives on two counts the other rules reach from the function, once what is opaque is opened. -/
def World.Computed (world : World) (inside : Int → Option Term) : Prop := ∀ id kind counting, world.shortcut id kind → world.counting = some counting → ∃ declared, world.declared id = some declared ∧ declared.levels = [] ∧
  ∀ (a b : Nat) result, kind.Gives counting world.signs a b result → Becomes (world.unbound.opened inside) .none (.apply (.apply (.constant id []) (.numeral a)) (.numeral b)) result
variable {world : World} {ζ : Sigs} {E : Env ζ} {M : Meanings ζ}
theorem World.Shut.bound (shut : world.unbound.Shut) : world.Shut := ⟨shut.types, shut.values, shut.rules, shut.counting, shut.signs, shut.truths, shut.text, shut.singles⟩
theorem World.unbound_within : world.unbound.Within world := ⟨fun is => ⟨_, is, .inr rfl⟩, id, False.elim, id, id, id, id, id⟩
theorem World.unbound_same (none_ : ∀ id kind, ¬ world.shortcut id kind) : world.unbound = world := by
  have : (fun _ _ => False) = world.shortcut := funext fun id => funext fun kind => propext ⟨False.elim, none_ id kind⟩
  unfold World.unbound World.computing; rw [this]
variable {inside : Int → Option Term}
/-- Opened, each is declared at its levels and with its type, and computes as it did but where it is opaque. -/
theorem World.opened_known {id : Int} {declared : Declared} (known : (world.opened inside).declared id = some declared) : ∃ before, world.declared id = some before ∧ declared.levels = before.levels ∧ declared.type = before.type ∧
    (declared.kind = before.kind ∨ before.kind = .opaque ∧ ∃ value, inside id = some value ∧ declared.kind = .value value) := by
  obtain ⟨before, there, rfl⟩ := Option.map_eq_some_iff.mp known
  refine ⟨before, there, ?_⟩
  unfold Declared.opened
  split
  · next value kind is => exact ⟨rfl, rfl, .inr ⟨kind, value, is, rfl⟩⟩
  · exact ⟨rfl, rfl, .inl rfl⟩
/-- What is not opaque is declared as it was. -/
theorem World.opened_still {id : Int} {declared : Declared} (known : world.declared id = some declared) (not : declared.kind ≠ .opaque) : (world.opened inside).declared id = some declared := Option.map_eq_some_iff.mpr ⟨_, known, by
  unfold Declared.opened; split
  · next kind _ => exact absurd kind not
  · rfl⟩
theorem World.opened_heads {id : Int} : (world.opened inside).Heads world id := by
  refine ⟨?_, fun _ is => is⟩
  simp only [World.opened, Option.map_map]
  congr 1; funext declared
  simp only [Function.comp, Declared.opened]; split <;> rfl
theorem World.Shut.opened (shut : world.Shut) (each : ∀ id declared value, world.declared id = some declared → declared.kind = .opaque → inside id = some value → value.Shut declared.levels) : (world.opened inside).Shut where
  types := fun id _ known => by obtain ⟨_, there, levels, type, _⟩ := World.opened_known known; rw [levels, type]; exact shut.types id _ there
  values := fun id _ value known kind => by
    obtain ⟨_, there, levels, _, same | ⟨opaque_, _, is, same⟩⟩ := World.opened_known known <;> rw [levels]
    · exact shut.values id _ value there (same ▸ kind)
    · cases same.symm.trans kind; exact each id _ _ there opaque_ is
  rules := fun id _ facts known kind => by
    obtain ⟨_, there, levels, _, same | ⟨_, _, _, same⟩⟩ := World.opened_known known
    · rw [levels]; exact shut.rules id _ facts there (same ▸ kind)
    · cases same.symm.trans kind
  counting := shut.counting
  signs := shut.signs
  truths := shut.truths
  text := shut.text
  singles := fun id _ known => by
    obtain ⟨is, declared, there, long⟩ := shut.singles id _ known
    refine ⟨is, _, Option.map_eq_some_iff.mpr ⟨_, there, rfl⟩, ?_⟩
    unfold Declared.opened; split <;> exact long
/-- Where every constant stands and each opaque one is read as its value, every one stands once they are opened. -/
theorem Stands.opened (all : ∀ id, Stands ℓ E M world id) (read : ∀ id declared value, world.declared id = some declared → declared.kind = .opaque → inside id = some value → ∀ levels : List (Metalean.Level ℓ), levels.length = declared.levels.length → M.constant id levels = value.means M (by_name declared.levels levels) fun _ => .prop) (id : Int) : Stands ℓ E M (world.opened inside) id := by
  have kept {id : Int} {declared : Declared} (known : (world.opened inside).declared id = some declared) (not : ∀ value, declared.kind ≠ .value value) : world.declared id = some declared := by
    obtain ⟨⟨_, _, _⟩, there, levels, type, same | ⟨_, value, _, same⟩⟩ := World.opened_known known
    · obtain ⟨_, _, _⟩ := declared; cases levels; cases type; cases same; exact there
    · exact absurd same (not value)
  have keeps {id : Int} {declared : Declared} {kind : Kind} (known : (world.opened inside).declared id = some declared) (is : declared.kind = kind) (not : ∀ value, kind ≠ .value value) : world.declared id = some declared := kept known (is ▸ not)
  exact {
    long := fun _ known => by obtain ⟨_, there, levels, _⟩ := World.opened_known known; rw [levels]; exact (all id).long _ there
    type := fun _ known => by obtain ⟨_, there, levels, type, _⟩ := World.opened_known known; rw [levels, type]; exact (all id).type _ there
    value := fun _ value known kind levels long => by
      obtain ⟨_, there, levels_, type, same | ⟨opaque_, _, is, same⟩⟩ := World.opened_known known <;> rw [levels_] at long ⊢ <;> rw [type]
      · exact (all id).value _ value there (same ▸ kind) levels long
      · cases same.symm.trans kind
        exact (congrArg (fun e => Defeq E #t[] (M.constant id levels) e _) (read id _ _ there opaque_ is levels long)).mp ((all id).type _ there levels long)
    iota := fun _ _ known kind => (all id).iota _ _ (keeps known kind nofun) kind
    proofs := fun other _ _ known kind => (all id).proofs other _ _ (keeps known kind nofun) kind
    quotient := fun _ _ _ known kind => (all id).quotient _ _ _ (keeps known kind nofun) kind
    joined := fun _ known kind => (all id).joined _ (keeps known kind nofun) kind
    compared := fun _ _ _ known kind => (all id).compared _ _ _ (keeps known kind nofun) kind
    shortcut := (all id).shortcut
    counts := (all id).counts
    texts := (all id).texts
    part := (all id).part
    single := fun single known => let ⟨level, stands⟩ := (all id).single single known
      ⟨level, fun other heads => stands.ranks other ⟨heads.head.trans World.opened_heads.head, heads.counting⟩, stands.proof, stands.long, stands.case_, stands.field, stands.unfolds, stands.eta⟩ }
/-- Where every constant stands without what computes at once, every one stands with it. -/
theorem Stands.bound (computed : world.Computed inside) (shut : (world.unbound.opened inside).Shut) (sane : E ⊢ ok) (all : ∀ id, Stands ℓ E M world.unbound id) (opened : ∀ id, Stands ℓ E M (world.unbound.opened inside) id) (id : Int) : Stands ℓ E M world id where
  long := (all id).long
  type := (all id).type
  value := (all id).value
  iota := (all id).iota
  proofs := (all id).proofs
  quotient := (all id).quotient
  joined := (all id).joined
  compared := (all id).compared
  counts := (all id).counts
  texts := (all id).texts
  part := (all id).part
  single := fun single known => let ⟨level, stands⟩ := (all id).single single known; ⟨level, fun other heads => stands.ranks other ⟨heads.head, heads.counting⟩, stands.proof, stands.long, stands.case_, stands.field, stands.unfolds, stands.eta⟩
  shortcut := fun kind counting known counts {_ Γ} good levels a b result A gives typed given_ free => by
    obtain ⟨_, declared, bare, reaches⟩ := computed id kind counting known counts
    obtain ⟨_, head⟩ := appList_head typed
    obtain rfl := List.length_eq_zero_iff.mp (((all id).long _ declared good levels _ head).trans (by rw [bare]; rfl))
    have number : ∀ count : Nat, (Term.numeral count).means M given_ free = (M.number count).wkClosed := fun count => by simp [Term.means, Term.meant, Meanings.literal, Term.count]
    have call : (Term.apply (.apply (.constant id []) (.numeral a)) (.numeral b)).means M given_ free = M.call id [] [(M.number a).wkClosed, (M.number b).wkClosed] := congrArg₂ Expr.app (congrArg₂ Expr.app rfl (number a)) (number b)
    have holds {t : Term} : Holds E M (world.unbound.opened inside) given_ Γ free .none t := ⟨fun _ _ => opened _, fun _ _ _ known => by simp [Hypotheses.none] at known⟩
    rw [← call] at typed ⊢
    exact ((reaches a b result gives).sound shut (fun _ _ _ _ _ _ => opened) sane good rfl holds holds.held).2.2 typed
#print axioms Stands.bound
end Language.Kernel
