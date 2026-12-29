/- What a world's rules speak of is closed, and what a reading rests on: the constants a term names. -/
import sound
import linked
namespace Language.Kernel
open Metalean

variable {ζ : Sigs} {ℓ n : Nat} {given_ : String → Metalean.Level ℓ}
/-- No word has a meaning. -/
def Meanings.nothing {ζ : Sigs} : Meanings ζ := ⟨fun _ _ _ => untyped, fun _ _ => untyped, fun _ _ => untyped, fun _ _ _ _ _ => untyped, rfl⟩
/-- The same words but for the constants, which are read as these say. -/
def Meanings.but (M : Meanings ζ) (constant : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0) : Meanings ζ := { M with constant := constant }
/-- The reading rests on the constants the term names alone. -/
theorem Term.meant_named {M : Meanings ζ} {constant constant' : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0} {t : Term} (same : ∀ part ∈ t.named, ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), constant part.1 levels = constant' part.1 levels) :
    ∀ {n : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n}, t.meant (M.but constant) given_ free bound = t.meant (M.but constant') given_ free bound := by
  induction t with
  | constant id levels => intros; simp only [Term.meant, Meanings.but]; rw [same (id, levels.length) (by simp [Term.named])]
  | lambda _ _ ih jh | pi _ _ ih jh | apply _ _ ih jh => intros; simp only [Term.meant, ih fun _ is => same _ (List.mem_append_left _ is), jh fun _ is => same _ (List.mem_append_right _ is)]
  | letIn _ _ _ ih jh kh =>
    intros; simp only [Term.meant, ih fun _ is => same _ (List.mem_append_left _ (List.mem_append_left _ is)), jh fun _ is => same _ (List.mem_append_left _ (List.mem_append_right _ is)), kh fun _ is => same _ (List.mem_append_right _ is)]
  | projection _ _ _ ih => intros; simp only [Term.meant, ih same]; rfl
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

theorem Fit.loose {world : World} {types : List Term} {t : Term} : ∀ {depth : Nat}, Fit world types depth t → t.loose ≤ depth := by
  induction t with
  | bound index => intro depth is; exact is
  | lambda _ _ ih jh | pi _ _ ih jh => intro depth ⟨a, b⟩; have := ih a; have := jh b; simp only [Term.loose]; omega
  | apply _ _ ih jh => intro depth ⟨a, b⟩; have := ih a; have := jh b; simp only [Term.loose]; omega
  | letIn _ _ _ ih jh kh => intro depth ⟨a, b, c⟩; have := ih a; have := jh b; have := kh c; simp only [Term.loose]; omega
  | projection _ _ _ ih => intro depth ⟨_, a⟩; exact ih a
  | _ => intros; simp [Term.loose]
theorem Fit.shut {world : World} {names : List String} {t : Term} (fit : Fit world [] 0 t) (own : ∀ name ∈ t.parameters, name ∈ names) : t.Shut names := ⟨Nat.le_zero.mp fit.loose, fit.bare, own⟩
/-- What a world's rules speak of names no level parameter but its own, and the counts and the texts are constants. -/
structure World.Owned (world : World) : Prop where
  types : ∀ id declared, world.declared id = some declared → ∀ name ∈ declared.type.parameters, name ∈ declared.levels
  values : ∀ id declared value, world.declared id = some declared → declared.kind = .value value → ∀ name ∈ value.parameters, name ∈ declared.levels
  rules : ∀ id declared facts, world.declared id = some declared → declared.kind = .recursor facts → ∀ rule ∈ facts.rules, ∀ name ∈ rule.parameters, name ∈ declared.levels
  counting : ∀ counting, world.counting = some counting → (∃ number zero successor, counting.number = .constant number [] ∧ counting.zero = .constant zero [] ∧ counting.successor = .constant successor []) ∧ counting.yes.parameters = [] ∧ counting.no.parameters = []
  signs : ∀ natural negative, world.signs = some (natural, negative) → natural.parameters = [] ∧ negative.parameters = []
  truths : ∀ yes no, world.truths = some (yes, no) → yes.parameters = [] ∧ no.parameters = []
  text : ∀ type, world.text = some type → ∃ id, type = .constant id []
  singles : ∀ id single, world.single id = some single → ∀ name ∈ single.type.parameters, name ∈ single.levels
theorem World.Settled.shut {world : World} (settled : world.Settled) (owned : world.Owned) : world.Shut where
  types := fun _ _ known => (settled.whole.types _ _ known).shut (owned.types _ _ known)
  values := fun _ _ _ known kind => (settled.whole.values _ _ _ known kind).shut (owned.values _ _ _ known kind)
  rules := fun _ _ _ known kind _ among => (settled.whole.rules _ _ _ known kind _ among).shut (owned.rules _ _ _ known kind _ among)
  counting := fun _ known => ⟨(owned.counting _ known).1, (settled.whole.counting _ known _ (by simp)).shut (by simp [(owned.counting _ known).2.1]), (settled.whole.counting _ known _ (by simp)).shut (by simp [(owned.counting _ known).2.2])⟩
  signs := fun _ _ known => ⟨(settled.whole.signs _ _ known).1.shut (by simp [(owned.signs _ _ known).1]), (settled.whole.signs _ _ known).2.shut (by simp [(owned.signs _ _ known).2])⟩
  truths := fun _ _ known => ⟨(settled.whole.truths _ _ known).1.shut (by simp [(owned.truths _ _ known).1]), (settled.whole.truths _ _ known).2.shut (by simp [(owned.truths _ _ known).2])⟩
  text := owned.text
  singles := fun _ _ known => ⟨(settled.whole.structures _ _ known).1.shut (owned.singles _ _ known), (settled.whole.structures _ _ known).2⟩

/-- What is only supposed supposes nothing: but for these ids, a value of its type vouches for each such declaration, and nothing comes back to itself by what declarations and these values name. So a value may name what is supposed too, once that has one itself. -/
structure World.Vouched (world : World) (all : Dependences) (apart : Int → Prop) (vouching : Int → Option Term) : Prop where
  each : ∀ id declared, world.declared id = some declared → declared.kind = .postulate → apart id ∨ ∃ value, vouching id = some value ∧ Licensed world .none declared false (some value)
  founded : WellFounded fun used id => all.Names id used ∨ ∃ value, vouching id = some value ∧ value.uses used
/-- What each declaration names, in the value that vouches for it too. -/
def Dependences.vouched (all : Dependences) (vouching : Int → Option Term) : Dependences := fun id => some ⟨fun used => all.Names id used ∨ ∃ value, vouching id = some value ∧ value.uses used, True⟩
variable {world : World} {all : Dependences}
theorem Dependences.vouched_names {vouching : Int → Option Term} {id used : Int} : (all.vouched vouching).Names id used ↔ all.Names id used ∨ ∃ value, vouching id = some value ∧ value.uses used := by simp [Dependences.Names, Dependences.vouched]
variable {E : Env ζ}
/-- What joins or compares texts is read so: as nothing where it is not given its own levels, else as a function of two texts that computes as the rules say. -/
structure Operated (E : Env ζ) (M : Meanings ζ) (world : World) (id : Int) (declared : Declared) (operation : Texts) : Prop where
  none_ : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), levels.length ≠ declared.levels.length → M.constant id levels = untyped
  type : ∀ text truth, world.text = some text → world.Truth truth → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length → E[#t[]] ⊢ M.constant id levels : (operation.type text truth).means M (by_name declared.levels levels) fun _ => .prop
  joined : operation = .joined → ∀ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels one other A, E[Γ] ⊢ M.call id levels [(M.text one).wkClosed, (M.text other).wkClosed] : A →
    E[Γ] ⊢ M.call id levels [(M.text one).wkClosed, (M.text other).wkClosed] ≡ (M.text (one ++ other)).wkClosed : A
  compared : operation = .equal → ∀ yes no, world.truths = some (yes, no) → ∀ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels one other A, E[Γ] ⊢ M.call id levels [(M.text one).wkClosed, (M.text other).wkClosed] : A →
    ∀ (given_ : String → Metalean.Level ℓ) free, E[Γ] ⊢ M.call id levels [(M.text one).wkClosed, (M.text other).wkClosed] ≡ (if one = other then yes else no).means M given_ free : A
end Language.Kernel
