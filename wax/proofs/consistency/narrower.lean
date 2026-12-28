/- What stands in a world stands in one with less, and what is left to show of a constant that is no type, no case and no recursor. -/
import grounded
namespace Language.Kernel
open Metalean

variable {world smaller : World} {ζ : Sigs} {E : Env ζ} {M : Meanings ζ}
/-! ### What stands in a world stands in one with less -/

theorem World.Within.shut (within : smaller.Within world) (owned : ∀ id, smaller.single id ≠ none → smaller.declared id ≠ none) (shut : world.Shut) : smaller.Shut where
  types := fun _ ⟨_, _, _⟩ known => by obtain ⟨_, there, _⟩ := within.declared known; have := shut.types _ _ there; exact this
  values := fun _ ⟨_, _, _⟩ _ known kind => shut.values _ _ _ (within.known known (by simp only at kind; simp [kind])) kind
  rules := fun _ ⟨_, _, _⟩ _ known kind => shut.rules _ _ _ (within.known known (by simp only at kind; simp [kind])) kind
  counting := fun _ known => shut.counting _ (within.counting known)
  signs := fun _ _ known => shut.signs _ _ (within.signs known)
  truths := fun _ _ known => shut.truths _ _ (within.truths known)
  text := fun _ known => shut.text _ (within.text known)
  singles := fun id _ known => by
    obtain ⟨is, declared, there, long⟩ := shut.singles _ _ (within.single known)
    obtain ⟨⟨_, _, _⟩, here⟩ := Option.ne_none_iff_exists'.mp (owned id (by rw [known]; nofun))
    obtain ⟨_, now, _⟩ := within.declared here
    cases there.symm.trans now
    exact ⟨is, _, here, long⟩
theorem Single.Stands.narrower (within : smaller.Within world) {id : Int} {single : Single} {level : Level} (stands : single.Stands ℓ E M world id level) : single.Stands ℓ E M smaller id level where
  ranks := fun other heads h levels parameters sort level' typed is => by
    -- where the smaller does not declare it, no such term is typed
    cases known : smaller.declared id with
    | none =>
      obtain ⟨_, head⟩ := typed.applied_head
      have none_ := heads.head
      rw [known, Option.map_none, Option.map_eq_none_iff] at none_
      cases head with
      | constant there => cases none_.symm.trans there
      | number is => cases is
    | some declared =>
      obtain ⟨_, there, _⟩ := within.declared (names := declared.levels) (type := declared.type) (kind := declared.kind) known
      exact stands.ranks other ⟨heads.head.trans (by rw [known, there]; rfl), fun counting is => within.counting (heads.counting counting is)⟩ h levels parameters sort level' typed is
  proof := stands.proof
  long := stands.long
  case_ := stands.case_
  field := stands.field
  unfolds := stands.unfolds
  eta := stands.eta
theorem Stands.narrower (within : smaller.Within world) {id : Int} (stands : Stands ℓ E M world id) : Stands ℓ E M smaller id where
  long := fun ⟨_, _, _⟩ known => let ⟨_, there, _⟩ := within.declared known; stands.long _ there
  type := fun ⟨_, _, _⟩ known => let ⟨_, there, _⟩ := within.declared known; fun levels => stands.type _ there levels
  value := fun ⟨_, _, _⟩ _ known kind => stands.value _ _ (within.known known (by simp only at kind; simp [kind])) kind
  iota := fun ⟨_, _, _⟩ _ known kind => stands.iota _ _ (within.known known (by simp only at kind; simp [kind])) kind
  proofs := fun _ ⟨_, _, _⟩ _ known kind => stands.proofs _ _ _ (within.known known (by simp only at kind; simp [kind])) kind
  quotient := fun ⟨_, _, _⟩ _ _ known kind made => stands.quotient _ _ _ (within.known known (by simp only at kind; simp [kind])) kind (within.made made)
  joined := fun ⟨_, _, _⟩ known kind => stands.joined _ (within.known known (by simp only at kind; simp [kind])) kind
  compared := fun ⟨_, _, _⟩ _ _ known kind truths => stands.compared _ _ _ (within.known known (by simp only at kind; simp [kind])) kind (within.truths truths)
  shortcut := fun kind counting known counts _ _ good levels a b result A gives => stands.shortcut kind counting (within.shortcut known) (within.counting counts) good levels a b result A (gives.wider within.signs)
  counts := fun _ known => stands.counts _ (within.counting known)
  texts := fun known => stands.texts (within.text known)
  single := fun _ known => let ⟨level, stands⟩ := stands.single _ (within.single known); ⟨level, stands.narrower within⟩
  part := stands.part
/-- What the ground of a world is, and what else computes there: nothing. -/
structure World.Based (world : World) (ground : Int → Prop) : Prop where
  recursors : ∀ id declared facts, world.declared id = some declared → declared.kind = .recursor facts → ground facts.of
  singles : ∀ id, world.single id ≠ none → ground id
  shortcuts : ∀ id kind, world.shortcut id kind → ground id
  counts : ∀ counting, world.counting = some counting → ∀ id, counting.number.uses id → ground id
  texts : ∀ type, world.text = some type → ∀ id, type.uses id → ground id
variable {ground : Int → Prop}
theorem World.Based.narrower (based : world.Based ground) (within : smaller.Within world) : smaller.Based ground where
  recursors := fun _ ⟨_, _, _⟩ _ known kind => based.recursors _ _ _ (within.known known (by simp only at kind; simp [kind])) kind
  singles := fun id is => based.singles id fun none_ => by
    obtain ⟨_, is⟩ := Option.ne_none_iff_exists'.mp is
    rw [within.single is] at none_; cases none_
  shortcuts := fun _ _ is => based.shortcuts _ _ (within.shortcut is)
  counts := fun _ is => based.counts _ (within.counting is)
  texts := fun _ is => based.texts _ (within.text is)
theorem Operated.narrower (within : smaller.Within world) {id : Int} {declared : Declared} {operation : Texts} (operated : Operated E M world id declared operation) : Operated E M smaller id declared operation where
  none_ := operated.none_
  type := fun text truth known ⟨yes, no, _, truths, there⟩ => let ⟨_, there', _⟩ := within.declared there; operated.type text truth (within.text known) ⟨yes, no, _, within.truths truths, there'⟩
  joined := operated.joined
  compared := fun is yes no truths => operated.compared is yes no (within.truths truths)
theorem World.Within.then {larger : World} (one : smaller.Within world) (other : world.Within larger) : smaller.Within larger where
  declared := fun is => let ⟨now, there, same⟩ := one.declared is; let ⟨later, there', same'⟩ := other.declared there; ⟨later, there', by rcases same with rfl | rfl; exacts [.inl rfl, same']⟩
  block := fun is => other.block (one.block is)
  shortcut := fun is => other.shortcut (one.shortcut is)
  counting := fun is => other.counting (one.counting is)
  signs := fun is => other.signs (one.signs is)
  text := fun is => other.text (one.text is)
  truths := fun is => other.truths (one.truths is)
  made := fun is => other.made (one.made is)
/-- A constant of no ground stands once it has its type, computes to its value where it has one, computes at each value made of a quotient where it is a function on one, and joins or compares texts where it is said to. -/
theorem World.Based.stands (based : world.Based ground) {id : Int} (apart : ¬ ground id) (part : ∀ field, (∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped) ∨ ∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = .proj (field - 1).toNat e)
    (each : ∀ declared, world.declared id = some declared → (∀ (levels : List (Metalean.Level ℓ)), levels.length ≠ declared.levels.length → M.constant id levels = untyped) ∧
      (∀ (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length → E[#t[]] ⊢ M.constant id levels : declared.type.means M (by_name declared.levels levels) fun _ => .prop) ∧
      (∀ value, declared.kind = .value value → ∀ (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length → M.constant id levels = value.means M (by_name declared.levels levels) fun _ => .prop) ∧
      (∀ facts, declared.kind ≠ .recursor facts) ∧ (∀ part maker, declared.kind = .quotient part → world.made = some maker → part.Computes ℓ E M id maker) ∧ ∀ operation, declared.kind = .texts operation → Operated E M world id declared operation) (sane : E ⊢ ok) : Stands ℓ E M world id where
  long := fun _ known _ _ good levels _ typed => by
    by_contra short
    rw [(each _ known).1 levels short] at typed
    exact untyped_is sane good (by simpa [untyped] using typed)
  type := fun _ known => (each _ known).2.1
  value := fun _ value known kind levels long => by rw [← (each _ known).2.2.1 value kind levels long]; exact (each _ known).2.1 levels long
  iota := fun _ _ known kind => absurd kind ((each _ known).2.2.2.1 _)
  proofs := fun _ _ _ known kind _ same => absurd (same ▸ based.recursors _ _ _ known kind) apart
  quotient := fun _ _ _ known => (each _ known).2.2.2.2.1 _ _
  joined := fun _ known kind => ((each _ known).2.2.2.2.2 _ kind).joined rfl
  compared := fun _ _ _ known kind truths => ((each _ known).2.2.2.2.2 _ kind).compared rfl _ _ truths
  shortcut := fun _ _ known => absurd (based.shortcuts _ _ known) apart
  counts := fun _ known is => absurd (based.counts _ known id (by rw [is]; rfl)) apart
  texts := fun known => absurd (based.texts _ known id rfl) apart
  single := fun _ known => absurd (based.singles _ (by simp [known])) apart
  part := part
/-- What rests on this ground rests on a wider one. -/
theorem World.Based.wider {more : Int → Prop} (based : world.Based ground) (within : ∀ id, ground id → more id) : world.Based more :=
  ⟨fun _ _ _ known kind => within _ (based.recursors _ _ _ known kind), fun id is => within _ (based.singles id is), fun _ _ is => within _ (based.shortcuts _ _ is), fun _ known _ is => within _ (based.counts _ known _ is), fun _ known _ is => within _ (based.texts _ known _ is)⟩
/-- What the rules let in is well said in MetaLean once every constant of the world that lets it in stands: its type is one, and its value has that type. -/
theorem Licensed.stood {declared : Declared} {law : Bool} {offered : Option Term} (licensed : Licensed world .none declared law offered) (shut : world.Shut) (all : ∀ id, Stands ℓ E M world id) (sane : E ⊢ ok) (given_ : String → Metalean.Level ℓ) :
    E[#t[]] ⊢ declared.type.means M given_ (fun _ => .prop) typ ∧ ∀ value, offered = some value → E[#t[]] ⊢ value.means M given_ (fun _ => .prop) : declared.type.means M given_ fun _ => .prop := by
  have takes : Takes ℓ E M world := fun _ _ _ _ _ _ => all
  have holds {t : Term} : Holds E M world given_ #t[] (fun _ => .prop) .none t := ⟨fun _ _ => all _, fun _ _ _ known => by simp [Hypotheses.none] at known⟩
  obtain ⟨sort, level, type_typed, is, _⟩ := licensed.typed
  obtain ⟨t_, sort_whole, _, _⟩ := type_typed.sound shut takes sane .nil holds
  obtain ⟨_, s_⟩ := t_.regular
  have lies := Defeq.defeqDF ((is.sound shut takes sane .nil sort_whole holds holds.held).2.2 s_) t_
  refine ⟨⟨_, lies⟩, fun value is => ?_⟩
  obtain ⟨_, value_typed, same⟩ := licensed.valued value is
  obtain ⟨v_, whole_, _, _⟩ := value_typed.sound shut takes sane .nil holds
  obtain ⟨_, g_⟩ := v_.regular
  exact .defeqDF (same.sound shut takes sane .nil whole_ type_typed.whole holds holds g_ t_) v_
end Language.Kernel
