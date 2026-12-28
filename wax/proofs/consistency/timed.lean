/- Worlds whose declarations came one after the other, no promise kept later: each stands in MetaLean once those before it do. Here a recursor may take each proof for its one case whatever that case is given, as the equality's does: what a derivation may name was there before. -/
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
theorem Single.Stands.narrower (within : smaller.Within world) {id : Int} {single : Single} {level : Level} (stands : single.Stands E M world id level) : single.Stands E M smaller id level where
  ranks := fun h levels parameters sort level' typed is => stands.ranks h levels parameters sort level' (typed.wider within) (is.wider within)
  proof := stands.proof
  long := stands.long
  case_ := stands.case_
  field := stands.field
  unfolds := stands.unfolds
  eta := stands.eta
theorem Stands.narrower (within : smaller.Within world) {id : Int} (stands : Stands E M world id) : Stands E M smaller id where
  long := fun ⟨_, _, _⟩ known => let ⟨_, there, _⟩ := within.declared known; stands.long _ there
  type := fun ⟨_, _, _⟩ known => let ⟨_, there, _⟩ := within.declared known; stands.type _ there
  value := fun ⟨_, _, _⟩ _ known kind => stands.value _ _ (within.known known (by simp only at kind; simp [kind])) kind
  iota := fun ⟨_, _, _⟩ _ known kind => stands.iota _ _ (within.known known (by simp only at kind; simp [kind])) kind
  proofs := fun _ ⟨_, _, _⟩ _ known kind => stands.proofs _ _ _ (within.known known (by simp only at kind; simp [kind])) kind
  quotient := fun ⟨_, _, _⟩ _ _ known kind made => stands.quotient _ _ _ (within.known known (by simp only at kind; simp [kind])) kind (within.made made)
  joined := fun ⟨_, _, _⟩ known kind => stands.joined _ (within.known known (by simp only at kind; simp [kind])) kind
  compared := fun ⟨_, _, _⟩ _ _ known kind truths => stands.compared _ _ _ (within.known known (by simp only at kind; simp [kind])) kind (within.truths truths)
  shortcut := fun kind counting known counts _ _ _ good levels a b result A gives => stands.shortcut kind counting (within.shortcut known) (within.counting counts) good levels a b result A (gives.wider within.signs)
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
/-- A constant of no ground stands once it has its type, computes to its value where it has one, and joins or compares texts where it is said to. -/
theorem World.Based.stands (based : world.Based ground) {id : Int} (apart : ¬ ground id) (part : ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped)
    (each : ∀ declared, world.declared id = some declared → (∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), levels.length ≠ declared.levels.length → M.constant id levels = untyped) ∧
      (∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length → E[#t[]] ⊢ M.constant id levels : declared.type.means M (by_name declared.levels levels) fun _ => .prop) ∧
      (∀ value, declared.kind = .value value → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length → M.constant id levels = value.means M (by_name declared.levels levels) fun _ => .prop) ∧
      (∀ facts, declared.kind ≠ .recursor facts) ∧ (∀ part, declared.kind ≠ .quotient part) ∧ ∀ operation, declared.kind = .texts operation → Operated E M world id declared operation) (sane : E ⊢ ok) : Stands E M world id where
  long := fun _ known _ _ _ good levels _ typed => by
    by_contra short
    rw [(each _ known).1 levels short] at typed
    exact untyped_is sane good (by simpa [untyped] using typed)
  type := fun _ known _ => (each _ known).2.1
  value := fun _ value known kind _ levels long => by rw [← (each _ known).2.2.1 value kind levels long]; exact (each _ known).2.1 levels long
  iota := fun _ _ known kind => absurd kind ((each _ known).2.2.2.1 _)
  proofs := fun _ _ _ known kind _ same => absurd (same ▸ based.recursors _ _ _ known kind) apart
  quotient := fun _ _ _ known kind => absurd kind ((each _ known).2.2.2.2.1 _)
  joined := fun _ known kind => ((each _ known).2.2.2.2.2 _ kind).joined rfl
  compared := fun _ _ _ known kind truths => ((each _ known).2.2.2.2.2 _ kind).compared rfl _ _ truths
  shortcut := fun _ _ known => absurd (based.shortcuts _ _ known) apart
  counts := fun _ known is => absurd (based.counts _ known id (by rw [is]; rfl)) apart
  texts := fun known => absurd (based.texts _ known id rfl) apart
  single := fun _ known => absurd (based.singles _ (by simp [known])) apart
  part := fun field => .inl (part field)

/-! ### Read one after the other -/

variable {values : Int → Option Term} {before : Int → Int → Prop}
open Classical in
/-- Each constant read as the value it was let in with, whose own constants are read so before it; the ground, what joins or compares texts, and all other words, as these say. -/
noncomputable def World.Timed.constants (timed : world.Timed ground values before) (words : Meanings ζ) : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0 :=
  timed.founded.fix (C := fun _ => {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0) fun id earlier {_} levels =>
    if ground id ∨ world.Operates id then words.constant id levels
    else if valued : ∃ declared value, world.declared id = some declared ∧ values id = some value ∧ levels.length = declared.levels.length then
      valued.choose_spec.choose.means (words.but fun used {_} levels => if came : before used id then earlier used came levels else words.constant used levels) (by_name valued.choose.levels levels) fun _ => .prop
    else untyped
noncomputable def World.Timed.meanings (timed : world.Timed ground values before) (words : Meanings ζ) : Meanings ζ := words.but (timed.constants words)
variable {words : Meanings ζ}
theorem World.Timed.ground_is (timed : world.Timed ground values before) {id : Int} (is : ground id ∨ world.Operates id) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} : (timed.meanings words).constant id levels = words.constant id levels := by
  change timed.constants words id levels = _
  rw [World.Timed.constants, WellFounded.fix_eq, ite_eq_left is]
theorem World.Timed.meanings_is (timed : world.Timed ground values before) {id : Int} {declared : Declared} {value : Term} (apart : ¬ (ground id ∨ world.Operates id)) (known : world.declared id = some declared) (is : values id = some value) {ℓ : Nat} (levels : List (Metalean.Level ℓ)) (long : levels.length = declared.levels.length) :
    (timed.meanings words).constant id levels = value.means (timed.meanings words) (by_name declared.levels levels) fun _ => .prop := by
  have some_ : ∃ declared value, world.declared id = some declared ∧ values id = some value ∧ levels.length = declared.levels.length := ⟨_, _, known, is, long⟩
  obtain ⟨known', is', _⟩ := some_.choose_spec.choose_spec
  have same : some_.choose = declared := Option.some.inj (known'.symm.trans known)
  have same' : some_.choose_spec.choose = value := Option.some.inj (is'.symm.trans is)
  change timed.constants words id levels = _
  rw [World.Timed.constants, WellFounded.fix_eq, ite_eq_right apart, dite_eq_left some_]
  have read : by_name some_.choose.levels levels = by_name declared.levels levels := by rw [same]
  refine (congrArg (fun given_ => Term.means _ given_ _ _) read).trans ((congrArg (fun value => Term.means _ _ value _) same').trans (Term.meant_named fun part among _ levels => ?_))
  split
  · rfl
  · next late =>
    obtain ⟨smaller, _, _, earlier, _, _, names, _⟩ := (timed.each _ _ known).resolve_left fun is => apart (.inl is)
    have inside := (earlier _ (names part.1 ⟨value, by simp [is], Term.uses_named among⟩)).resolve_right late
    exact (timed.ground_is (words := words) (.inl inside)).symm
theorem World.Timed.meanings_none (timed : world.Timed ground values before) {id : Int} (apart : ¬ (ground id ∨ world.Operates id)) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} (none_ : ¬ ∃ declared value, world.declared id = some declared ∧ values id = some value ∧ levels.length = declared.levels.length) : (timed.meanings words).constant id levels = untyped := by
  change timed.constants words id levels = _
  rw [World.Timed.constants, WellFounded.fix_eq, ite_eq_right apart, dite_eq_right none_]
/-- Every constant stands in MetaLean, once the ground does, and what joins and compares texts is read so. -/
theorem World.Timed.stands (sane : E ⊢ ok) (shut : world.Shut) (timed : world.Timed ground values before) (based : world.Based ground) (part : ∀ id, ¬ ground id → ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), words.projection id field e = untyped)
    (supposes_nothing : ∀ id declared, world.declared id = some declared → declared.kind = .postulate → ground id)
    (grounded : ∀ id, ground id → Stands E (timed.meanings words) world id) (operated : ∀ id declared operation, world.declared id = some declared → declared.kind = .texts operation → Operated E (timed.meanings words) world id declared operation) (id : Int) : Stands E (timed.meanings words) world id := by
  induction timed.founded.apply id with
  | intro id _ ih =>
    by_cases apart : ground id
    · exact grounded _ apart
    refine based.stands apart (part id apart) (fun declared known => ?_) sane
    obtain ⟨smaller, law, within, earlier, by_, licensed, names, owned⟩ := (timed.each _ _ known).resolve_left apart
    have shut_ := within.shut owned shut
    -- all there was before it stands, and what was not there says nothing
    have all : ∀ other, Stands E (timed.meanings words) smaller other := fun other => by
      by_cases inside : ground other
      · exact (grounded _ inside).narrower within
      by_cases there : smaller.declared other = none
      · refine World.Based.stands (ground := ground) (world := smaller) ⟨fun _ ⟨_, _, _⟩ _ known kind => based.recursors _ _ _ (within.known known (by simp only at kind; simp [kind])) kind, fun id is => based.singles id fun none_ => ?_, fun _ _ is => based.shortcuts _ _ (within.shortcut is), fun _ is => based.counts _ (within.counting is), fun _ is => based.texts _ (within.text is)⟩ inside (part other inside) (fun _ is => by rw [there] at is; cases is) sane
        obtain ⟨_, is⟩ := Option.ne_none_iff_exists'.mp is
        rw [within.single is] at none_; cases none_
      · exact (ih _ ((earlier _ there).resolve_left inside)).narrower within
    have takes : Takes E (timed.meanings words) smaller := fun _ _ _ _ _ _ => .inl all
    have holds {ℓ : Nat} {given_ : String → Metalean.Level ℓ} {t : Term} : Holds E (timed.meanings words) smaller given_ #t[] (fun _ => .prop) .none t := ⟨fun _ _ => all _, fun _ _ _ known => by simp [Hypotheses.none] at known⟩
    have type_ := fun {ℓ : Nat} (given_ : String → Metalean.Level ℓ) => (licensed.typed.choose_spec.choose_spec.1.sound shut_ takes sane .nil (holds (given_ := given_))).1
    have type_whole : declared.type.loose = 0 := (shut.types _ _ known).whole
    by_cases operates : world.Operates id
    · obtain ⟨other, operation, known', kind⟩ := operates
      cases known.symm.trans known'
      have operated := operated _ _ _ known kind
      refine ⟨operated.none_, fun {_} levels long => ?_, fun value is => absurd (kind.symm.trans is) nofun, fun _ is => absurd (kind.symm.trans is) nofun, fun _ is => absurd (kind.symm.trans is) nofun, fun other is => by cases kind.symm.trans is; exact operated⟩
      obtain ⟨text, truth, text_known, truth_known, same⟩ := licensed.row _ kind
      obtain ⟨yes, no, _, truths, there⟩ := truth_known
      obtain ⟨_, there', _⟩ := within.declared there
      obtain ⟨text_id, rfl⟩ := shut_.text _ text_known
      have typed := operated.type _ _ (within.text text_known) ⟨yes, no, _, within.truths truths, there'⟩ levels long
      obtain ⟨_, lies⟩ := typed.regular
      have truth_shut := shut_.types _ _ there
      have whole : (operation.type (.constant text_id []) truth).loose = 0 := by cases operation <;> simp [Texts.type, Term.loose, show truth.loose = 0 from truth_shut.whole]
      exact .defeqDF (same.sound shut_ takes sane .nil whole type_whole holds holds lies (type_ _)) typed
    · have apart' : ¬ (ground id ∨ world.Operates id) := fun is => is.elim apart operates
      have never : ∀ operation, declared.kind ≠ .texts operation := fun operation is => operates ⟨_, _, known, is⟩
      obtain ⟨value, is⟩ : ∃ value, values id = some value := by
        generalize offered_ : values id = offered at by_
        generalize kind_ : declared.kind = kind at by_ never
        cases by_ with
        | supposed => exact absurd (supposes_nothing _ _ known kind_) apart
        | texts operation => exact absurd rfl (never operation)
        | value | «opaque» => exact ⟨_, rfl⟩
      have reads := fun {ℓ : Nat} (levels : List (Metalean.Level ℓ)) long => timed.meanings_is (words := words) apart' known is levels long
      obtain ⟨_, value_typed, same⟩ := licensed.valued value is
      have only : (∀ other, declared.kind = .value other → other = value) ∧ (∀ facts, declared.kind ≠ .recursor facts) ∧ ∀ part, declared.kind ≠ .quotient part := by
        rw [is] at by_
        generalize declared.kind = kind at by_
        cases by_ <;> simp
      refine ⟨fun {_} levels short => timed.meanings_none apart' fun ⟨_, _, known', _, long⟩ => short (by cases known.symm.trans known'; exact long), fun {_} levels long => ?_, fun other kind {_} levels long => by rw [only.1 _ kind]; exact reads levels long, only.2.1, only.2.2, fun operation kind => absurd kind (never operation)⟩
      obtain ⟨v_, whole, _, _⟩ := value_typed.sound shut_ takes sane .nil (holds (given_ := by_name declared.levels levels))
      obtain ⟨_, g_⟩ := v_.regular
      rw [reads levels long]
      exact .defeqDF (same.sound shut_ takes sane .nil whole type_whole holds holds g_ (type_ _)) v_
#print axioms World.Timed.stands
end Language.Kernel
