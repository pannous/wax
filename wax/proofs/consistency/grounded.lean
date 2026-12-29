/- A world stands in MetaLean once some constants of its own do, its types with cases for one, and each other one has a value: read as that value,
   in the order of what names what. -/
import sound
namespace Language.Kernel
open Metalean
open scoped Metalean.Domain

/-- A world whose constants all stand in an environment of MetaLean without axioms of its own proves no falsehood. -/
theorem consistent_standing {ζ : Sigs} {E : Env ζ} {M : Meanings ζ} {world : World} (since : Env.Prefix ClassicalEnv.E E) (axiomless : since.Forall (¬IsAxiom ·)) (sane : E ⊢ ok) (shut : world.Shut) (stands : ∀ id, Stands E M world id) : ¬ ∃ proof, Typed world .none proof falsehood := by
  rintro ⟨proof, typed⟩
  have proven := (typed.sound shut (fun _ _ _ _ _ _ => .inl stands) sane .nil (given_ := fun _ => (.zero : Metalean.Level 0)) (free := fun _ => .prop) ⟨fun id _ => stands id, fun _ _ _ known => by simp [Hypotheses.none] at known⟩).1
  have m := ClassicalEnv.model.{0}.extend since axiomless sane
  simpa using (m.soundness (m.separates sane) (t := .falseTy) proven ![] .nil).mem
#print axioms consistent_standing

/-- What is given where no function is: nothing gives it a type. -/
def untyped {ζ : Sigs} {ℓ n : Nat} : Expr ζ ℓ n := .app .prop .prop
theorem untyped_is {ζ : Sigs} {E : Env ζ} (sane : E ⊢ ok) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) {A : Expr ζ ℓ n} : ¬ E[Γ] ⊢ untyped : A := fun typed => by
  obtain ⟨_, _, function_, _⟩ := Defeq.app_inv typed
  have e := congrArg unpack (typeValue_eq sane good (Defeq.sort_inv function_))
  simp [value, eval_eq E Γ (.sort _), eval_pi, pi, evaluate] at e

variable {ζ : Sigs} {ℓ n : Nat} {given_ : String → Metalean.Level ℓ}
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

/-- What a world keeps of each declaration, whatever steps it came by: some constants are its ground, and each other one was let in by itself, licensed as the world is now. -/
structure World.Stepped (world : World) (all : Dependences) (ground : Int → Prop) : Prop where
  each : ∀ id declared, world.declared id = some declared → ground id ∨ ∃ law offered, declared.kind.By law offered ∧ Licensed world .none declared law offered ∧ ∀ used, Uses (declared.type :: offered.toList) used → all.Names id used
  /-- no declaration comes back to itself -/
  founded : WellFounded fun used id => all.Names id used
/-- A constant that joins or compares texts. -/
def World.Operates (world : World) (id : Int) : Prop := ∃ declared operation, world.declared id = some declared ∧ declared.kind = .texts operation
/-- The ground is whole. -/
structure World.Told (world : World) (all : Dependences) (ground : Int → Prop) : Prop extends World.Stepped world all ground where
  /-- the ground brings nothing but ground, and so do literals -/
  brings : ∀ one id, ground one → world.Brings one id → ground id
  counts : ∀ counting, world.counting = some counting → ∀ id, counting.number.uses id ∨ counting.zero.uses id ∨ counting.successor.uses id → ground id
  texts : ∀ type, world.text = some type → ∀ id, type.uses id → ground id
  recursors : ∀ id declared facts, world.declared id = some declared → declared.kind = .recursor facts → facts.k = true → ground facts.of ∧ ∀ case (h : Hypotheses) levels arguments type, facts.cases[0]? = some case → Typed world h ((Term.constant case levels).applied arguments) type → arguments = []
  /-- a type of one case is ground, and so is what computes at once -/
  singles : ∀ id, world.single id ≠ none → ground id
  shortcuts : ∀ id kind, world.shortcut id kind → ground id
  /-- the truths a comparison of texts gives are ground -/
  truths : ∀ yes no, world.truths = some (yes, no) → ∀ id, yes.rests world id ∨ no.rests world id → ground id
theorem Licensed.wider {larger : World} (within : world.Within larger) {declared : Declared} {law : Bool} {offered : Option Term} (h : Licensed world .none declared law offered) : Licensed larger .none declared law offered where
  owns := h.owns
  typed := let ⟨sort, level, typed, is, zero⟩ := h.typed; ⟨sort, level, typed.wider within, is.wider within, zero⟩
  valued := fun value is => let ⟨given', typed, same⟩ := h.valued value is; ⟨given', typed.wider within, same.wider within⟩
  row := fun operation is => let ⟨text, truth, known, ⟨id, no, _, truths, there⟩, same⟩ := h.row operation is; let ⟨now, there, _⟩ := within.declared there; ⟨text, truth, within.text known, ⟨id, no, now, within.truths truths, there⟩, same.wider within⟩
/-- A declaration none of whose names comes to it leaves no circle. -/
theorem Dependences.founded_with {all : Dependences} {id : Int} {one : Dependence} (founded : WellFounded fun used id => all.Names id used) (apart : ∀ used, one.names used → ¬ all.Reaches used id) : WellFounded fun used other => (all.with id one).Names other used := by
  have still {other used : Int} (not : other ≠ id) (names : (all.with id one).Names other used) : all.Names other used := by simpa [Dependences.Names, Dependences.with, not] using names
  have away : ∀ other, ¬ all.Reaches other id → Acc (fun used other => (all.with id one).Names other used) other := fun other => by
    induction founded.apply other with
    | intro other _ ih =>
      intro never
      have not : other ≠ id := fun same => never (same ▸ .here)
      exact ⟨_, fun used names => ih used (still not names) fun reaches => never (.through (still not names) reaches)⟩
  have here : Acc (fun used other => (all.with id one).Names other used) id := ⟨_, fun used names => away used (apart used (by simpa [Dependences.Names, Dependences.with] using names))⟩
  refine ⟨fun other => ?_⟩
  induction founded.apply other with
  | intro other _ ih =>
    by_cases same : other = id
    · exact same ▸ here
    · exact ⟨_, fun used names => ih used (still same names)⟩
/-- One more declaration, supposed or not, is told of as those before it are. -/
theorem World.Stepped.with {world : World} {all : Dependences} {ground : Int → Prop} (told : world.Stepped all ground) {id : Int} {declared : Declared} {own : Prop} {law : Bool} {offered : Option Term} (free : world.Free id declared) (by_ : declared.kind.By law offered) (licensed : Licensed world .none declared law offered)
    (apart : ∀ used, Uses (declared.type :: offered.toList) used → ¬ all.Reaches used id) : (world.with id declared).Stepped (all.with id ⟨Uses (declared.type :: offered.toList), own⟩) ground where
  each := fun other known at_ => by
    have within : world.Within (world.with id declared) := World.with_within free
    by_cases same : other = id
    · subst same; rw [World.with_here] at at_; cases at_
      exact .inr ⟨law, offered, by_, licensed.wider within, fun used uses => ⟨_, by simp [Dependences.with]; rfl, uses⟩⟩
    · rw [World.with_apart same] at at_
      exact (told.each _ _ at_).imp_right fun ⟨law, offered, by_, licensed, names⟩ => ⟨law, offered, by_, licensed.wider within, fun used uses => by simpa [Dependences.Names, Dependences.with, same] using names used uses⟩
  founded := Dependences.founded_with told.founded apart
/-- A value that is read names only the level parameters of its declaration. -/
theorem World.Stepped.value_own {world : World} {all : Dependences} {ground : Int → Prop} (stepped : world.Stepped all ground) {id : Int} {declared : Declared} {value : Term} (known : world.declared id = some declared) (apart : ¬ ground id) (kind : declared.kind = .value value) : ∀ name ∈ value.parameters, name ∈ declared.levels := by
  obtain ⟨_, _, by_, licensed, _⟩ := (stepped.each _ _ known).resolve_left apart
  rw [kind] at by_; cases by_; exact licensed.owns _ (by simp)
/-- The same declarations with more told of them, and more ground. -/
theorem World.Stepped.wider {world larger : World} {all : Dependences} {ground more : Int → Prop} (stepped : world.Stepped all ground) (within : world.Within larger) (still : larger.declared = world.declared) (grown : ∀ id, ground id → more id) : larger.Stepped all more where
  each := fun id declared known => (stepped.each id declared (still ▸ known)).imp (grown id) fun ⟨law, offered, by_, licensed, names⟩ => ⟨law, offered, by_, licensed.wider within, names⟩
  founded := stepped.founded
/-- The declaration of this id, and the value it was let in with, or one that vouches for it where it is only supposed. -/
structure World.Offers (world : World) (all : Dependences) (id : Int) (declared : Declared) (value : Term) : Prop where
  known : world.declared id = some declared
  by_ : ∃ law, (declared.kind.By law (some value) ∨ declared.kind = .postulate) ∧ Licensed world .none declared law (some value)
  own : ∀ term ∈ [declared.type, value], ∀ name ∈ term.parameters, name ∈ declared.levels
  names : ∀ used, Uses [declared.type, value] used → all.Names id used
/-- Each constant that is only supposed is ground, or has a value of its type that vouches for it, of whose names is told. -/
def World.Valued (world : World) (all : Dependences) (ground : Int → Prop) : Prop := ∀ id declared, world.declared id = some declared → declared.kind = .postulate → ground id ∨ ∃ value, Licensed world .none declared false (some value) ∧ ∀ used, value.uses used → all.Names id used
/-- What is only supposed supposes nothing: but for these ids, a value of its type vouches for each such declaration, and nothing comes back to itself by what declarations and these values name. So a value may name what is supposed too, once that has one itself. -/
structure World.Vouched (world : World) (all : Dependences) (apart : Int → Prop) (vouching : Int → Option Term) : Prop where
  each : ∀ id declared, world.declared id = some declared → declared.kind = .postulate → apart id ∨ ∃ value, vouching id = some value ∧ Licensed world .none declared false (some value)
  founded : WellFounded fun used id => all.Names id used ∨ ∃ value, vouching id = some value ∧ value.uses used
/-- What each declaration names, in the value that vouches for it too. -/
def Dependences.vouched (all : Dependences) (vouching : Int → Option Term) : Dependences := fun id => some ⟨fun used => all.Names id used ∨ ∃ value, vouching id = some value ∧ value.uses used, True⟩
variable {world : World} {all : Dependences} {ground : Int → Prop}
theorem Dependences.vouched_names {vouching : Int → Option Term} {id used : Int} : (all.vouched vouching).Names id used ↔ all.Names id used ∨ ∃ value, vouching id = some value ∧ value.uses used := by simp [Dependences.Names, Dependences.vouched]
theorem World.Vouched.stepped {apart : Int → Prop} {vouching : Int → Option Term} (vouched : world.Vouched all apart vouching) (stepped : world.Stepped all ground) : world.Stepped (all.vouched vouching) ground where
  each := fun id declared known => (stepped.each id declared known).imp_right fun ⟨law, offered, by_, licensed, names⟩ => ⟨law, offered, by_, licensed, fun used uses => Dependences.vouched_names.mpr (.inl (names used uses))⟩
  founded := by simpa only [Dependences.vouched_names] using vouched.founded
theorem World.Vouched.valued {apart : Int → Prop} {vouching : Int → Option Term} (vouched : world.Vouched all apart vouching) (based : ∀ id, apart id → ground id) : world.Valued (all.vouched vouching) ground := fun id declared known kind =>
  (vouched.each id declared known kind).imp (based id) fun ⟨value, is, licensed⟩ => ⟨value, licensed, fun _ uses => Dependences.vouched_names.mpr (.inr ⟨value, is, uses⟩)⟩
/-- Where nothing is only supposed, nothing needs a value to vouch for it. -/
theorem World.Stepped.vouched {apart : Int → Prop} (stepped : world.Stepped all ground) (supposes_nothing : ∀ id declared, world.declared id = some declared → declared.kind = .postulate → apart id) : world.Vouched all apart fun _ => none where
  each := fun id declared known kind => .inl (supposes_nothing id declared known kind)
  founded := by simpa using stepped.founded
theorem World.Told.offers (told : world.Told all ground) (valued : world.Valued all ground) {id : Int} {declared : Declared} (known : world.declared id = some declared) (apart : ¬ (ground id ∨ world.Operates id)) : ∃ value, world.Offers all id declared value := by
  obtain ⟨law, offered, by_, licensed, names⟩ := (told.each _ _ known).resolve_left fun is => apart (.inl is)
  cases offered with
  | some value => exact ⟨value, known, ⟨law, .inl by_, licensed⟩, licensed.owns, names⟩
  | none =>
    by_cases supposed : declared.kind = .postulate
    · obtain ⟨value, vouched, own⟩ := (valued _ _ known supposed).resolve_left fun is => apart (.inl is)
      refine ⟨value, known, ⟨false, .inr supposed, vouched⟩, vouched.owns, fun used ⟨term, among, uses⟩ => ?_⟩
      rcases List.mem_cons.mp among with rfl | among
      · exact names _ ⟨_, List.mem_cons_self, uses⟩
      · exact own _ (List.mem_singleton.mp among ▸ uses)
    have never := fun is => supposed is
    have never' := fun operation is => apart (.inr ⟨_, operation, known, is⟩)
    generalize declared.kind = kind at by_ never never'
    cases by_ with
    | supposed => exact absurd rfl never
    | texts operation => exact absurd rfl (never' operation)
/-- A value the declaration computes to is the one it was let in with. -/
theorem World.Offers.value_is {world : World} {all : Dependences} {id : Int} {declared : Declared} {value other : Term} (offers : world.Offers all id declared value) (kind : declared.kind = .value other) : other = value := by
  obtain ⟨law, by_ | by_, _⟩ := offers.by_ <;> rw [kind] at by_ <;> cases by_; rfl

open Classical in
/-- Each constant read as the value it was let in with, whose own constants are read so before it; the ground, what joins or compares texts, and all other words, as these say. -/
noncomputable def World.Told.constants (told : world.Told all ground) (words : Meanings ζ) : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0 :=
  told.founded.fix (C := fun _ => {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0) fun id earlier {_} levels =>
    if ground id ∨ world.Operates id then words.constant id levels
    else if offers : ∃ declared value, world.Offers all id declared value ∧ levels.length = declared.levels.length then
      offers.choose_spec.choose.means (words.but fun used {_} levels => if names : all.Names id used then earlier used names levels else .prop) (by_name offers.choose.levels levels) fun _ => .prop
    else untyped
noncomputable def World.Told.meanings (told : world.Told all ground) (words : Meanings ζ) : Meanings ζ := words.but (told.constants words)
variable {words : Meanings ζ}
theorem World.Told.ground_is (told : world.Told all ground) {id : Int} (is : ground id ∨ world.Operates id) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} : (told.meanings words).constant id levels = words.constant id levels := by
  change told.constants words id levels = _
  rw [World.Told.constants, WellFounded.fix_eq, ite_eq_left is]
theorem World.Told.meanings_is (told : world.Told all ground) {id : Int} {declared : Declared} {value : Term} (apart : ¬ (ground id ∨ world.Operates id)) (offers : world.Offers all id declared value) {ℓ : Nat} (levels : List (Metalean.Level ℓ)) (long : levels.length = declared.levels.length) :
    ∃ value, world.Offers all id declared value ∧ (told.meanings words).constant id levels = value.means (told.meanings words) (by_name declared.levels levels) fun _ => .prop := by
  have some_ : ∃ declared value, world.Offers all id declared value ∧ levels.length = declared.levels.length := ⟨_, _, offers, long⟩
  have chosen := some_.choose_spec.choose_spec.1
  have same : some_.choose = declared := Option.some.inj (chosen.known.symm.trans offers.known)
  refine ⟨some_.choose_spec.choose, same ▸ chosen, ?_⟩
  change told.constants words id levels = _
  rw [World.Told.constants, WellFounded.fix_eq, ite_eq_right apart, dite_eq_left some_]
  have read : by_name some_.choose.levels levels = by_name declared.levels levels := by rw [same]
  refine (congrArg (fun given_ => Term.means _ given_ _ _) read).trans (Term.meant_named fun part among _ _ => by
    rw [dite_eq_left (chosen.names _ ⟨_, by simp, Term.uses_named among⟩)]; rfl)
theorem World.Told.meanings_none (told : world.Told all ground) {id : Int} (apart : ¬ (ground id ∨ world.Operates id)) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} (none_ : ¬ ∃ declared value, world.Offers all id declared value ∧ levels.length = declared.levels.length) :
    (told.meanings words).constant id levels = untyped := by
  change told.constants words id levels = _
  rw [World.Told.constants, WellFounded.fix_eq, ite_eq_right apart, dite_eq_right none_]

variable {E : Env ζ}
theorem World.Told.rests (told : world.Told all ground) {t : Term} {id : Int} (is : t.rests world id) : t.uses id ∨ ground id := by
  induction t with
  | numeral | large => obtain ⟨_, known, is⟩ := is; exact .inr (told.counts _ known _ is)
  | quoted => obtain ⟨_, known, is⟩ := is; exact .inr (told.texts _ known _ is)
  | _ => simp_all [Term.rests, Term.uses] <;> grind
/-- What a term comes to is ground, or come to from what the term names. -/
theorem World.Told.comes (told : world.Told all ground) {id : Int} {t : Term} (own : ∀ used, t.uses used → all.Names id used) {last : Int} (comes : t.Comes world last) :
    ground last ∨ ∃ used, all.Names id used ∧ all.Reaches used last := by
  have further {used other last : Int} (reaches : all.Reaches used other) (names : all.Names other last) : all.Reaches used last := by
    induction reaches with
    | here => exact .through names .here
    | through step _ ih => exact .through step (ih names)
  induction comes with
  | named is => exact (told.rests is).symm.imp_right fun is => ⟨_, own _ is, .here⟩
  | @brings last other _ is ih =>
    by_cases based : ground other
    · exact .inl (told.brings _ _ based is)
    obtain ⟨used, names, reaches⟩ := ih.resolve_left based
    suffices ground last ∨ all.Names other last from this.imp_right fun is => ⟨used, names, further reaches is⟩
    cases is with
    | type known is => obtain ⟨_, _, _, _, all_names⟩ := (told.each _ _ known).resolve_left based; exact (told.rests is).symm.imp_right fun is => all_names _ ⟨_, List.mem_cons_self, is⟩
    | value known kind is => obtain ⟨_, _, by_, _, all_names⟩ := (told.each _ _ known).resolve_left based; rw [kind] at by_; cases by_; exact (told.rests is).symm.imp_right fun is => all_names _ ⟨_, by simp, is⟩
    | rule known kind => obtain ⟨_, _, by_, _⟩ := (told.each _ _ known).resolve_left based; rw [kind] at by_; cases by_
    | proof known kind k same => exact absurd (same ▸ (told.recursors _ _ _ known kind k).1) based
    | case known | fields known => exact absurd (told.singles _ (by simp [known])) based
    | owner known => exact .inl (told.singles _ (by simp [known]))
    | counts known one => exact absurd (told.counts _ known _ one) based
    | shortcut known | signs known => exact absurd (told.shortcuts _ _ known) based
    | truths _ _ known is => exact .inl (told.truths _ _ known _ is)
    | texts _ _ known is => exact .inl (told.texts _ known _ is)
/-- What joins or compares texts is read so: as nothing where it is not given its own levels, else as a function of two texts that computes as the rules say. -/
structure Operated (E : Env ζ) (M : Meanings ζ) (world : World) (id : Int) (declared : Declared) (operation : Texts) : Prop where
  none_ : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), levels.length ≠ declared.levels.length → M.constant id levels = untyped
  type : ∀ text truth, world.text = some text → world.Truth truth → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length → E[#t[]] ⊢ M.constant id levels : (operation.type text truth).means M (by_name declared.levels levels) fun _ => .prop
  joined : operation = .joined → ∀ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels one other A, E[Γ] ⊢ M.call id levels [(M.text one).wkClosed, (M.text other).wkClosed] : A →
    E[Γ] ⊢ M.call id levels [(M.text one).wkClosed, (M.text other).wkClosed] ≡ (M.text (one ++ other)).wkClosed : A
  compared : operation = .equal → ∀ yes no, world.truths = some (yes, no) → ∀ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels one other A, E[Γ] ⊢ M.call id levels [(M.text one).wkClosed, (M.text other).wkClosed] : A →
    ∀ (given_ : String → Metalean.Level ℓ) free, E[Γ] ⊢ M.call id levels [(M.text one).wkClosed, (M.text other).wkClosed] ≡ (if one = other then yes else no).means M given_ free : A
/-- What joins or compares texts stands: the rules give it the type of such a function. -/
theorem World.Told.operation_stands (sane : E ⊢ ok) (shut : world.Shut) (told : world.Told all ground) (takes : Takes E (told.meanings words) world) (none_ : ∀ id, world.single id = none → ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), words.projection id field e = untyped)
    (based : ∀ id, ground id → Stands E (told.meanings words) world id) {id : Int} (apart : ¬ ground id) {declared : Declared} {operation : Texts} (known : world.declared id = some declared) (kind : declared.kind = .texts operation) (operated : Operated E (told.meanings words) world id declared operation)
    (holds : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), Holds E (told.meanings words) world (by_name declared.levels levels) #t[] (fun _ => .prop) .none declared.type) : Stands E (told.meanings words) world id := by
  obtain ⟨_, _, by_, licensed, _⟩ := (told.each _ _ known).resolve_left apart
  obtain ⟨text, truth, text_known, truth_known, same⟩ := licensed.row _ kind
  obtain ⟨_, _, type_typed, _, _⟩ := licensed.typed
  have only {other : Declared} (is : world.declared id = some other) : other = declared := Option.some.inj (is.symm.trans known)
  have grounded {t : Term} (each : ∀ id, t.rests world id → ground id) : Backed E (told.meanings words) world t := fun last comes => based _ (by
    induction comes with
    | named is => exact each _ is
    | brings _ is ih => exact told.brings _ _ ih is)
  have text_ground : ∀ id, text.rests world id → ground id := fun id is => (told.rests is).elim (told.texts _ text_known id) fun is => is
  have truth_ground : ∀ id, truth.rests world id → ground id := fun id is => by
    obtain ⟨yes, no, _, truths, there⟩ := truth_known
    exact told.brings _ _ (told.truths _ _ truths yes (.inl rfl)) (.type there is)
  obtain ⟨text_id, rfl⟩ := shut.text _ text_known
  have truth_shut : truth.loose = 0 ∧ truth.frees = [] := by obtain ⟨_, _, _, _, there⟩ := truth_known; exact ⟨(shut.types _ _ there).whole, (shut.types _ _ there).bare⟩
  have whole : (operation.type (.constant text_id []) truth).loose = 0 := by cases operation <;> simp [Texts.type, Term.loose, truth_shut.1]
  have bare : (operation.type (.constant text_id []) truth).frees = [] := by cases operation <;> simp [Texts.type, Term.frees, truth_shut.2]
  have backed : Backed E (told.meanings words) world (operation.type (.constant text_id []) truth) := grounded fun id is => by
    cases operation <;> simp only [Texts.type] at is <;> rcases is with is | is | is <;> first | exact text_ground _ is | exact truth_ground _ is
  exact {
    long := fun other is _ _ _ good levels _ typed => by
      cases only is
      by_contra short
      rw [operated.none_ levels short] at typed
      exact untyped_is sane good (by simpa [untyped] using typed)
    type := fun other is _ levels long => by
      cases only is
      have typed := operated.type _ _ text_known truth_known levels long
      obtain ⟨_, lies⟩ := typed.regular
      exact .defeqDF (same.sound shut takes sane .nil whole (shut.types _ _ known).whole ⟨backed, .bare bare⟩ (holds levels) lies (type_typed.sound shut takes sane .nil (holds levels)).1) typed
    value := fun _ _ is kind' => by cases only is; rw [kind] at kind'; cases kind'
    iota := fun _ _ is kind' => by cases only is; rw [kind] at kind'; cases kind'
    proofs := fun _ _ _ known kind k same => absurd (same ▸ (told.recursors _ _ _ known kind k).1) apart
    quotient := fun _ _ _ is kind' => by cases only is; rw [kind] at kind'; cases kind'
    joined := fun _ is kind' => by cases only is; rw [kind] at kind'; cases kind'; exact operated.joined rfl
    compared := fun _ yes no is kind' truths => by cases only is; rw [kind] at kind'; cases kind'; exact operated.compared rfl yes no truths
    shortcut := fun _ _ known => absurd (told.shortcuts _ _ known) apart
    counts := fun _ known is => absurd (told.counts _ known id (.inl (by rw [is]; rfl))) apart
    texts := fun known => absurd (told.texts _ known id rfl) apart
    single := fun _ known => absurd (told.singles _ (by simp [known])) apart
    part := fun good _ _ _ typed => by
      by_cases single : world.single id = none
      · exact (untyped_is sane good ((none_ id single _ _) ▸ typed)).elim
      · exact absurd (told.singles _ single) apart }
/-- Every constant stands in MetaLean, once the ground does, and what joins and compares texts is read so. -/
theorem World.Told.stands (sane : E ⊢ ok) (shut : world.Shut) (told : world.Told all ground) (valued : world.Valued all ground) (none_ : ∀ id, world.single id = none → ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), words.projection id field e = untyped)
    (based : ∀ id, ground id → Stands E (told.meanings words) world id) (operated : ∀ id declared operation, world.declared id = some declared → declared.kind = .texts operation → Operated E (told.meanings words) world id declared operation) (id : Int) : Stands E (told.meanings words) world id := by
  have takes : Takes E (told.meanings words) world := fun _ _ _ known kind k => .inr (told.recursors _ _ _ known kind k).2
  suffices ∀ last, all.Reaches id last → Stands E (told.meanings words) world last from this id .here
  induction told.founded.apply id with
  | intro id _ ih =>
    intro last reaches
    cases reaches with
    | through names rest => exact ih _ names _ rest
    | here =>
      by_cases apart : ground id
      · exact based _ apart
      have holds {declared : Declared} {ℓ : Nat} {levels : List (Metalean.Level ℓ)} {t : Term} (own : ∀ used, t.uses used → all.Names id used) : Holds E (told.meanings words) world (by_name declared.levels levels) #t[] (fun _ => .prop) .none t :=
        ⟨fun last comes => (told.comes own comes).elim (based last) fun ⟨used, names, reaches⟩ => ih used names last reaches, fun _ _ _ known => by simp [Hypotheses.none] at known⟩
      by_cases operates : world.Operates id
      · obtain ⟨declared, operation, known, kind⟩ := operates
        obtain ⟨_, _, _, _, names⟩ := (told.each _ _ known).resolve_left apart
        exact told.operation_stands sane shut takes none_ based apart known kind (operated _ _ _ known kind) fun _ => holds fun used uses => names used ⟨_, List.mem_cons_self, uses⟩
      have apart' : ¬ (ground id ∨ world.Operates id) := fun is => is.elim apart operates
      have valued_ {declared : Declared} (known : world.declared id = some declared) {ℓ : Nat} (levels : List (Metalean.Level ℓ)) (long : levels.length = declared.levels.length) :
          ∃ value, world.Offers all id declared value ∧ (told.meanings words).constant id levels = value.means (told.meanings words) (by_name declared.levels levels) (fun _ => .prop) ∧ E[#t[]] ⊢ (told.meanings words).constant id levels : declared.type.means (told.meanings words) (by_name declared.levels levels) fun _ => .prop := by
        obtain ⟨_, offers⟩ := told.offers valued known apart'
        obtain ⟨value, offers, is⟩ := told.meanings_is (words := words) apart' offers levels long
        have holds {t : Term} (among : t ∈ [declared.type, value]) := holds (declared := declared) (levels := levels) fun used uses => offers.names used ⟨t, among, uses⟩
        obtain ⟨_, _, licensed⟩ := offers.by_
        obtain ⟨_, _, type_typed, _, _⟩ := licensed.typed
        obtain ⟨_, value_typed, same⟩ := licensed.valued value rfl
        obtain ⟨v_, whole, _, backed⟩ := value_typed.sound shut takes sane .nil (holds (by simp))
        obtain ⟨_, g_⟩ := v_.regular
        have t_ := (type_typed.sound shut takes sane .nil (holds (by simp))).1
        refine ⟨value, offers, is, is ▸ ?_⟩
        exact .defeqDF (same.sound shut takes sane .nil whole type_typed.whole ⟨backed, fun _ _ _ known => by simp [Hypotheses.none] at known⟩ (holds (by simp)) g_ t_) v_
      have never {declared : Declared} (known : world.declared id = some declared) : (∃ value, declared.kind = .value value) ∨ declared.kind = .opaque ∨ declared.kind = .postulate := by
        obtain ⟨_, _, ⟨_, by_, _⟩, _⟩ := told.offers valued known apart'
        generalize declared.kind = kind at by_
        rcases by_ with by_ | rfl
        · cases by_ <;> simp
        · simp
      exact {
        long := fun declared known _ _ _ good levels _ typed => by
          by_contra short
          rw [told.meanings_none apart' (fun ⟨_, _, offers, long⟩ => short (by cases known.symm.trans offers.known; exact long))] at typed
          exact untyped_is sane good (by simpa [untyped] using typed)
        type := fun _ known _ levels long => let ⟨_, _, _, typed⟩ := valued_ known levels long; typed
        value := fun _ _ known kind _ levels long => by obtain ⟨_, offers, is, typed⟩ := valued_ known levels long; rw [offers.value_is kind, ← is]; exact typed
        iota := fun _ _ known kind => by have := never known; simp [kind] at this
        proofs := fun _ _ _ known kind k same => absurd (same ▸ (told.recursors _ _ _ known kind k).1) apart
        quotient := fun _ _ _ known kind => by have := never known; simp [kind] at this
        joined := fun _ known kind => by have := never known; simp [kind] at this
        compared := fun _ _ _ known kind => by have := never known; simp [kind] at this
        shortcut := fun _ _ known => absurd (told.shortcuts _ _ known) apart
        counts := fun _ known is => absurd (told.counts _ known id (.inl (by rw [is]; rfl))) apart
        texts := fun known => absurd (told.texts _ known id rfl) apart
        single := fun _ known => absurd (told.singles _ (by simp [known])) apart
        part := fun good _ _ _ typed => by
          by_cases single : world.single id = none
          · exact (untyped_is sane good ((none_ id single _ _) ▸ typed)).elim
          · exact absurd (told.singles _ single) apart }
end Language.Kernel
