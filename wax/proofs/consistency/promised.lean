/- Worlds whose declarations came one after the other, some in the place of a promise: each stands in MetaLean where every type has a value.
   A value let in where a promise still waits may rest on whatever that promise is; so it is judged with the promise, and all that comes to it, read as some value of its type, before the promise is read as what kept it. Here a recursor may take each proof for its one case whatever that case is given, as the equality's does. -/
import timed
namespace Language.Kernel
open Metalean

variable {ζ : Sigs} {E : Env ζ} {whole world larger : World} {all : Dependences} {ground : Int → Prop} {values : Int → Option Term} {words : Meanings ζ}
/-- Every type has a value. No environment without an axiom for it is so. -/
def Full (E : Env ζ) : Prop := ∀ {ℓ : Nat} {A : Expr ζ ℓ 0}, E[#t[]] ⊢ A typ → ∃ a, E[#t[]] ⊢ a : A
/-- How a constant is read: as nothing where it is not given its own levels; as the value it was let in with; or, where it is only supposed, as some value of its type, if that is one; and what joins or compares texts as these words say. -/
structure ReadAs (E : Env ζ) (words : Meanings ζ) (constant : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0) (id : Int) (declared : Declared) (offered : Option Term) : Prop where
  short : (∀ operation, declared.kind ≠ .texts operation) → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), levels.length ≠ declared.levels.length → constant id levels = untyped
  gives : ∀ is, offered = some is → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length → constant id levels = is.means (words.but constant) (by_name declared.levels levels) fun _ => .prop
  operates : ∀ operation, declared.kind = .texts operation → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), constant id levels = words.constant id levels
  supposed : declared.kind = .postulate → offered = none → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length →
    E[#t[]] ⊢ declared.type.means (words.but constant) (by_name declared.levels levels) (fun _ => .prop) typ → E[#t[]] ⊢ constant id levels : declared.type.means (words.but constant) (by_name declared.levels levels) fun _ => .prop
/-- The ground read as these words say, and each other constant of the world as it is to be. -/
structure Reads (E : Env ζ) (words : Meanings ζ) (constant : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0) (world : World) (ground : Int → Prop) (values : Int → Option Term) : Prop where
  grounded : ∀ id, ground id → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), constant id levels = words.constant id levels
  each : ∀ id declared, ¬ ground id → world.declared id = some declared → ReadAs E words constant id declared (values id)
/-- What the whole world's ground is, and that it stands however the rest is read. -/
structure World.Rests (whole : World) (ground : Int → Prop) (E : Env ζ) (words : Meanings ζ) : Prop where
  based : whole.Based ground
  shut : whole.Shut
  truths : ∀ truth, whole.Truth truth → ∀ id, truth.uses id → ground id
  sane : E ⊢ ok
  part : ∀ id, ¬ ground id → ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), words.projection id field e = untyped
  stands : ∀ constant : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0, (∀ id, ground id → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), constant id levels = words.constant id levels) →
    (∀ id, ground id → Stands E (words.but constant) whole id) ∧ ∀ id declared operation, whole.declared id = some declared → declared.kind = .texts operation → (∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), constant id levels = words.constant id levels) → Operated E (words.but constant) whole id declared operation

/-! ### What its history says of a world -/

/-- What is told of each declaration, and that none comes back to itself. -/
structure World.History (world : World) (ground : Int → Prop) (all : Dependences) (values : Int → Option Term) : Prop where
  each : ∀ id declared, world.declared id = some declared → ground id ∨ (∃ law, declared.kind.By law (values id)) ∧ ∀ used, Uses (declared.type :: (values id).toList) used → all.Names id used
  founded : WellFounded fun used id => all.Names id used
theorem World.Grew.history (grew : world.Grew ground all values) : world.History ground all values := by
  induction grew with
  | start each => exact ⟨fun id declared known => .inl (each id declared known), ⟨fun _ => ⟨_, fun _ names => by simp [Dependences.Names] at names⟩⟩⟩
  | wider _ within fewer ih => exact ⟨fun id declared known => (fewer id declared known).elim .inl fun known => ih.each id declared known, ih.founded⟩
  | @declares world all values id declared _ law offered _ _ _ _ by_ _ apart ih =>
    refine ⟨fun other known is => ?_, Dependences.founded_with ih.founded apart⟩
    by_cases same : other = id
    · subst same; rw [World.with_here] at is; cases is
      rw [ite_eq_left rfl]
      exact .inr ⟨⟨law, by_⟩, fun used uses => ⟨_, by simp [Dependences.with]; rfl, uses⟩⟩
    · rw [World.with_apart same] at is; rw [ite_eq_right same]
      exact (ih.each _ _ is).imp_right fun ⟨by_, names⟩ => ⟨by_, fun used uses => by simpa [Dependences.Names, Dependences.with, same] using names used uses⟩

/-- What has a value joins or compares no texts. -/
theorem World.History.told (history : world.History ground all values) {id : Int} {declared : Declared} (apart : ¬ ground id) (known : world.declared id = some declared) : (∀ value operation, values id = some value → declared.kind ≠ .texts operation) ∧ ∀ used, Uses (declared.type :: (values id).toList) used → all.Names id used := by
  obtain ⟨⟨law, by_⟩, names⟩ := (history.each id declared known).resolve_left apart
  refine ⟨fun value operation is kind => ?_, names⟩
  rw [kind, is] at by_; cases by_

/-! ### Constants read anew -/

open Classical in
/-- A constant read once those it names are: as before where it is kept, else as it is to be. -/
noncomputable def step (all : Dependences) (E : Env ζ) (words : Meanings ζ) (constant : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0) (world : World) (kept : Int → Prop) (values : Int → Option Term) (id : Int) (earlier : ∀ used, all.Names id used → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0) {ℓ : Nat} (levels : List (Metalean.Level ℓ)) : Expr ζ ℓ 0 :=
  let before : Meanings ζ := words.but fun used {_} levels => if names : all.Names id used then earlier used names levels else .prop
  if kept id then constant id levels
  else match world.declared id with
    | none => untyped
    | some declared => if (∃ operation, declared.kind = .texts operation) then words.constant id levels
      else if levels.length = declared.levels.length then match values id with
        | some value => value.means before (by_name declared.levels levels) fun _ => .prop
        | none => if some_ : ∃ a, E[#t[]] ⊢ a : declared.type.means before (by_name declared.levels levels) fun _ => .prop then some_.choose else untyped
      else untyped
/-- Each constant that these do not keep read anew, in the order of what names what: the others are read as before. -/
noncomputable def anew (E : Env ζ) (words : Meanings ζ) (constant : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0) (world : World) (kept : Int → Prop) (values : Int → Option Term) (founded : WellFounded fun used id => all.Names id used) : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0 :=
  founded.fix (C := fun _ => {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0) fun id earlier {_} levels => step all E words constant world kept values id earlier levels
theorem anew_step {constant : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0} {kept : Int → Prop} {founded : WellFounded fun used id => all.Names id used} (id : Int) {ℓ : Nat} (levels : List (Metalean.Level ℓ)) :
    anew E words constant world kept values founded id levels = step all E words constant world kept values id (fun used _ {_} levels => anew E words constant world kept values founded used levels) levels := by
  unfold anew; rw [WellFounded.fix_eq]
variable {constant : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0} {kept : Int → Prop}
open Classical in
/-- Read so, what is kept is as it was, and each other declaration is read as it is to be. -/
theorem anew_is (founded : WellFounded fun used id => all.Names id used) (told : ∀ id declared, ¬ kept id → world.declared id = some declared → (∀ value operation, values id = some value → declared.kind ≠ .texts operation) ∧ ∀ used, Uses (declared.type :: (values id).toList) used → all.Names id used) :
    (∀ id, kept id → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), anew E words constant world kept values founded id levels = constant id levels) ∧
    ∀ id declared, ¬ kept id → world.declared id = some declared → Full E → ReadAs E words (anew E words constant world kept values founded) id declared (values id) := by
  refine ⟨fun id is {_} levels => (anew_step id levels).trans (ite_eq_left is), fun id declared apart known full => ?_⟩
  obtain ⟨by_, names⟩ := told id declared apart known
  have step_ := fun {ℓ : Nat} (levels : List (Metalean.Level ℓ)) => anew_step (E := E) (words := words) (constant := constant) (world := world) (kept := kept) (values := values) (founded := founded) id levels
  generalize anew E words constant world kept values founded = now at step_ ⊢
  have read : ∀ t ∈ declared.type :: (values id).toList, ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)),
      t.means (words.but fun used {_} levels => if all.Names id used then now used levels else .prop) (by_name declared.levels levels) (fun _ => .prop) = t.means (words.but now) (by_name declared.levels levels) fun _ => (.prop : Expr ζ _ 0) :=
    fun t among _ _ => Term.meant_named fun part inside _ _ => by rw [ite_eq_left (names _ ⟨t, among, Term.uses_named inside⟩)]
  simp only [step, known, ite_eq_right apart] at step_
  exact {
    short := fun never _ levels short => by
      rw [step_, ite_eq_right fun ⟨operation, kind⟩ => never operation kind, ite_eq_right short]
    gives := fun value is _ levels long => by
      have never : ¬ ∃ operation, declared.kind = .texts operation := fun ⟨operation, kind⟩ => by_ value operation is kind
      rw [step_, ite_eq_right never, ite_eq_left long, is]
      exact read value (by simp [is]) levels
    operates := fun operation is _ levels => by rw [step_]; exact ite_eq_left ⟨operation, is⟩
    supposed := fun kind is ℓ levels long lies => by
      have never : ¬ ∃ operation, declared.kind = .texts operation := fun ⟨operation, other⟩ => by rw [kind] at other; cases other
      have some_ := full lies
      rw [← read declared.type List.mem_cons_self levels] at some_ ⊢
      rw [step_, ite_eq_right never, ite_eq_left long, is]
      exact (congrArg (fun e => Defeq E #t[] e e _) (dite_eq_left some_)).mpr some_.choose_spec }

/-! ### Each constant has its type -/

/-- In a world within the whole one, where each constant of no ground has its type, every constant stands. -/
theorem World.Rests.all_stand (rests : whole.Rests ground E words) (within : world.Within whole) (history : world.History ground all values) (reads : Reads E words constant world ground values)
    (typed : ∀ id declared, ¬ ground id → world.declared id = some declared → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length → E[#t[]] ⊢ constant id levels : declared.type.means (words.but constant) (by_name declared.levels levels) fun _ => .prop) (id : Int) : Stands E (words.but constant) world id := by
  obtain ⟨grounded, operated⟩ := rests.stands constant reads.grounded
  by_cases apart : ground id
  · exact (grounded id apart).narrower within
  refine (rests.based.narrower within).stands apart (rests.part id apart) (fun declared known => ?_) rests.sane
  obtain ⟨⟨law, by_⟩, _⟩ := (history.each id declared known).resolve_left apart
  have read := reads.each id declared apart known
  have operated_ : ∀ operation, declared.kind = .texts operation → Operated E (words.but constant) world id declared operation := fun operation kind =>
    (operated id declared operation (within.known (names := declared.levels) (type := declared.type) (kind := declared.kind) known (by rw [kind]; nofun)) kind (read.operates operation kind)).narrower within
  refine ⟨fun {_} levels short => ?_, fun {_} levels long => typed id declared apart known levels long, fun value kind {_} levels long => read.gives value ?_ levels long, fun facts kind => ?_, fun part kind => ?_, operated_⟩
  · by_cases operates : ∃ operation, declared.kind = .texts operation
    · obtain ⟨operation, kind⟩ := operates; exact (operated_ operation kind).none_ levels short
    · exact read.short (fun operation kind => operates ⟨operation, kind⟩) levels short
  all_goals
    rw [kind] at by_
    generalize values id = offered at by_
    cases by_
  rfl
/-- What is read alike, with all it names, is read as it is to be where the other is. -/
theorem ReadAs.alike {constant now : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0} {id : Int} {declared : Declared} {offered : Option Term} (read : ReadAs E words constant id declared offered) (here : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), now id levels = constant id levels)
    (names : ∀ used, Uses (declared.type :: offered.toList) used → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), now used levels = constant used levels) : ReadAs E words now id declared offered := by
  have same : ∀ t ∈ declared.type :: offered.toList, ∀ {ℓ : Nat} (given_ : String → Metalean.Level ℓ), t.means (words.but now) given_ (fun _ => .prop) = t.means (words.but constant) given_ fun _ => (.prop : Expr ζ ℓ 0) :=
    fun t among _ _ => Term.meant_named fun part inside _ levels => names _ ⟨t, among, Term.uses_named inside⟩ levels
  exact {
    short := fun never _ levels short => by rw [here]; exact read.short never levels short
    gives := fun value is _ levels long => by rw [here, same value (by simp [is])]; exact read.gives value is levels long
    operates := fun operation kind _ levels => by rw [here]; exact read.operates operation kind levels
    supposed := fun kind is _ levels long => by rw [here, same _ List.mem_cons_self]; exact read.supposed kind is levels long }
/-- Where every type has a value, each constant of a world that came so has its type, whatever type's value what is only supposed is read as. -/
theorem World.Grew.typed (full : Full E) (rests : whole.Rests ground E words) (grew : world.Grew ground all values) : world.Within whole → ∀ {constant : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0}, Reads E words constant world ground values →
    ∀ id declared, ¬ ground id → world.declared id = some declared → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length → E[#t[]] ⊢ constant id levels : declared.type.means (words.but constant) (by_name declared.levels levels) fun _ => .prop := by
  induction grew with
  | start each => exact fun _ _ _ id declared apart known => absurd (each id declared known) apart
  | @wider world larger all values _ within fewer ih =>
    intro inside constant reads id declared apart known
    refine ih (within.then inside) ⟨reads.grounded, fun id declared apart known => reads.each id declared apart ?_⟩ id declared apart ((fewer id declared known).resolve_left apart)
    obtain ⟨now, there, _⟩ := within.declared (names := declared.levels) (type := declared.type) (kind := declared.kind) known
    have := (fewer id _ there).resolve_left apart
    exact there.trans (this.symm.trans known)
  | @declares world all values id declared own law offered grew apart free owned by_ licensed circle ih =>
    intro inside constant reads
    have within : world.Within (world.with id declared) := World.with_within free
    have inside_ := within.then inside
    have history := grew.history
    have shut := inside_.shut owned rests.shut
    have reads_ := reads.each id declared apart World.with_here
    simp only [↓reduceIte] at reads_
    -- what the declaration says, where all there was before it stands
    have said {constant : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0} (before : Reads E words constant world ground values) (operates : ∀ operation, declared.kind = .texts operation → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length → ∀ text truth, whole.text = some text → whole.Truth truth → E[#t[]] ⊢ words.constant id levels : (operation.type text truth).means (words.but constant) (by_name declared.levels levels) fun _ => .prop)
        {ℓ : Nat} (levels : List (Metalean.Level ℓ)) (long : levels.length = declared.levels.length) :
        E[#t[]] ⊢ declared.type.means (words.but constant) (by_name declared.levels levels) (fun _ => .prop) typ ∧ (∀ value, offered = some value → E[#t[]] ⊢ value.means (words.but constant) (by_name declared.levels levels) (fun _ => .prop) : declared.type.means (words.but constant) (by_name declared.levels levels) fun _ => .prop) ∧
          ∀ operation, declared.kind = .texts operation → E[#t[]] ⊢ words.constant id levels : declared.type.means (words.but constant) (by_name declared.levels levels) fun _ => .prop := by
      have all_ := rests.all_stand inside_ history before (ih inside_ before)
      have takes : Takes E (words.but constant) world := fun _ _ _ _ _ _ => .inl all_
      have holds {given_ : String → Metalean.Level ℓ} {t : Term} : Holds E (words.but constant) world given_ #t[] (fun _ => .prop) .none t := ⟨fun _ _ => all_ _, fun _ _ _ known => by simp [Hypotheses.none] at known⟩
      obtain ⟨sort, level, type_typed, is, _⟩ := licensed.typed
      have type_whole : declared.type.loose = 0 := type_typed.whole
      obtain ⟨t_, sort_whole, _, _⟩ := type_typed.sound shut takes rests.sane .nil (holds (given_ := by_name declared.levels levels))
      obtain ⟨_, s_⟩ := t_.regular
      have same := (is.sound shut takes rests.sane .nil sort_whole holds holds.held).2.2 s_
      have lies := Defeq.defeqDF same t_
      refine ⟨⟨_, lies⟩, fun value is => ?_, fun operation kind => ?_⟩
      · obtain ⟨_, value_typed, same⟩ := licensed.valued value is
        obtain ⟨v_, whole_, _, _⟩ := value_typed.sound shut takes rests.sane .nil (holds (given_ := by_name declared.levels levels))
        obtain ⟨_, g_⟩ := v_.regular
        exact .defeqDF (same.sound shut takes rests.sane .nil whole_ type_whole holds holds g_ t_) v_
      · obtain ⟨text, truth, text_known, truth_known, same⟩ := licensed.row _ kind
        obtain ⟨yes, no, _, truths, there⟩ := truth_known
        obtain ⟨_, there', _⟩ := inside_.declared there
        obtain ⟨text_id, rfl⟩ := shut.text _ text_known
        have typed := operates operation kind levels long _ _ (inside_.text text_known) ⟨yes, no, _, inside_.truths truths, there'⟩
        obtain ⟨_, lies⟩ := typed.regular
        have truth_shut := shut.types _ _ there
        have whole_ : (operation.type (.constant text_id []) truth).loose = 0 := by cases operation <;> simp [Texts.type, Term.loose, show truth.loose = 0 from truth_shut.whole]
        exact .defeqDF (same.sound shut takes rests.sane .nil whole_ type_whole holds holds lies t_) typed
    have now_known : whole.declared id = some declared ∨ declared.kind = .postulate := by
      obtain ⟨now, there, same⟩ := inside.declared (names := declared.levels) (type := declared.type) (kind := declared.kind) (World.with_here (world := world) (id := id) (declared := declared) (block := none))
      rcases same with same | rfl
      · exact .inr same
      · exact .inl there
    -- what joins or compares texts has its type however the rest is read
    have operates {constant : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0} (grounded : ∀ id, ground id → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), constant id levels = words.constant id levels) : ∀ operation, declared.kind = .texts operation → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length → ∀ text truth, whole.text = some text → whole.Truth truth → E[#t[]] ⊢ words.constant id levels : (operation.type text truth).means (words.but constant) (by_name declared.levels levels) fun _ => .prop := by
      intro operation kind ℓ levels long text truth text_known truth_known
      have known := now_known.resolve_right (by rw [kind]; nofun)
      classical
      let now : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0 := fun other {_} levels => if other = id then words.constant other levels else constant other levels
      have now_is : ∀ other, other ≠ id → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), now other levels = constant other levels := fun other not _ levels => ite_eq_right not
      have here : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), now id levels = words.constant id levels := fun levels => ite_eq_left rfl
      have typed := ((rests.stands now fun other inside {_} levels => (now_is other (fun same => apart (same ▸ inside)) levels).trans (grounded other inside levels)).2 id declared operation known kind here).type text truth text_known truth_known levels long
      have named : (operation.type text truth).means (words.but now) (by_name declared.levels levels) (fun _ => .prop) = (operation.type text truth).means (words.but constant) (by_name declared.levels levels) fun _ => (.prop : Expr ζ ℓ 0) := Term.meant_named fun part inside _ levels => now_is _ (fun same => apart (same ▸ by
        have uses := Term.uses_named inside
        cases operation <;> simp only [Texts.type, Term.uses] at uses <;> rcases uses with uses | uses | uses <;> first | exact rests.based.texts _ text_known _ uses | exact rests.truths _ truth_known _ uses)) levels
      rw [← named, ← here]; exact typed
    -- the declaration has its type, whether it is new or in the place of what was only supposed
    have here : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length → E[#t[]] ⊢ constant id levels : declared.type.means (words.but constant) (by_name declared.levels levels) fun _ => .prop := by
      -- what it says, where these are read so that all there was before it stands
      obtain ⟨now, before, agrees⟩ : ∃ now : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0, Reads E words now world ground values ∧ ∀ used, Uses (declared.type :: offered.toList) used → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), now used levels = constant used levels := by
        obtain ⟨as_before, anew_⟩ := anew_is (E := E) (words := words) (constant := constant) (kept := fun other => ground other ∨ ¬ all.Reaches other id) history.founded fun other known stays is => history.told (fun inside => stays (.inl inside)) is
        refine ⟨_, ⟨fun other inside {_} levels => (as_before other (.inl inside) levels).trans (reads.grounded other inside levels), fun other known apart' is => ?_⟩, fun used uses {_} levels => as_before used (.inr (circle used uses)) levels⟩
        by_cases stays : ground other ∨ ¬ all.Reaches other id
        · have away := stays.resolve_left apart'
          have not : other ≠ id := fun same => away (same ▸ .here)
          have read := reads.each other known apart' ((World.with_apart not).trans is)
          simp only [ite_eq_right not] at read
          exact read.alike (as_before other stays) fun used uses {_} levels => as_before used (.inr fun reaches => away (.through (((history.each _ _ is).resolve_left apart').2 used uses) reaches)) levels
        · exact anew_ other known stays is full
      have same : ∀ t ∈ declared.type :: offered.toList, ∀ {ℓ : Nat} (given_ : String → Metalean.Level ℓ), t.means (words.but now) given_ (fun _ => .prop) = t.means (words.but constant) given_ fun _ => (.prop : Expr ζ ℓ 0) :=
        fun t among _ _ => Term.meant_named fun part inside _ levels => agrees _ ⟨t, among, Term.uses_named inside⟩ levels
      intro ℓ levels long
      obtain ⟨lies, value_, operation_⟩ := said before (operates before.grounded) levels long
      rw [same _ List.mem_cons_self] at lies operation_
      cases is : offered with
      | some value =>
        have value_ := value_ value is
        rw [same _ List.mem_cons_self, same value (by simp [is])] at value_
        rw [reads_.gives value is levels long]; exact value_
      | none =>
        by_cases operates : ∃ operation, declared.kind = .texts operation
        · obtain ⟨operation, kind⟩ := operates
          rw [reads_.operates operation kind levels]; exact operation_ operation kind
        · refine reads_.supposed ?_ is levels long lies
          rw [is] at by_
          generalize declared.kind = kind at by_ operates
          cases by_ with
          | supposed => rfl
          | texts operation => exact absurd ⟨operation, rfl⟩ operates
    have before : Reads E words constant world ground values := ⟨reads.grounded, fun other known apart' is => by
      by_cases same : other = id
      · subst same
        obtain ⟨rfl, _⟩ := free.1 _ is
        have none_ : values other = none := by
          obtain ⟨⟨_, by_⟩, _⟩ := (history.each _ _ is).resolve_left apart
          generalize values other = offered at by_
          cases by_; rfl
        exact {
          short := fun _ _ levels short => by
            by_cases operates : ∃ operation, declared.kind = .texts operation
            · obtain ⟨operation, kind⟩ := operates
              exact ((rests.stands constant reads.grounded).2 other declared operation (now_known.resolve_right (by rw [kind]; nofun)) kind (reads_.operates operation kind)).none_ levels short
            · exact reads_.short (fun operation kind => operates ⟨operation, kind⟩) levels short
          gives := fun value is => by rw [none_] at is; cases is
          operates := nofun
          supposed := fun _ _ _ levels long _ => here levels long }
      · have := reads.each other known apart' ((World.with_apart same).trans is)
        simpa only [ite_eq_right same] using this⟩
    intro other known apart' is ℓ levels long
    by_cases same : other = id
    · subst same; rw [World.with_here] at is; cases is; exact here levels long
    · rw [World.with_apart same] at is; exact ih inside_ before other known apart' is levels long
#print axioms World.Grew.typed
end Language.Kernel
