/- Each constant of a type with parameters stands in an environment that declares that type. -/
import patterns_read
import still
namespace Language.Kernel
open Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {world : World}
/-! ### What it says is well said in MetaLean -/

/-- What is typed by the rules of a world has its type where every constant of that world stands. -/
theorem Typed.stood (sane : E ⊢ ok) {before : World} {M : Meanings ζ} (shut : before.Shut) (all : ∀ id, Stands ℓ E M before id) {t type : Term} (typed : Typed before .none t type) (given_ : String → Metalean.Level ℓ) :
    E[.nil] ⊢ t.means M given_ (fun _ => .prop) : type.means M given_ fun _ => .prop :=
  (typed.sound shut (fun _ _ _ _ _ _ => all) sane .nil ⟨fun id _ => all id, fun _ _ _ known => by simp [Hypotheses.none] at known⟩).1
/-- A level worth no more than another is read as no higher. -/
theorem Level.meant_low {one other : Level} (low : ∀ given, one.value given ≤ other.value given) (given_ : String → Metalean.Level ℓ) : one.meant given_ ≤ other.meant given_ := fun ν => by
  rw [Level.meant_value, Level.meant_value]; exact low _
namespace Pattern
variable {pattern : Pattern}
/-- Many binders name no variable beyond them but those each of what is in them may. -/
theorem _root_.Language.Kernel.gathered_shut {function : Bool} {types : Nat → Term} {body : Term} {count outer : Nat} (each : ∀ place, place < count → (types place).loose ≤ place + outer ∧ (types place).frees = []) (last : body.loose ≤ count + outer ∧ body.frees = []) : (Term.gathered function count types body).loose ≤ outer ∧ (Term.gathered function count types body).frees = [] := by
  have general : ∀ left, left ≤ count → ((List.range' (count - left) left).foldr (fun place body => (if function then Term.lambda else Term.pi) (types place) body) body).loose ≤ count - left + outer ∧ ((List.range' (count - left) left).foldr (fun place body => (if function then Term.lambda else Term.pi) (types place) body) body).frees = [] := by
    intro left
    induction left with
    | zero => exact fun _ => last
    | succ left ih =>
      intro low
      obtain ⟨loose, bare⟩ := ih (by omega)
      obtain ⟨loose', bare'⟩ := each (count - (left + 1)) (by omega)
      rw [List.range'_succ, List.foldr_cons, show count - (left + 1) + 1 = count - left by omega]
      generalize (List.range' (count - left) left).foldr _ body = rest at loose bare ⊢
      cases function <;> exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte, Term.loose]; omega, by simp only [Bool.false_eq_true, ↓reduceIte, Term.frees, bare, bare', List.append_nil]⟩
  have := general count (Nat.le_refl _)
  rwa [Nat.sub_self, Nat.zero_add, ← List.range_eq_range'] at this
/-- At its own levels its header is read as the type of a function of all it takes. -/
theorem own_header {M : Meanings ζ} (s : Fin pattern.kinds.length) : (pattern.header (pattern.kin s)).means M (own_level pattern.names) (fun _ => (.prop : Expr ζ _ 0)) = ((pattern.text M).all s).pi (.sort pattern.template.level) := by
  rw [Term.means, header, gathered_read, gathered_read]; exact (Tele.foldr_append Expr.forallE _ _ _).symm
/-- So many values more, over the parameters and so many of the others. -/
noncomputable def further (pattern : Pattern) (M : Meanings ζ) (count arms : Nat) (arm : Nat → Term) : Ctx ζ pattern.names.length (0 + pattern.params + count) (0 + pattern.params + count + arms) := .ofEntries fun place : Fin arms => pattern.told_in M count place (arm place)
/-- Indices that whatever takes what the type takes takes are such in MetaLean. -/
theorem Fits.aimed (sane : E ⊢ ok) {before : World} {M : Meanings ζ} (shut : before.Shut) (all : ∀ id, Stands pattern.names.length E M before id) (said : pattern.Says) (s : Fin pattern.kinds.length) {case : pattern.Case} {count arms : Nat} (low : count ≤ (pattern.shape case).fields) {arm indices : Nat → Term} (aimed : pattern.Aimed before (pattern.kin s) (pattern.shape case) count arms arm indices) :
    E[(pattern.text M).params ++ (pattern.text M).fields case count low ++ pattern.further M count arms arm] ⊢ Fin.append (fun p => .var ((p.castAdd _).castAdd _)) (fun i : Fin (pattern.kin s).indices => pattern.told_in M count arms (indices i)) ⊣ (pattern.text M).all s := by
  have typed := aimed.stood sane shut all (own_level pattern.names)
  rw [Term.means, Term.means, among, among, gathered_read, gathered_read, gathered_read, gathered_read, gathered_read, gathered_read] at typed
  obtain ⟨good, inner⟩ := lam_inverted sane .nil typed
  obtain ⟨good, inner⟩ := lam_inverted sane good inner
  obtain ⟨good, inner⟩ := lam_inverted sane good inner
  rw [Tele.nil_append] at good inner
  obtain ⟨_, _, body, same⟩ := Defeq.lam_inv (show E[_] ⊢ .lam _ _ : .forallE _ _ from inner)
  obtain ⟨domain, result⟩ := same.forallE_inj sane good
  have good := good.snoc domain.left
  have inner := result.1.symm.conv body
  have closed : (pattern.header (pattern.kin s)).loose = 0 ∧ (pattern.header (pattern.kin s)).frees = [] := by
    have := gathered_shut (function := false) (outer := 0) (types := pattern.param) (count := pattern.params) (body := .gathered false (pattern.kin s).indices (pattern.kin s).index (.sort pattern.level)) (fun place low => ⟨(said.params place low).1, (said.params place low).2.1⟩)
      (gathered_shut (fun place low => ⟨(said.indices _ (kin_among s) place low).1, (said.indices _ (kin_among s) place low).2.1⟩) ⟨Nat.zero_le _, rfl⟩)
    exact ⟨Nat.le_zero.mp this.1, this.2⟩
  -- the function, a variable, has the type its header says
  have header_ : ((pattern.header (pattern.kin s)).meant M (own_level pattern.names) (fun _ => (((.prop : Expr ζ _ 0).wkN pattern.params).wkN count).wkN arms) (Links.deeper (Links.deeper (Links.deeper (fun _ => .prop) pattern.params) count) arms)) = (((pattern.text M).all s).pi (.sort pattern.template.level)).wkClosed := by
    rw [← own_header]; exact Term.meant_closed closed.2 closed.1
  let spots : Subst ζ pattern.names.length (0 + pattern.params + (pattern.kin s).indices) (0 + pattern.params + count + arms) := Fin.append (fun p => .var ((p.castAdd _).castAdd _)) fun i => pattern.told_in M count arms (indices i)
  have wk_ : ∀ v, (Fin.append (fun p : Fin (0 + pattern.params) => ((.var ((p.castAdd count).castAdd arms) : Expr ζ pattern.names.length _).wk)) (fun i : Fin (pattern.kin s).indices => (pattern.told_in M count arms (indices i)).wk) v) = (spots v).wk := fun v => by
    induction v using Fin.addCases <;> simp only [spots, Fin.append_left, Fin.append_right]
  have given_ : (Term.applied (.bound 0) (binders pattern.params (count + arms + 1) ++ (List.range (pattern.kin s).indices).map fun i => (indices i).raised 1 0)).meant M (own_level pattern.names) (fun _ => ((((.prop : Expr ζ _ 0).wkN pattern.params).wkN count).wkN arms).wk) (inward (Links.deeper (Links.deeper (inside ζ _ pattern.params) count) arms)) = (Expr.var (Fin.last _)).apps fun v => (spots v).wk := by
    refine ((params_reads (ps := fun p => (.var ((p.castAdd count).castAdd arms) : Expr ζ _ _).wk) fun p => ?_).append (.range (xs := fun i => (pattern.told_in M count arms (indices i)).wk) fun i => ?_)).applied.trans (congrArg _ (funext wk_))
    · rw [show count + arms + 1 + (pattern.params - 1 - p) = arms + (count + (pattern.params - 1 - p)) + 1 by omega]
      refine congrArg Expr.wk (Links.deeper_past.trans ((congrArg (Expr.wkN · arms) ?_).trans (Expr.var_wkN _ _)))
      exact (Links.deeper_past.trans ((congrArg (Expr.wkN · count) ((congrArg (inside ζ _ pattern.params) (Nat.zero_add _).symm).trans (inside_is p))).trans (Expr.var_wkN _ _)))
    · refine Term.raised_meant.trans (Eq.trans ?_ ((Expr.subst_wk _).symm.trans Term.meant_subst).symm)
      exact congrArg₂ (Term.meant M _ _) (funext fun _ => (Expr.subst_wk _).symm) (funext fun _ => (Expr.subst_wk _).symm)
  have last := (congrArg (Defeq E _ _ _) (congrArg Expr.wk header_)).mp (CtxWF.varLast good)
  have fit := (closed_inverted sane good (T := .sort pattern.template.level) last ((congrArg (fun e => Defeq E _ e e _) given_).mp inner)).1
  intro v
  have there := fit v
  rw [show (Ctx.get v ((pattern.text M).all s)).subst (fun v => (spots v).wk) = ((Ctx.get v ((pattern.text M).all s)).subst spots).wk by rw [← Expr.subst_wk, Expr.subst_subst]; exact congrArg (Expr.subst · _) (funext fun v => (Expr.subst_wk _).symm)] at there
  exact Defeq.strengthen sane good there
/-- Where they are let in, what they say is well said, once every constant declared before stands. -/
theorem Fits.right (sane : E ⊢ ok) {before : World} {M : Meanings ζ} (shut : before.Shut) (all : ∀ id, Stands pattern.names.length E M before id) (fits : pattern.Fits before) (right : pattern.Right) : (pattern.text M).Right E := by
  have params : E[(pattern.text M).params] ⊢ ok := by
    have typed := fits.params.stood sane shut all (own_level pattern.names)
    rw [Term.means, Term.means, gathered_read, gathered_read] at typed
    have := (lam_inverted sane .nil typed).1
    rwa [Tele.nil_append] at this
  have field : ∀ (case : pattern.Case) (place : Fin (pattern.shape case).fields), E[(pattern.text M).params ++ (pattern.text M).fields case place (Nat.le_of_lt place.isLt)] ⊢ (pattern.text M).field case place : .sort ((pattern.text M).rank case place) := fun case place => by
    have typed := (fits.fields _ (kin_among case.1) _ (shape_among case) place place.isLt).stood sane shut all (own_level pattern.names)
    rw [Term.means, Term.means, among, among, gathered_read, gathered_read, gathered_read, gathered_read] at typed
    obtain ⟨good, inner⟩ := lam_inverted sane .nil typed
    have := (lam_inverted sane good inner).2
    rwa [Tele.nil_append] at this
  have reach : ∀ (case : pattern.Case) (own : Fin (pattern.shape case).holds) (place : Fin ((pattern.shape case).arms own)), E[(pattern.text M).params ++ (pattern.text M).fields case _ Shape.before_low ++ (pattern.text M).reach case own place (Nat.le_of_lt place.isLt)] ⊢ (pattern.text M).arm case own place : .sort ((pattern.text M).arm_rank case own place) := fun case own place => by
    have typed := (fits.arms _ (kin_among case.1) _ (shape_among case) own own.isLt place place.isLt).stood sane shut all (own_level pattern.names)
    rw [Term.means, Term.means, among, among, gathered_read, gathered_read, gathered_read, gathered_read, gathered_read, gathered_read] at typed
    obtain ⟨good, inner⟩ := lam_inverted sane .nil typed
    obtain ⟨good, inner⟩ := lam_inverted sane good inner
    have := (lam_inverted sane good inner).2
    rwa [Tele.nil_append] at this
  -- where a type has no indices, none are to fit
  have aimed : ∀ (s : Fin pattern.kinds.length) {case : pattern.Case} {count arms : Nat} (low : count ≤ (pattern.shape case).fields) {arm indices : Nat → Term}, E[(pattern.text M).params ++ (pattern.text M).fields case count low ++ pattern.further M count arms arm] ⊢ ok → (0 < (pattern.kin s).indices → pattern.Aimed before (pattern.kin s) (pattern.shape case) count arms arm indices) →
      E[(pattern.text M).params ++ (pattern.text M).fields case count low ++ pattern.further M count arms arm] ⊢ Fin.append (fun p => .var ((p.castAdd _).castAdd _)) (fun i : Fin (pattern.kin s).indices => pattern.told_in M count arms (indices i)) ⊣ (pattern.text M).all s := fun s {case count arms} low {arm indices} good aimed => by
    rcases Nat.eq_zero_or_pos (pattern.kin s).indices with none_ | some_
    · intro v
      induction v using Fin.addCases with
      | left p =>
        have := ((Branching.Text.lead_fits (Branching.Text.fields_right params (field case) count low)) p).wkN (Δ := pattern.further M count arms arm)
        rw [Expr.wkN_eq_subst ((Ctx.get _ _).subst _), Expr.subst_subst, Expr.var_wkN] at this
        rw [Fin.append_left, Branching.Text.all, Ctx.get_append, Branching.wkN_append]; exact this
      | right i => exact absurd (Nat.lt_of_lt_of_eq i.isLt none_) (Nat.not_lt_zero _)
    · exact Fits.aimed sane shut all right.said s low (aimed some_)
  exact {
    params, field
    indices := fun s => by
      rcases Nat.eq_zero_or_pos (pattern.kin s).indices with none_ | some_
      · exact .ofEntries fun i => absurd (Nat.lt_of_lt_of_eq i.isLt none_) (Nat.not_lt_zero _)
      have typed := (fits.indices _ (kin_among s) some_).stood sane shut all (own_level pattern.names)
      rw [Term.means, Term.means, gathered_read, gathered_read, gathered_read, gathered_read] at typed
      obtain ⟨good, inner⟩ := lam_inverted sane .nil typed
      have := (lam_inverted sane good inner).1
      rw [Tele.nil_append] at this
      have := this.teleWF.of_append.2
      rwa [Tele.nil_append] at this
    arms := reach
    arms_below := fun case own place => Level.meant_low (one := .imax _ _) (right.arms_below _ (kin_among case.1) _ (shape_among case) own own.isLt place place.isLt) _
    aims := fun case own => aimed (pattern.of case own) Shape.before_low (TeleWF.appendCtxWF (Branching.Text.reach_right (reach case own) _ (Nat.le_refl _)) (Branching.Text.fields_right params (field case) _ _)) fun some_ => by
      have := fits.aims _ (kin_among case.1) _ (shape_among case) own own.isLt
      rw [← of_is right.said] at this; exact this some_
    targets := fun case => aimed case.1 (case := case) (arms := 0) (arm := fun _ => .sort .zero) (Nat.le_refl _) (Branching.Text.fields_right params (field case) _ _) fun some_ => fits.targets _ (kin_among case.1) some_ _ (shape_among case)
    below := fun case place => (right.below _ (kin_among case.1) _ (shape_among case) place place.isLt).imp_left fun low => Level.meant_low low _
    above := fun is => (right.above is).meant _ }
/-- Where they are one type, that is the only one, and where it has one case that is the only one. -/
theorem alone_kin {kin : Kin} (one : pattern.kinds = [kin]) (s : Fin pattern.kinds.length) : pattern.kin s = kin := List.mem_singleton.mp (one ▸ kin_among s)
theorem alone_shape {shape : Shape} (case : pattern.Case) (one : (pattern.kin case.1).cases = [shape]) : pattern.shape case = shape := List.mem_singleton.mp (one ▸ shape_among case)
theorem Lone.is {kin : Kin} {shape : Shape} (apart : pattern.above = false) (lone : pattern.Lone kin shape) : pattern.template.lone = true := by
  obtain ⟨one, bare, case_, none_⟩ := lone
  refine decide_eq_true ⟨by change pattern.kinds.length = 1; rw [one]; rfl, fun s => ?_, fun case => ?_, apart, fun s => ?_⟩
  · change (pattern.kin s).cases.length = 1; rw [alone_kin one, case_]; rfl
  · change (pattern.shape case).holds = 0; rw [alone_shape case (by rw [alone_kin one, case_])]; exact none_
  · change (pattern.kin s).indices = 0; rw [alone_kin one]; exact bare
theorem Bare.is (bare : pattern.Bare) : pattern.template.bare = true := by
  obtain ⟨zero, kin, shape, one, case_, none_⟩ := bare
  have all : ∀ case : pattern.Case, (pattern.shape case).fields = 0 ∧ (pattern.shape case).holds = 0 := fun case => by
    rw [alone_shape case (by rw [alone_kin one, case_])]
    have : shape.size = shape.fields + shape.holds := by simpa using Fintype.card_congr shape.turn
    omega
  exact decide_eq_true ⟨by change pattern.kinds.length = 1; rw [one]; rfl, fun s => by change (pattern.kin s).cases.length = 1; rw [alone_kin one, case_]; rfl, all, zero.meant _⟩
/-- They may be taken apart as their recursors do. -/
theorem allowed {M : Meanings ζ} (right : pattern.Right) (levels : List (Metalean.Level ℓ)) : (pattern.text M).Opens (pattern.inner_into levels) := by
  cases anywhere : pattern.anywhere with
  | false => exact .inl (by simp [inner_into, Pattern.into, anywhere, Level.meant])
  | true =>
    obtain ⟨apart, ways⟩ := right.anywhere anywhere
    refine .inr ⟨apart, (fun case place => Level.meant_low ((right.below _ (kin_among case.1) _ (shape_among case) place place.isLt).resolve_right (by simp [apart])) _), ?_⟩
    rcases ways with never | ⟨kin, one, empty⟩ | ⟨kin, shape, lone⟩ | bare
    · refine .inl fun ν => ?_
      exact Nat.one_le_iff_ne_zero.mpr fun zero => never _ ((Level.meant_value (l := pattern.level) (given_ := own_level pattern.names)).symm.trans zero)
    · exact .inr (.inl ⟨by change pattern.kinds.length = 1; rw [one]; rfl, fun s => by change (pattern.kin s).cases.length = 0; rw [alone_kin one, empty]; rfl⟩)
    · exact .inr (.inr (.inl (lone.is apart)))
    · exact .inr (.inr (.inr bare.is))
end Pattern

/-! ### What a header computes to -/

/-- A function type that ends in this level. -/
def Term.Ends (level : Level) : Term → Prop
  | .sort other => other = level
  | .pi _ body => body.Ends level
  | _ => False
theorem Term.Ends.placed {level : Level} {t : Term} {values : List Term} : ∀ {depth : Nat}, t.Ends level → (t.placed values depth).Ends level := by
  induction t with
  | pi _ _ _ jh => exact fun is => jh (depth := _ + 1) is
  | sort => exact fun is => is
  | _ => exact fun is => is.elim
theorem Term.Ends.given {level : Level} {names : List String} {levels : List Level} {t : Term} (ends : t.Ends level) : (t.given names levels).Ends (level.given names levels) := by
  induction t with
  | pi _ _ _ jh => exact jh ends
  | sort => cases ends; rfl
  | _ => exact ends.elim
theorem gathered_ends {level : Level} {types : Nat → Term} {body : Term} {count : Nat} (ends : body.Ends level) : (Term.gathered false count types body).Ends level := by
  unfold Term.gathered
  induction List.range count with
  | nil => exact ends
  | cons _ _ ih => exact ih
theorem Term.Ends.no_count {level : Level} {t : Term} (ends : t.Ends level) : t.count = none := by cases t <;> first | rfl | exact ends.elim
variable {h : Hypotheses}
/-- The type of such a one is a level. -/
theorem Term.Ends.type_is {level : Level} {t type : Term} (ends : t.Ends level) (typed : Typed world h t type) : ∃ level', type = .sort level' := by
  cases typed with
  | sort => exact ⟨_, rfl⟩
  | pi => exact ⟨_, rfl⟩
  | number is => exact absurd (ends.no_count.symm.trans is) nofun
  | _ => exact ends.elim
theorem applied_no_ends {level : Level} : ∀ {arguments : List Term} {f : Term}, ¬ f.Ends level → ¬ (f.applied arguments).Ends level := fun {arguments} => by
  induction arguments with
  | nil => exact id
  | cons one rest ih => exact fun _ => ih (f := .apply _ one) id
/-- Such a type computes to nothing but itself. -/
theorem Becomes.ends_still (zeroed : world.Zeroed) {level : Level} {one other : Term} : Becomes world h one other → one.Ends level → other = one
  | .here _, _ => rfl
  | .past _ is rest, ends => by have same := is.ends_still zeroed ends; exact (rest.ends_still zeroed (same ▸ ends)).trans same
  | .iota .., ends | .lifted .., ends | .induced .., ends => absurd ends (applied_no_ends id)
  | .none _ is, ends | .next _ is _, ends => absurd (ends.no_count.symm.trans is) nofun
  | .expanded _ _ typed is _ _ _, ends | .only _ _ _ typed is _ _ _, ends => by obtain ⟨_, rfl⟩ := ends.type_is typed; exact absurd (is.sort_still zeroed rfl) (applied_no_sort nofun)
  | .first known _, ends => by obtain ⟨_, is⟩ := zeroed _ known; rw [is] at ends; exact ends.elim
/-- What a constant whose type ends in this level is given leaves a type that ends in it. -/
theorem Typed.spent (zeroed : world.Zeroed) {level : Level} : ∀ {arguments : List Term} {f type : Term}, (∀ type, Typed world h f type → type.Ends level) → Typed world h (f.applied arguments) type → type.Ends level := fun {arguments} => by
  induction arguments with
  | nil => exact fun each typed => each _ typed
  | cons one rest ih =>
    intro f type each typed
    refine ih (f := .apply f one) (fun type typed => ?_) typed
    generalize whole : Term.apply f one = t at typed
    cases typed with
    | apply f_ is =>
      cases whole
      have ends := each _ f_
      have same := is.ends_still zeroed ends
      rw [← same] at ends
      exact Term.Ends.placed (t := _) (depth := 0) ends
    | number is => subst whole; cases is
    | _ => cases whole
/-- The level a type so declared lies in, given its parameters. -/
theorem Typed.level_of (zeroed : world.Zeroed) {id : Int} {names : List String} {level : Level} {type : Term} {kind : Kind} (known : world.declared id = some ⟨names, type, kind⟩) (ends : type.Ends level) {levels : List Level} {arguments : List Term} {sort : Term} (typed : Typed world h ((Term.constant id levels).applied arguments) sort) {level' : Level} (is : Becomes world h sort (.sort level')) :
    level' = level.given names levels := by
  have ends' := Typed.spent zeroed (level := level.given names levels) (fun type typed => by
    cases typed with
    | constant known' => cases known.symm.trans known'; exact ends.given
    | number is => cases is) typed
  have same := is.ends_still zeroed ends'
  rw [← same] at ends'; exact ends'

/-! ### Each stands -/

namespace Pattern
variable {pattern : Pattern}
/-- What the rest of the world says of them: no other word is about their constants, only of one that is a proposition is each proof taken for one case, and none is the counts' type. -/
structure Alone (pattern : Pattern) (world : World) : Prop where
  blocks : ∀ id ∈ pattern.ids, id ∉ pattern.types → world.block id = none
  shortcut : ∀ id ∈ pattern.ids, ∀ kind, ¬ world.shortcut id kind
  text : ∀ id ∈ pattern.ids, world.text ≠ some (.constant id [])
  proofs : ∀ other declared facts, world.declared other = some declared → declared.kind = .recursor facts → facts.k = true → facts.of ∈ pattern.ids → facts.of ∈ pattern.types ∧ pattern.level.Same .zero
  counts : ∀ counting, world.counting = some counting → ∀ id ∈ pattern.ids, counting.number ≠ .constant id []
/-- No two of the types have the same id. -/
theorem Right.types_once (right : pattern.Right) (one other : Fin pattern.kinds.length) (same : (pattern.kin one).type = (pattern.kin other).type) : one = other := by
  have apart := right.apart
  rw [ids, added, List.map_flatten, List.nodup_flatten] at apart
  have rows : ∀ s : Fin pattern.kinds.length, ((pattern.kinds.mapIdx pattern.own).map (List.map (·.1)))[s.val]? = some ((pattern.own s (pattern.kin s)).map (·.1)) := fun s => by
    rw [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_eq_getElem s.isLt, kin_is s.isLt]; rfl
  have there : ∀ s : Fin pattern.kinds.length, (pattern.kin s).type ∈ (pattern.own s (pattern.kin s)).map (·.1) := fun s => List.mem_map.mpr ⟨_, own_type, rfl⟩
  have pairs := List.pairwise_iff_getElem.mp apart.2
  have never : ∀ one other : Fin pattern.kinds.length, one.val < other.val → (pattern.kin one).type ≠ (pattern.kin other).type := fun one other less same => by
    obtain ⟨low, is⟩ := List.getElem?_eq_some_iff.mp (rows one); obtain ⟨low', is'⟩ := List.getElem?_eq_some_iff.mp (rows other)
    have := pairs _ _ low low' less
    rw [is, is'] at this
    exact this (there one) (same ▸ there other)
  rcases Nat.lt_trichotomy one.val other.val with less | is | more
  · exact absurd same (never _ _ less)
  · exact Fin.ext is
  · exact absurd same.symm (never _ _ more)
variable {M : Meanings ζ} {η : Branching.Realised pattern.template ζ}
/-- What a constant is where it has a type: one given as many levels as it has. -/
theorem reads_long {id : Int} {count : Nat} {what : {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0} (reads : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = if levels.length = count then what levels else untyped) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ (M.constant id levels).wkClosed : A) :
    levels.length = count ∧ M.constant id levels = what levels := by
  have long : levels.length = count := by by_contra short; rw [reads, ite_eq_right short, Links.untyped_closed] at typed; exact untyped_is sane good typed
  exact ⟨long, by rw [reads, ite_eq_left long]⟩

variable (at_ : η.Stands E (pattern.text M)) (sane : E ⊢ ok) (right : pattern.Right) (said : pattern.Spoken M) (declared : pattern.Declared world) (alone : pattern.Alone world) (read : pattern.Read M η)
include at_ sane read
/-- The type given what makes it a type is given all its parameters and indices, and these fit. -/
theorem type_given (s : Fin pattern.kinds.length) (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {arguments : List (Expr ζ ℓ n)} {l : Metalean.Level ℓ} (typed : E[Γ] ⊢ M.call (pattern.kin s).type levels arguments : .sort l) :
    levels.length = pattern.names.length ∧ arguments.length = pattern.params + (pattern.kin s).indices ∧ (∃ is, M.call (pattern.kin s).type levels arguments = Branching.called (pattern.text M) η (by_place _ levels) (listed arguments) s is ∧ E[Γ] ⊢ Fin.append (listed arguments) is ⊣ ((pattern.text M).all s){by_place pattern.template.levels levels}) ∧ l = pattern.level.meant (by_name pattern.names levels) := by
  obtain ⟨_, head⟩ := appList_head typed
  obtain ⟨long, is⟩ := reads_long (read.type s) sane good head
  have function_ := closed_anywhere (Γ := Γ) (Branching.type_typed (s := s) (levels := by_place pattern.template.levels levels) at_.toMade at_.right)
  rw [Meanings.call, is] at typed ⊢
  obtain ⟨all, listed_, fit, type⟩ := closed_given sane good function_ (fun _ _ => Chain.sort_no_function sane good) (fun _ _ _ _ => Chain.sort_no_function sane good) typed
  have split : (listed arguments : Subst ζ ℓ (0 + pattern.params + (pattern.kin s).indices) n) = Fin.append (listed arguments) fun i => listed arguments (i.natAdd (0 + pattern.params)) := (Fin.append_castAdd_natAdd (f := listed arguments)).symm
  rw [split] at listed_ fit
  refine ⟨long, all.trans (congrArg (· + _) (Nat.zero_add _)), ⟨_, listed_, fit⟩, ?_⟩
  have := (typed.uniqTy sane good type).sort_inj sane good
  refine this.trans ((Level.meant_given (level := pattern.level) (given_ := own_level pattern.names) (levels := by_place pattern.names.length levels)).trans ?_)
  exact congrArg (Level.meant · pattern.level) (funext fun _ => own_level_is long)
include right said declared alone in
theorem case_stands (fielded : pattern.Fielded M) (case : pattern.Case) : Stands ℓ E M world (pattern.shape case).id :=
  stands_where (recursor := (pattern.shape case).id) (facts := pattern.facts case.1 (pattern.kin case.1)) (fun _ known => by cases (declared.case_is case).symm.trans known; exact .inr (.inl ⟨_, _, rfl⟩)) (alone.shortcut _ (case_among case)) (alone.text _ (case_among case))
    (fun _ known _ _ good _ _ typed => by cases (declared.case_is case).symm.trans known; exact (reads_long (read.case_ case) sane good typed).1)
    (fun _ known levels long => by
      cases (declared.case_is case).symm.trans known
      rw [case_type_read said read right.distinct case long, read.case_, ite_eq_left long]
      exact Branching.case_word_typed at_.toMade at_.right case)
    (fun _ known kind => by cases (declared.case_is case).symm.trans known; cases kind)
    (fun _ _ _ known kind k of => absurd (of ▸ (alone.proofs _ _ _ known kind k (of ▸ case_among case)).1) (declared.type_apart (declared.case_is case) nofun))
    (fun _ known is => absurd is (alone.counts _ known _ (case_among case)))
    (fun _ known => by rw [World.single, alone.blocks _ (case_among case) (declared.type_apart (declared.case_is case) nofun)] at known; cases known)
    (fielded.part _ (case_among case))
include right said declared alone in
theorem recursor_stands (fielded : pattern.Fielded M) (s : Fin pattern.kinds.length) : Stands ℓ E M world (pattern.kin s).recursor :=
  stands_where (facts := pattern.facts s (pattern.kin s)) (fun _ known => by cases (declared.recursor_is s).symm.trans known; exact .inr (.inr ⟨rfl, rfl⟩)) (alone.shortcut _ (recursor_among s)) (alone.text _ (recursor_among s))
    (fun _ known _ _ good _ _ typed => by cases (declared.recursor_is s).symm.trans known; exact (reads_long (read.recursor s) sane good typed).1)
    (fun _ known levels long => by
      cases (declared.recursor_is s).symm.trans known
      rw [recursor_type_read said read, read.recursor, ite_eq_left long]
      exact Branching.recursor_typed at_ at_.right (allowed right levels))
    (fun _ known _ _ n Γ good levels others before parameters fields place case rule A long case_is count rule_is typed => by
      cases (declared.recursor_is s).symm.trans known
      simp only [facts] at long case_is count rule_is ⊢
      rw [List.getElem?_map] at case_is count
      rw [List.getElem?_mapIdx] at rule_is
      obtain ⟨shape, at_place, rfl⟩ := Option.map_eq_some_iff.mp case_is
      rw [at_place] at count rule_is
      cases Option.some.inj rule_is
      obtain ⟨low, rfl⟩ := List.getElem?_eq_some_iff.mp at_place
      let case : pattern.Case := ⟨s, place, low⟩
      obtain ⟨early, spots, rfl, early_long, spots_long⟩ : ∃ early spots, before = early ++ spots ∧ early.length = pattern.shared ∧ spots.length = (pattern.kin s).indices := ⟨before.take pattern.shared, before.drop pattern.shared, (List.take_append_drop _ _).symm, by rw [List.length_take]; omega, by rw [List.length_drop]; omega⟩
      rw [List.take_left' early_long]
      obtain ⟨_, head⟩ := appList_head typed
      obtain ⟨_, recursor_⟩ := reads_long (read.recursor s) sane good head
      obtain ⟨_, major⟩ := appList_each typed (M.call (pattern.shape case).id others (parameters ++ fields)) (by simp [case, shape])
      obtain ⟨_, case_⟩ := reads_long (read.case_ case) sane good (appList_head major).choose_spec
      have rule_ := rule_read said read case (levels := levels)
      change E[Γ] ⊢ M.call (pattern.kin s).recursor levels (early ++ spots ++ [M.call (pattern.shape case).id others (parameters ++ fields)]) : A at typed
      change E[Γ] ⊢ M.call (pattern.kin s).recursor levels (early ++ spots ++ [M.call (pattern.shape case).id others (parameters ++ fields)]) ≡ ((pattern.rule (pattern.spot case) (pattern.shape case)).means M (by_name pattern.levels levels) fun _ => (.prop : Expr ζ ℓ 0)).wkClosed.appList (early ++ fields) : A
      rw [rule_]
      rw [Meanings.call, Meanings.call, recursor_, case_] at typed ⊢
      exact Branching.recursor_given (t := pattern.template) (case := case) at_ sane at_.right good (allowed right levels) (early_long.trans (by simp only [shared]; omega)) spots_long (Option.some.inj count).symm typed)
    (fun _ _ _ known kind k of => absurd (of ▸ (alone.proofs _ _ _ known kind k (of ▸ recursor_among s)).1) (declared.type_apart (declared.recursor_is s) nofun))
    (fun _ known is => absurd is (alone.counts _ known _ (recursor_among s)))
    (fun _ known => by rw [World.single, alone.blocks _ (recursor_among s) (declared.type_apart (declared.recursor_is s) nofun)] at known; cases known)
    (fielded.part _ (recursor_among s))

/-! ### A type of one case -/

omit at_ sane read in
/-- The block has each type under its id. -/
theorem Right.found (right : pattern.Right) (s : Fin pattern.kinds.length) : (pattern.kinds.mapIdx pattern.family).find? (·.id = (pattern.kin s).type) = some (pattern.family s (pattern.kin s)) := by
  refine List.find?_eq_some_iff_getElem.mpr ⟨by simp [family], s, by rw [List.length_mapIdx]; exact s.isLt, by rw [List.getElem_mapIdx, kin_is s.isLt], fun place before => ?_⟩
  have low : place < pattern.kinds.length := Nat.lt_trans before s.isLt
  rw [List.getElem_mapIdx, ← kin_is low]
  rw [Bool.not_eq_true']
  exact decide_eq_false fun same => absurd (congrArg Fin.val (right.types_once ⟨place, low⟩ s same)) (Nat.ne_of_lt before)
omit at_ sane read in
include declared right in
theorem is_single (s : Fin pattern.kinds.length) (bare : (pattern.kin s).indices = 0) {shape : Shape} (one : (pattern.kin s).cases = [shape]) : world.single (pattern.kin s).type = some ⟨pattern.params, shape.id, shape.size, pattern.names, pattern.case_type s shape, pattern.plain⟩ := by
  rw [World.single, declared.block _ (type_of_types s), Option.bind_some, Block.single, block]
  simp only [right.found, family, bare, one, List.map_cons, List.map_nil]
omit at_ sane read in
include declared right in
theorem single_is (s : Fin pattern.kinds.length) {single : Single} (known : world.single (pattern.kin s).type = some single) : (pattern.kin s).indices = 0 ∧ ∃ case : pattern.Case, case.1 = s ∧ (pattern.kin case.1).cases = [pattern.shape case] ∧ single = ⟨pattern.params, (pattern.shape case).id, (pattern.shape case).size, pattern.names, pattern.case_type case.1 (pattern.shape case), pattern.plain⟩ := by
  rw [World.single, declared.block _ (type_of_types s), Option.bind_some, Block.single, block] at known
  simp only [right.found, family] at known
  rcases bare : (pattern.kin s).indices with _ | _ <;> rw [bare] at known <;> rcases is : (pattern.kin s).cases with _ | ⟨shape, _ | ⟨_, _⟩⟩ <;> rw [is] at known <;> cases known
  have at_shape : pattern.shape ⟨s, 0, by rw [is]; exact Nat.one_pos⟩ = shape := alone_shape _ is
  exact ⟨rfl, ⟨s, 0, by rw [is]; exact Nat.one_pos⟩, rfl, by rw [at_shape]; exact is, by rw [at_shape]⟩
end Pattern
/-- The rest of so many binders, after some. -/
def Term.rest (count : Nat) (types : Nat → Term) (body : Term) : (left : Nat) → Term
  | 0 => body
  | left + 1 => .pi (types (count - (left + 1))) (Term.rest count types body left)
theorem rest_gathered {types : Nat → Term} {body : Term} {count : Nat} : Term.gathered false count types body = Term.rest count types body count := by
  have general : ∀ left, left ≤ count → (List.range' (count - left) left).foldr (fun place body => Term.pi (types place) body) body = Term.rest count types body left := by
    intro left
    induction left with
    | zero => exact fun _ => rfl
    | succ left ih => intro low; rw [List.range'_succ, List.foldr_cons, Term.rest, ← ih (by omega), show count - (left + 1) + 1 = count - left by omega]
  rw [Term.gathered, List.range_eq_range', ← general count (Nat.le_refl _), Nat.sub_self]; rfl
theorem under_gathered {types : Nat → Term} {body : Term} {count : Nat} : (Term.gathered false count types body).under count = body := by
  rw [rest_gathered]
  have general : ∀ left, (Term.rest count types body left).under left = body := fun left => by induction left with | zero => rfl | succ left ih => exact ih
  exact general count
/-- What a binder's place is read as, where these are given one after the other. -/
def after (part : Nat → Expr ζ ℓ n) (bound : Nat → Expr ζ ℓ n) : Nat → Nat → Expr ζ ℓ n
  | 0 => bound
  | done + 1 => put 0 [part done] (after part bound done)
theorem after_is {part bound : Nat → Expr ζ ℓ n} : ∀ {done index : Nat}, after part bound done index = if index < done then part (done - 1 - index) else bound (index - done) := fun {done} => by
  induction done with
  | zero => intro index; simp [after]
  | succ done ih =>
    intro index
    cases index with
    | zero => simp [after, put]
    | succ index =>
      simp only [after, put, Nat.not_lt_zero, ↓reduceIte, List.length_singleton, Nat.sub_zero, Nat.add_sub_cancel, show ¬ index + 1 < 1 by omega, ih, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
      congr 1; congr 1; omega
/-- Only so many fields are taken as there are, and the type of one, taken of a value, is that of its place, those before it read as taken of the same. -/
theorem Unfolds.is {M : Meanings ζ} {given_ : String → Metalean.Level ℓ} {part bound : Nat → Expr ζ ℓ n} {proof : Prop} {count : Nat} {types : Nat → Term} {body : Term} {free : Int → Expr ζ ℓ n} (never : ∀ domain more, body.meant M given_ free (after part bound count) ≠ .forallE domain more) : ∀ {left done rest : Nat} {T : Expr ζ ℓ n}, done + rest = count →
    Unfolds E Γ part proof done left ((Term.rest count types body rest).meant M given_ free (after part bound done)) T → left < rest ∧ T = (types (done + left)).meant M given_ free (after part bound (done + left)) := by
  intro left
  induction left with
  | zero =>
    intro done rest T whole unfolds
    cases rest with
    | zero =>
      obtain rfl : done = count := by omega
      rw [Term.rest] at unfolds
      generalize is : body.meant M given_ free (after part bound done) = K at unfolds
      cases unfolds; exact absurd is (never _ _)
    | succ rest =>
      rw [Term.rest, show count - (rest + 1) = done by omega, Term.meant] at unfolds
      cases unfolds; exact ⟨Nat.succ_pos _, rfl⟩
  | succ left ih =>
    intro done rest T whole unfolds
    cases rest with
    | zero =>
      obtain rfl : done = count := by omega
      rw [Term.rest] at unfolds
      generalize is : body.meant M given_ free (after part bound done) = K at unfolds
      cases unfolds; exact absurd is (never _ _)
    | succ rest =>
      rw [Term.rest, show count - (rest + 1) = done by omega, Term.meant] at unfolds
      cases unfolds with
      | later _ next =>
        rw [Expr.inst, Term.meant_subst] at next
        have env : (fun index => (inward (after part bound done) index).subst (Subst.id.extend (part done))) = after part bound (done + 1) := inward_inst
        rw [env, show (fun id => ((free id).wk).subst (Subst.id.extend (part done))) = free from funext fun id => by rw [Expr.wk_subst_extend, Expr.subst_id]] at next
        obtain ⟨low, is⟩ := ih (done := done + 1) (rest := rest) (by omega) next
        exact ⟨by omega, by rwa [show done + 1 + left = done + (left + 1) by omega] at is⟩
/-- Past the fields taken, the parameters are found. -/
theorem after_params {part : Nat → Expr ζ ℓ n} {parameters : List (Expr ζ ℓ n)} {params : Nat} (long : parameters.length = params) (done : Nat) (p : Fin params) : after part (put 0 parameters fun _ => .prop) done (done + (params - 1 - p)) = (listed parameters : Subst ζ ℓ (0 + params) n) (Fin.natAdd 0 p) := by
  subst long
  rw [after_is, ite_eq_right (by omega), Nat.add_sub_cancel_left, put, ite_eq_right (Nat.not_lt_zero _), ite_eq_left (by omega), listed, Fin.val_natAdd]
  congr 2; omega
namespace Shape
variable {shape : Shape}
/-- Where the values of other types come first, each value stands at the place its number says, those of the block's types counted after the others. -/
theorem owns_last (first : shape.places false = List.range shape.fields) : shape.places true = List.range' shape.fields shape.holds := by
  have all : shape.size = shape.fields + shape.holds := by simpa using Fintype.card_congr shape.turn
  have early : ∀ place, place < shape.fields ↔ shape.turns[place]?.map Option.isSome = some false := fun place => by rw [← places_are, first, List.mem_range]
  have split : shape.places true = (List.range' shape.fields shape.holds).filter fun place => shape.turns[place]?.map Option.isSome == some true := by
    have none_ : (List.range shape.fields).filter (fun place => shape.turns[place]?.map Option.isSome == some true) = [] := List.filter_eq_nil_iff.mpr fun place low => by
      rw [(early place).mp (List.mem_range.mp low)]; simp
    rw [places, show shape.turns.length = shape.fields + shape.holds from all, List.range_eq_range', ← List.range'_append_1, List.filter_append, ← List.range_eq_range', none_, List.nil_append, Nat.zero_add]
  refine split.trans (List.filter_eq_self.mpr fun place there => beq_iff_eq.mpr ?_)
  obtain ⟨past, low⟩ := List.mem_range'_1.mp there
  have low : place < shape.turns.length := Nat.lt_of_lt_of_eq low all.symm
  have late := mt (early place).mpr (Nat.not_lt.mpr past)
  rw [List.getElem?_eq_getElem low] at late ⊢
  cases is : (shape.turns[place]).isSome with
  | true => exact congrArg some is
  | false => exact absurd (congrArg some is) late
theorem first_at (first : shape.places false = List.range shape.fields) (field : Fin shape.fields) : (shape.places false)[field] = field := by simp only [Fin.getElem_fin, first, List.getElem_range]
theorem own_last (first : shape.places false = List.range shape.fields) (own : Fin shape.holds) : (shape.places true)[own] = shape.fields + own := by simp only [Fin.getElem_fin, owns_last first, List.getElem_range', Nat.one_mul]
theorem all_fields (none_ : shape.holds = 0) : shape.fields = shape.size := by
  have : shape.size = shape.fields + shape.holds := by simpa using Fintype.card_congr shape.turn
  omega
end Shape
theorem gathered_same {function : Bool} {types types' : Nat → Term} {body : Term} {count : Nat} (same : ∀ place, place < count → types place = types' place) : Term.gathered function count types body = Term.gathered function count types' body := by
  have general : ∀ places : List Nat, (∀ place ∈ places, place < count) → places.foldr (fun place body => (if function then Term.lambda else Term.pi) (types place) body) body = places.foldr (fun place body => (if function then Term.lambda else Term.pi) (types' place) body) body := fun places => by
    induction places with
    | nil => exact fun _ => rfl
    | cons place rest ih => exact fun low => by rw [List.foldr_cons, List.foldr_cons, same _ (low _ List.mem_cons_self), ih fun other is => low _ (List.mem_cons_of_mem _ is)]
  exact general _ fun _ is => List.mem_range.mp is
namespace Pattern
variable {pattern : Pattern} {M : Meanings ζ} {η : Branching.Realised pattern.template ζ}
/-- The type a field has, given the parameters and those before it, is what it says, these read so. -/
theorem lies_is (said : pattern.Spoken M) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) (case : pattern.Case) (field : Fin (pattern.shape case).fields) {ps : Subst ζ ℓ (0 + pattern.params) n} {xs : Subst ζ ℓ (pattern.shape case).fields n} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n}
    (early : ∀ one : Fin field.val, bound (field - 1 - one) = xs (one.castLE field.isLt.le)) (late : ∀ p : Fin pattern.params, bound (field + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) :
    Branching.Text.lies (t := pattern.template) (pattern.text M) (by_place pattern.template.levels levels) ps (case := case) xs field = ((pattern.shape case).field field).meant M (by_name pattern.names levels) free bound :=
  (told_given (said.known_field case field) long (fun _ _ => rfl) early late).symm
/-- The type of a case that holds no value of the block's types. -/
theorem lone_case_type {s : Nat} (bare : (pattern.kin s).indices = 0) {shape : Shape} (first : shape.places false = List.range shape.fields) (none_ : shape.holds = 0) : pattern.case_type s shape = .gathered false pattern.params pattern.param (.gathered false shape.fields shape.field (pattern.at_type s shape.fields [])) := by
  rw [case_type, ← Shape.all_fields none_, targets, bare]
  refine congrArg _ (gathered_same fun place low => ?_)
  have at__ : (shape.places false)[(⟨place, low⟩ : Fin shape.fields)] = place := Shape.first_at first ⟨place, low⟩
  have before_ : shape.before false place = place := by have := Shape.before_at (shape := shape) (own := false) ⟨place, low⟩; rwa [at__] at this
  have lies_ := lies_field (pattern := pattern) (shape := shape) (gap := 0) ⟨place, low⟩
  rw [at__] at lies_
  rw [lies_]; unfold Shape.seen Shape.seen_in; rw [before_]
  refine Term.renumbered_still fun index => ?_
  split
  · rw [List.getD_eq_getElem?_getD, first, List.getElem?_range (show place - 1 - index < shape.fields by omega), Option.getD_some]; omega
  · omega
/-- What stands for these types numbers what a case holds as wax does, where the values of the block's types come last. -/
def Numbered (pattern : Pattern) (η : Branching.Realised pattern.template ζ) : Prop := ∀ case : pattern.Case, (pattern.shape case).places false = List.range (pattern.shape case).fields → ∀ place : Fin (pattern.shape case).size, η.place case place = place
theorem Numbered.parts_at (numbered : pattern.Numbered η) {case : pattern.Case} (first : (pattern.shape case).places false = List.range (pattern.shape case).fields) (of : Expr ζ ℓ n) (place : Fin (pattern.shape case).size) : Branching.parts η case of place = .proj place of := congrArg (Expr.proj · of) (numbered case first place)
variable (at_ : η.Stands E (pattern.text M)) (sane : E ⊢ ok) (right : pattern.Right) (said : pattern.Spoken M) (declared : pattern.Declared world) (alone : pattern.Alone world) (read : pattern.Read M η) (fielded : pattern.Fielded M)
include at_ sane said in
/-- Nothing is taken out of a proof of what holds a value that is no proof, where the next field is of this value. -/
theorem hidden_unfolds {n : Nat} {Γ : Ctx ζ ℓ 0 n} {case : pattern.Case} {levels : List (Metalean.Level ℓ)} {parameters : List (Expr ζ ℓ n)} {part : Nat → Expr ζ ℓ n} {place : Nat} {T : Expr ζ ℓ n} (good : E[Γ] ⊢ ok) (long : parameters.length = pattern.params) (levels_ : levels.length = pattern.names.length) (params : E[Γ] ⊢ (listed parameters : Subst ζ ℓ (0 + pattern.params) n) ⊣ (pattern.text M).params{by_place pattern.template.levels levels})
    (hidden : (pattern.shape case).Hidden) (low : place < (pattern.shape case).fields) {body : Term} (zero : pattern.level.Same .zero)
    (unfolds : Unfolds E Γ part (pattern.level.Same .zero) 0 place ((Term.rest (pattern.shape case).fields (pattern.shape case).field body (pattern.shape case).fields).meant M (by_name pattern.names levels) (fun _ => .prop) (put 0 parameters fun _ => .prop)) T) : False := by
  obtain ⟨some_, never, next⟩ := hidden
  -- the first field is no proof
  have first : ¬ E[Γ] ⊢ ((pattern.shape case).field 0).meant M (by_name pattern.names levels) (fun _ => .prop) (put 0 parameters fun _ => .prop) : .prop := fun typed => by
    have there := Branching.lies_typed (t := pattern.template) at_.right (xs := fun _ => .prop) params (case := case) ⟨0, some_⟩ fun before less => absurd less (Nat.not_lt_zero _)
    rw [lies_is said levels_ case ⟨0, some_⟩ (free := fun _ => .prop) (bound := put 0 parameters fun _ => .prop) nofun fun p => by have := after_params (part := part) long 0 p; simpa [after] using this] at there
    have zero_ := (there.uniqTy sane good typed).sort_inj sane good
    refine never (fun name => (by_name pattern.names levels name).eval fun _ => 0) ?_
    rw [← Level.meant_value]
    have named : (((pattern.shape case).rank 0).meant (own_level pattern.names)){by_place pattern.names.length levels} = ((pattern.shape case).rank 0).meant (by_name pattern.names levels) := Level.meant_given.trans (congrArg (Level.meant · _) (funext fun _ => own_level_is levels_))
    rw [← named]; exact (congrArg (Metalean.Level.eval fun _ => 0) zero_).trans rfl
  obtain ⟨more, count⟩ : ∃ more, (pattern.shape case).fields = more + 1 := ⟨(pattern.shape case).fields - 1, by omega⟩
  rw [count, Term.rest, show more + 1 - (more + 1) = 0 by omega, Term.meant] at unfolds
  cases unfolds with
  | here proof => exact first (proof zero)
  | later proof _ =>
    rcases proof zero with ⟨still, is⟩ | is
    · obtain ⟨less, rfl⟩ : ∃ less, more = less + 1 := ⟨more - 1, by omega⟩
      have mentions := next.resolve_left (by omega)
      rw [Term.rest, show less + 1 + 1 - (less + 1) = 1 by omega, Term.meant] at is
      have same := (congrArg (fun e : Expr ζ ℓ (n + 1) => e.subst (Subst.id.extend .prop)) is).trans ((Expr.inst_wk still .prop).trans ((Expr.inst_wk still (.sort .one)).symm.trans (congrArg (fun e : Expr ζ ℓ (n + 1) => e.subst (Subst.id.extend (.sort .one))) is).symm))
      simp only [Expr.subst, Term.meant_subst] at same
      injection same with _ same
      have := Term.meant_mentions mentions same
      simp only [inward, Expr.subst, Subst.extend_last] at this
      injection this with _ levels_
      exact absurd (congrArg (Metalean.Level.eval fun _ => 0) levels_) (by simp)
    · exact first is
variable (numbered : pattern.Numbered η)
include at_ sane right said read declared fielded numbered
/-- A type of one case stands with its fields: each is what the case was given, has the type the case gives it, and all of them make up a value. -/
theorem single_stands (zeroed : world.Zeroed) (s : Fin pattern.kinds.length) {single : Single} (known : world.single (pattern.kin s).type = some single) : single.Stands ℓ E M world (pattern.kin s).type pattern.level := by
  obtain ⟨bare, case, rfl, one, rfl⟩ := single_is right declared s known
  obtain ⟨first_, hides⟩ := right.single _ (kin_among case.1) bare _ one
  have spoken := at_.right
  have given_ := fun {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {arguments : List (Expr ζ ℓ n)} {l : Metalean.Level ℓ} => type_given (Γ := Γ) at_ sane read case.1 good (levels := levels) (arguments := arguments) (l := l)
  have single_ : pattern.above = false → pattern.template.single case.1 = true := fun above => decide_eq_true ⟨by change (pattern.kin case.1).cases.length = 1; rw [one]; rfl, above, bare⟩
  -- it has no indices, so whatever they are they are the same
  have nowhere : ∀ {ℓ n : Nat} {is is' : Subst ζ ℓ (pattern.kin case.1).indices n}, is = is' := fun {_ _ _ _} => funext fun i => absurd i.isLt (by omega)
  have whole_ : ∀ {ℓ n : Nat} {parameters : List (Expr ζ ℓ n)} {is : Subst ζ ℓ (pattern.kin case.1).indices n}, (listed parameters : Subst ζ ℓ (0 + pattern.params + (pattern.kin case.1).indices) n) = Fin.append (listed parameters) is := fun {_ _ parameters _} => (Fin.append_castAdd_natAdd (f := listed parameters)).symm.trans (congrArg _ nowhere)
  -- a case given as many as it takes, where that has a type
  have cased_ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {parameters fields : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (long : parameters.length = pattern.params) (count : fields.length = (pattern.shape case).size) (typed : E[Γ] ⊢ M.call (pattern.shape case).id levels (parameters ++ fields) : A) :
      E[Γ] ⊢ M.call (pattern.shape case).id levels (parameters ++ fields) ≡ Branching.made η (by_place _ levels) (listed parameters) case (listed fields) : M.call (pattern.kin case.1).type levels parameters ∧ E[Γ] ⊢ (listed parameters : Subst ζ ℓ (0 + pattern.params) n) ⊣ (pattern.text M).params{by_place pattern.template.levels levels} ∧
        Branching.Fits (t := pattern.template) E Γ (pattern.text M) (Branching.kinds η (by_place _ levels)) (by_place _ levels) (listed parameters) case (listed fields) (listed fields) := by
    obtain ⟨_, head⟩ := appList_head typed
    obtain ⟨levels_, is⟩ := reads_long (read.case_ case) sane good head
    have type_ : M.constant (pattern.kin case.1).type levels = Branching.type_word (pattern.text M) η (by_place _ levels) case.1 := by rw [read.type, ite_eq_left levels_]
    have function_ := closed_anywhere (Γ := Γ) (Branching.case_word_typed (levels := by_place pattern.template.levels levels) at_.toMade spoken case)
    have call_is : M.call (pattern.shape case).id levels (parameters ++ fields) = Branching.cased (pattern.text M) η (by_place pattern.template.levels levels) (listed parameters) case (listed fields) := by
      rw [Meanings.call, is, listed_fits (count := 0 + pattern.params + (pattern.shape case).size) (by rw [List.length_append]; omega), Branching.listed_append (by omega)]; rfl
    rw [call_is] at typed ⊢
    obtain ⟨params, fits⟩ := Branching.whole_fits.mp (closed_inverted sane good function_ typed).1
    have fits := fits.kind at_.toMade spoken good params
    have is := Branching.called_is (η := η) at_.toMade spoken (Branching.targets_fit spoken params fits.others)
    have call_type : M.call (pattern.kin case.1).type levels parameters = Branching.called (pattern.text M) η (by_place _ levels) (listed parameters) case.1 ((pattern.text M).targets (by_place pattern.template.levels levels) (listed parameters) case (Branching.others (t := pattern.template) (case := case) (listed fields))) := by
      rw [Meanings.call, type_, listed_fits (count := 0 + pattern.params + (pattern.kin case.1).indices) (by omega), whole_]; rfl
    exact ⟨call_type ▸ .defeqDF is.symm (Branching.cased_is at_.toMade spoken good params fits), params, fits⟩
  have projection := fun apart place low {ℓ n : Nat} => fielded.type apart case.1 bare _ one place low (ℓ := ℓ) (n := n)
  -- a value of the type at these parameters
  have value_ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {parameters : List (Expr ζ ℓ n)} {e : Expr ζ ℓ n} (typed : E[Γ] ⊢ e : M.call (pattern.kin case.1).type levels parameters) :
      levels.length = pattern.names.length ∧ ∃ is, E[Γ] ⊢ Fin.append (listed parameters) is ⊣ ((pattern.text M).all case.1){by_place pattern.template.levels levels} ∧ E[Γ] ⊢ e : Branching.kind η (by_place pattern.template.levels levels) (listed parameters) case.1 is ∧
        E[Γ] ⊢ M.call (pattern.kin case.1).type levels parameters ≡ Branching.kind η (by_place pattern.template.levels levels) (listed parameters) case.1 is typ := by
    obtain ⟨_, lies⟩ := typed.regular
    obtain ⟨levels_, _, ⟨is, call_is, fit⟩, _⟩ := given_ good lies
    have same := Branching.called_is (η := η) at_.toMade spoken fit
    rw [call_is] at typed ⊢
    exact ⟨levels_, is, fit, .defeqDF same typed, .ofDefEq same⟩
  exact {
    ranks := fun other heads _ _ _ _ _ typed is => by rw [typed.level_of (fun counting is => zeroed counting (heads.counting counting is)) (heads.known (declared.type_is case.1)).choose_spec (gathered_ends (gathered_ends (level := pattern.level) rfl)) is]; exact fun _ => rfl
    proof := fun zero _ _ good levels parameters l typed => by rw [(given_ good typed).2.2.2]; exact zero.meant _
    long := fun good _ _ _ typed => (given_ good typed).2.1.trans (by rw [bare]; rfl)
    case_ := fun good levels parameters fields A long count typed => (cased_ good long count typed).1.left
    field := fun {n Γ} good levels parameters fields place value A long count is typed => by
      have count : fields.length = (pattern.shape case).size := count
      have long : parameters.length = pattern.params := long
      have low : place < (pattern.shape case).size := by have := (List.getElem?_eq_some_iff.mp is).1; omega
      cases apart : pattern.above with
      | true => exact (untyped_is sane good (fielded.hidden apart _ _ _ ▸ typed)).elim
      | false =>
      rw [projection apart place low] at typed ⊢
      obtain ⟨_, of_⟩ := field_of sane good typed
      obtain ⟨made_, params, fits⟩ := cased_ good long count of_
      have first := field_same sane good (e' := Branching.made η (by_place pattern.template.levels levels) (listed parameters) case (listed fields)) (fun other => (made_.left.uniqTy sane good other).conv made_) typed
      obtain ⟨_, second⟩ := at_.parts_compute good (single_ apart) params fits ⟨place, low⟩
      rw [numbered.parts_at first_] at second
      have there : (listed fields : Subst ζ ℓ (pattern.shape case).size n) ⟨place, low⟩ = value := by change fields[place]?.getD .prop = value; rw [is]; rfl
      have second := there ▸ second
      exact first.trans ((second.left.uniqTy sane good first.right).conv second)
    unfolds := fun {n Γ} good levels parameters e place T long typed unfolds => by
      obtain ⟨levels_, spot, fit, of_, _⟩ := value_ good typed
      have params := (Branching.all_are.mp fit).1
      -- its fields end in the type, which is no function
      have ends : ∀ domain more, (pattern.at_type case.1 (pattern.shape case).size []).meant M (by_name pattern.names levels) (fun _ => .prop) (after (fun done => M.projection (pattern.kin case.1).type (done + 1) e) (put 0 parameters fun _ => .prop) (pattern.shape case).size) ≠ .forallE domain more := fun domain more same => by
        have read_ := at_type_read (given_ := by_name pattern.names levels) (free := fun _ => .prop) read case.1 (after_params (part := fun done => M.projection (pattern.kin case.1).type (done + 1) e) long (pattern.shape case).size) (is := spot) (indices := []) ⟨bare.symm, fun i => absurd i.isLt (by omega)⟩
        rw [own_levels_is right.distinct levels_] at read_
        have this := (congrArg (fun e => Defeq E Γ e (Branching.kind η (by_place pattern.template.levels levels) (listed parameters) case.1 spot) _) (read_.symm.trans same)).mp (Branching.called_is (η := η) at_.toMade spoken fit)
        exact at_.kind_never good (.ofDefEq this.symm)
      change Unfolds E Γ _ _ 0 place (((pattern.case_type case.1 (pattern.shape case)).under pattern.params).meant M (by_name pattern.names levels) (fun _ => .prop) (put 0 parameters fun _ => .prop)) T at unfolds
      cases apart : pattern.above with
      | true =>
        obtain ⟨none_, hidden⟩ := hides apart
        have total := Shape.all_fields none_
        rw [lone_case_type bare first_ none_, under_gathered, rest_gathered] at unfolds
        rw [← total] at ends
        exact (hidden_unfolds at_ sane said good long levels_ params hidden (Unfolds.is (done := 0) ends (Nat.zero_add _) unfolds).1 (right.above apart) unfolds).elim
      | false =>
      rw [case_type, under_gathered, rest_gathered, targets, bare] at unfolds
      obtain ⟨low, is⟩ := Unfolds.is (done := 0) ends (Nat.zero_add _) unfolds
      rw [projection apart place low]
      have there := (at_.parts_fit (case := case) good (single_ apart) params of_).called at_.toMade spoken good params
      have there := there.lying ⟨place, low⟩
      rw [numbered.parts_at first_, show Branching.others (Branching.parts η case e) = fun before : Fin (pattern.shape case).fields => .proj before e from funext fun before => (numbered.parts_at first_ e _).trans (congrArg (Expr.proj · e) (Shape.first_at first_ before))] at there
      have same : T = (pattern.text M).lying η (by_place pattern.template.levels levels) (listed parameters) (case := case) (fun before => .proj before e) ⟨place, low⟩ := by
        rw [is, Nat.zero_add]
        refine lies_read (gap := 0) said read levels_ (own_levels_is right.distinct levels_) case (fun _ _ => rfl) ⟨place, low⟩ (fun one before => ?_) (after_params long place)
        have low_ := one.isLt
        rw [Shape.first_at first_] at before ⊢
        simp only at before ⊢
        rw [after_is, ite_eq_left (by omega), show place - 1 - (place - 1 - one.val) = one by omega]
        exact projection apart one (Nat.lt_trans before low) e
      rw [same]; exact there
    eta := fun plain _ _ _ good levels parameters e long typed => by
      obtain ⟨apart, _, _, lone⟩ := right.plain plain
      obtain ⟨levels_, spot, fit, of_, same⟩ := value_ good typed
      have params := (Branching.all_are.mp fit).1
      have whole := same.symm.conv (Branching.eta_cased (t := pattern.template) at_ good (lone.is apart) case params of_)
      refine (congrArg (fun other => Defeq E _ e other _) ?_).mp whole
      change _ = M.call (pattern.shape case).id levels (parameters ++ (List.range (pattern.shape case).size).map _)
      rw [Meanings.call, read.case_, ite_eq_left levels_]
      have long : parameters.length = pattern.params := long
      refine (listed_fits (count := 0 + pattern.params + (pattern.shape case).size) (by rw [List.length_append, List.length_map, List.length_range]; omega)).trans (congrArg _ ((Branching.listed_append (by omega)).trans (congrArg (Fin.append _) (funext fun place => ?_)))) |>.symm
      rw [numbered.parts_at first_, listed]
      refine Eq.trans (b := M.projection (pattern.kin case.1).type (place.val + 1) e) (congrArg (Option.getD · Expr.prop) (a₂ := some _) ?_) (projection apart place place.isLt e)
      rw [List.getElem?_map, List.getElem?_range place.isLt]; rfl }
include alone in
theorem type_stands (zeroed : world.Zeroed) (s : Fin pattern.kinds.length) : Stands ℓ E M world (pattern.kin s).type :=
  stands_where (recursor := (pattern.kin s).type) (facts := pattern.facts s (pattern.kin s)) (fun _ known => by cases (declared.type_is s).symm.trans known; exact .inl rfl) (alone.shortcut _ (type_among s)) (alone.text _ (type_among s))
    (fun _ known _ _ good _ _ typed => by cases (declared.type_is s).symm.trans known; exact (reads_long (read.type s) sane good typed).1)
    (fun _ known levels long => by
      cases (declared.type_is s).symm.trans known
      rw [header_read said s long, read.type, ite_eq_left long]
      exact Branching.type_typed at_.toMade at_.right)
    (fun _ known kind => by cases (declared.type_is s).symm.trans known; cases kind)
    (fun _ _ _ known kind k of _ _ good _ _ _ typed => by
      rw [(type_given at_ sane read s good typed).2.2.2]; exact (alone.proofs _ _ _ known kind k (of ▸ type_among s)).2.meant _)
    (fun _ known is => absurd is (alone.counts _ known _ (type_among s)))
    (fun _ known => ⟨_, single_stands at_ sane right said declared read fielded numbered zeroed s known⟩)
    (fielded.part _ (type_among s))
include alone in
/-- Every constant they declare stands. -/
theorem all_stand (zeroed : world.Zeroed) : ∀ id ∈ pattern.ids, Stands ℓ E M world id := fun id among => by
  obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
  obtain ⟨s, inside⟩ := added_own inside
  rcases own_is inside with rfl | ⟨at__, rfl⟩ | rfl
  · exact type_stands at_ sane right said declared alone read fielded numbered zeroed s
  · exact case_stands at_ sane right said declared alone read fielded ⟨s, at__⟩
  · exact recursor_stands at_ sane right said declared alone read fielded s
end Pattern
#print axioms Pattern.all_stand
end Language.Kernel
