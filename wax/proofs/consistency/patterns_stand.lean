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
theorem own_header {M : Meanings ζ} : pattern.header.means M (own_level pattern.names) (fun _ => (.prop : Expr ζ _ 0)) = (pattern.text M).all.pi (.sort pattern.template.level) := by
  rw [Term.means, header, gathered_read, gathered_read]; exact (Tele.foldr_append Expr.forallE _ _ _).symm
/-- Indices that whatever takes what the type takes takes are such in MetaLean. -/
theorem Fits.aimed (sane : E ⊢ ok) {before : World} {M : Meanings ζ} (shut : before.Shut) (all : ∀ id, Stands pattern.names.length E M before id) (said : pattern.Says) {case : Fin pattern.cases.length} {count : Nat} (low : count ≤ pattern.cases[case].fields) {indices : Nat → Term} (aimed : pattern.Aimed before pattern.cases[case] count indices) :
    E[(pattern.text M).params ++ (pattern.text M).fields case count low] ⊢ Fin.append (fun p => .var (p.castAdd _)) (fun i : Fin pattern.indices => pattern.told M count (indices i)) ⊣ (pattern.text M).all := by
  have typed := aimed.stood sane shut all (own_level pattern.names)
  rw [Term.means, Term.means, among, among, gathered_read, gathered_read, gathered_read, gathered_read] at typed
  obtain ⟨good, inner⟩ := lam_inverted sane .nil typed
  obtain ⟨good, inner⟩ := lam_inverted sane good inner
  rw [Tele.nil_append] at good inner
  obtain ⟨_, _, body, same⟩ := Defeq.lam_inv (show E[_] ⊢ .lam _ _ : .forallE _ _ from inner)
  obtain ⟨domain, result⟩ := same.forallE_inj sane good
  have good := good.snoc domain.left
  have inner := result.1.symm.conv body
  have closed : pattern.header.loose = 0 ∧ pattern.header.frees = [] := by
    have := gathered_shut (function := false) (outer := 0) (types := pattern.param) (count := pattern.params) (body := .gathered false pattern.indices pattern.index (.sort pattern.level)) (fun place low => ⟨(said.params place low).1, (said.params place low).2.1⟩)
      (gathered_shut (fun place low => ⟨(said.indices place low).1, (said.indices place low).2.1⟩) ⟨Nat.zero_le _, rfl⟩)
    exact ⟨Nat.le_zero.mp this.1, this.2⟩
  -- the function, a variable, has the type its header says
  have header_ : (pattern.header.meant M (own_level pattern.names) (fun _ => ((.prop : Expr ζ _ 0).wkN pattern.params).wkN count) (Links.deeper (Links.deeper (fun _ => .prop) pattern.params) count)) = ((pattern.text M).all.pi (.sort pattern.template.level)).wkClosed := by
    rw [← own_header]; exact Term.meant_closed closed.2 closed.1
  let spots : Subst ζ pattern.names.length (0 + pattern.params + pattern.indices) (0 + pattern.params + count) := Fin.append (fun p => .var (p.castAdd _)) fun i => pattern.told M count (indices i)
  have wk_ : ∀ v, (Fin.append (fun p : Fin (0 + pattern.params) => ((.var (p.castAdd count) : Expr ζ pattern.names.length _).wk)) (fun i : Fin pattern.indices => (pattern.told M count (indices i)).wk) v) = (spots v).wk := fun v => by
    induction v using Fin.addCases <;> simp only [spots, Fin.append_left, Fin.append_right]
  have given_ : (Term.applied (.bound 0) (binders pattern.params (count + 1) ++ (List.range pattern.indices).map fun i => (indices i).raised 1 0)).meant M (own_level pattern.names) (fun _ => (((.prop : Expr ζ _ 0).wkN pattern.params).wkN count).wk) (inward (Links.deeper (inside ζ _ pattern.params) count)) = (Expr.var (Fin.last _)).apps fun v => (spots v).wk := by
    refine ((params_reads (ps := fun p => (.var (p.castAdd count) : Expr ζ _ _).wk) fun p => ?_).append (.range (xs := fun i => (pattern.told M count (indices i)).wk) fun i => ?_)).applied.trans (congrArg _ (funext wk_))
    · rw [show count + 1 + (pattern.params - 1 - p) = count + (pattern.params - 1 - p) + 1 by omega]
      exact congrArg Expr.wk (Links.deeper_past.trans ((congrArg (Expr.wkN · count) ((congrArg (inside ζ _ pattern.params) (Nat.zero_add _).symm).trans (inside_is p))).trans (Expr.var_wkN _ _)))
    · refine Term.raised_meant.trans (Eq.trans ?_ ((Expr.subst_wk _).symm.trans Term.meant_subst).symm)
      exact congrArg₂ (Term.meant M _ _) (funext fun _ => (Expr.subst_wk _).symm) (funext fun _ => (Expr.subst_wk _).symm)
  have last := (congrArg (Defeq E _ _ _) (congrArg Expr.wk header_)).mp (CtxWF.varLast good)
  have fit := (closed_inverted sane good (T := .sort pattern.template.level) last ((congrArg (fun e => Defeq E _ e e _) given_).mp inner)).1
  intro v
  have there := fit v
  rw [show (Ctx.get v (pattern.text M).all).subst (fun v => (spots v).wk) = ((Ctx.get v (pattern.text M).all).subst spots).wk by rw [← Expr.subst_wk, Expr.subst_subst]; exact congrArg (Expr.subst · _) (funext fun v => (Expr.subst_wk _).symm)] at there
  exact Defeq.strengthen sane good there
/-- Where it is let in, what it says is well said, once every constant declared before stands. -/
theorem Fits.right (sane : E ⊢ ok) {before : World} {M : Meanings ζ} (shut : before.Shut) (all : ∀ id, Stands pattern.names.length E M before id) (fits : pattern.Fits before) (right : pattern.Right) : (pattern.text M).Right E := by
  have params : E[(pattern.text M).params] ⊢ ok := by
    have typed := fits.params.stood sane shut all (own_level pattern.names)
    rw [Term.means, Term.means, gathered_read, gathered_read] at typed
    have := (lam_inverted sane .nil typed).1
    rwa [Tele.nil_append] at this
  have field : ∀ (case : Fin pattern.cases.length) (place : Fin pattern.cases[case].fields), E[(pattern.text M).params ++ (pattern.text M).fields case place (Nat.le_of_lt place.isLt)] ⊢ (pattern.text M).field case place : .sort ((pattern.text M).rank case place) := fun case place => by
    have typed := (fits.fields _ (List.getElem_mem case.isLt) place place.isLt).stood sane shut all (own_level pattern.names)
    rw [Term.means, Term.means, among, among, gathered_read, gathered_read, gathered_read, gathered_read] at typed
    obtain ⟨good, inner⟩ := lam_inverted sane .nil typed
    have := (lam_inverted sane good inner).2
    rwa [Tele.nil_append] at this
  -- where it has no indices, none are to fit
  have aimed : ∀ {case : Fin pattern.cases.length} {count : Nat} (low : count ≤ pattern.cases[case].fields) {indices : Nat → Term}, (0 < pattern.indices → pattern.Aimed before pattern.cases[case] count indices) →
      E[(pattern.text M).params ++ (pattern.text M).fields case count low] ⊢ Fin.append (fun p => .var (p.castAdd _)) (fun i : Fin pattern.indices => pattern.told M count (indices i)) ⊣ (pattern.text M).all := fun {case count} low {indices} aimed => by
    rcases Nat.eq_zero_or_pos pattern.indices with none_ | some_
    · have good := Branching.Text.fields_right params (field case) count low
      intro v
      induction v using Fin.addCases with
      | left p =>
        have := good.var (p.castAdd count)
        rw [Ctx.get_append, Expr.wkN_eq_subst] at this
        rw [Fin.append_left, Branching.Text.all, Ctx.get_append, Branching.wkN_append]; exact this
      | right i => exact absurd (Nat.lt_of_lt_of_eq i.isLt none_) (Nat.not_lt_zero _)
    · exact Fits.aimed sane shut all right.said low (aimed some_)
  exact {
    params, field
    indices := by
      have typed := fits.indices.stood sane shut all (own_level pattern.names)
      rw [Term.means, Term.means, gathered_read, gathered_read, gathered_read, gathered_read] at typed
      obtain ⟨good, inner⟩ := lam_inverted sane .nil typed
      have := (lam_inverted sane good inner).1
      rw [Tele.nil_append] at this
      have := this.teleWF.of_append.2
      rwa [Tele.nil_append] at this
    aims := fun case own => aimed Shape.before_low fun some_ => fits.aims some_ _ (List.getElem_mem case.isLt) own own.isLt
    targets := fun case => aimed (Nat.le_refl _) fun some_ => fits.targets some_ _ (List.getElem_mem case.isLt)
    below := fun case place => (right.below _ (List.getElem_mem case.isLt) place place.isLt).imp_left fun low => Level.meant_low low _
    above := fun is => (right.above is).meant _ }
/-- It may be taken apart as its recursor does. -/
theorem allowed {M : Meanings ζ} (right : pattern.Right) (levels : List (Metalean.Level ℓ)) : (pattern.text M).block.RecAllowed E (pattern.inner_into levels) := by
  cases anywhere : pattern.anywhere with
  | false => exact .inr (by simp [inner_into, Pattern.into, anywhere, Level.meant])
  | true =>
    obtain ⟨apart, ways⟩ := right.anywhere anywhere
    refine .inl (Branching.Text.large E apart (fun case place => Level.meant_low ((right.below _ (List.getElem_mem case.isLt) place place.isLt).resolve_right (by simp [apart])) _) ?_)
    rcases ways with never | empty | ⟨bare, shape, one⟩
    · refine .inl fun ν => ?_
      exact Nat.one_le_iff_ne_zero.mpr fun zero => never _ ((Level.meant_value (l := pattern.level) (given_ := own_level pattern.names)).symm.trans zero)
    · exact .inr (.inl (by simp [empty]))
    · refine .inr (.inr (decide_eq_true ⟨by simp [one], fun case => ?_, apart, bare⟩))
      have none_ : ∀ one ∈ pattern.cases, one.holds = 0 := by intro other among; rw [one, List.mem_singleton] at among; exact among ▸ (right.single bare _ one).1
      exact none_ _ (List.getElem_mem case.isLt)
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
/-- What the rest of the world says of it: no other word is about its constants, nothing takes each proof of it for one case, and it is not the counts' type. -/
structure Alone (pattern : Pattern) (world : World) : Prop where
  blocks : ∀ id ∈ pattern.ids, id ≠ pattern.type → world.block id = none
  shortcut : ∀ id ∈ pattern.ids, ∀ kind, ¬ world.shortcut id kind
  text : ∀ id ∈ pattern.ids, world.text ≠ some (.constant id [])
  proofs : ∀ other declared facts, world.declared other = some declared → declared.kind = .recursor facts → facts.k = true → facts.of ∉ pattern.ids
  counts : ∀ counting, world.counting = some counting → ∀ id ∈ pattern.ids, counting.number ≠ .constant id []
theorem type_among : pattern.type ∈ pattern.ids := List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩
theorem case_among (case : Fin pattern.cases.length) : pattern.cases[case].id ∈ pattern.ids := List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.getElem_mem case.isLt, rfl⟩)), rfl⟩
theorem recursor_among : pattern.recursor ∈ pattern.ids := List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩
theorem Declared.type_is (declared : pattern.Declared world) : world.declared pattern.type = some ⟨pattern.names, pattern.header, .postulate⟩ := declared.each _ List.mem_cons_self
theorem Declared.case_is (declared : pattern.Declared world) (case : Fin pattern.cases.length) : world.declared pattern.cases[case].id = some ⟨pattern.names, pattern.case_type pattern.cases[case], .case pattern.type (pattern.cases[case].size)⟩ :=
  declared.each (_, _, none) (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.getElem_mem case.isLt, rfl⟩)))
theorem Declared.recursor_is (declared : pattern.Declared world) : world.declared pattern.recursor = some ⟨pattern.levels, pattern.recursor_type, .recursor pattern.facts⟩ := declared.each (_, _, none) (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
theorem Declared.kinds (declared : pattern.Declared world) {id : Int} (among : id ∈ pattern.ids) (known : Kernel.Declared) (is : world.declared id = some known) : known.kind = .postulate ∨ (∃ of fields, known.kind = .case of fields) ∨ id = pattern.recursor ∧ known.kind = .recursor pattern.facts := by
  obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
  cases (declared.each _ inside).symm.trans is
  simp only [added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at inside
  rcases inside with (rfl | ⟨_, _, rfl⟩) | rfl
  · exact .inl rfl
  · exact .inr (.inl ⟨_, _, rfl⟩)
  · exact .inr (.inr ⟨rfl, rfl⟩)
theorem Right.type_apart (right : pattern.Right) : pattern.recursor ≠ pattern.type ∧ ∀ case : Fin pattern.cases.length, pattern.cases[case].id ≠ pattern.type := by
  have := right.apart
  simp only [ids, added, List.map_cons, List.map_append, List.map_map, List.cons_append, List.nodup_cons, List.mem_append, List.map_nil, List.mem_singleton] at this
  exact ⟨fun same => this.1 (.inr same.symm), fun case same => this.1 (.inl (List.mem_map.mpr ⟨_, List.getElem_mem case.isLt, same⟩))⟩
variable {M : Meanings ζ} {η : Head ζ (.inductive pattern.template.sig)}
/-- What a constant is where it has a type: one given as many levels as it has. -/
theorem reads_long {id : Int} {count : Nat} {what : {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0} (reads : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = if levels.length = count then what levels else untyped) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ (M.constant id levels).wkClosed : A) :
    levels.length = count ∧ M.constant id levels = what levels := by
  have long : levels.length = count := by by_contra short; rw [reads, ite_eq_right short, Links.untyped_closed] at typed; exact untyped_is sane good typed
  exact ⟨long, by rw [reads, ite_eq_left long]⟩

variable (at_ : (E.get η).block = (pattern.text M).block) (sane : E ⊢ ok) (right : pattern.Right) (said : pattern.Spoken M) (declared : pattern.Declared world) (alone : pattern.Alone world) (read : pattern.Read M η)
include at_ sane read
/-- The type given what makes it a type is given all its parameters and indices, and these fit. -/
theorem type_given (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {arguments : List (Expr ζ ℓ n)} {l : Metalean.Level ℓ} (typed : E[Γ] ⊢ M.call pattern.type levels arguments : .sort l) :
    levels.length = pattern.names.length ∧ arguments.length = pattern.params + pattern.indices ∧ (∃ is, M.call pattern.type levels arguments = Branching.called (pattern.text M) η (by_place _ levels) (listed arguments) is ∧ E[Γ] ⊢ Fin.append (listed arguments) is ⊣ (pattern.text M).all{by_place pattern.template.levels levels}) ∧ l = pattern.level.meant (by_name pattern.names levels) := by
  obtain ⟨_, head⟩ := appList_head typed
  obtain ⟨long, is⟩ := reads_long read.type sane good head
  have function_ := closed_anywhere (Γ := Γ) (Branching.type_typed (levels := by_place pattern.template.levels levels) at_ (Branching.Text.stood at_ sane))
  rw [Meanings.call, is] at typed ⊢
  obtain ⟨all, listed_, fit, type⟩ := closed_given sane good function_ (fun _ _ => Chain.sort_no_function sane good) (fun _ _ _ _ => Chain.sort_no_function sane good) typed
  have split : (listed arguments : Subst ζ ℓ (0 + pattern.params + pattern.indices) n) = Fin.append (listed arguments) fun i => listed arguments (i.natAdd (0 + pattern.params)) := (Fin.append_castAdd_natAdd (f := listed arguments)).symm
  rw [split] at listed_ fit
  refine ⟨long, all.trans (congrArg (· + _) (Nat.zero_add _)), ⟨_, listed_, fit⟩, ?_⟩
  have := (typed.uniqTy sane good type).sort_inj sane good
  refine this.trans ((Level.meant_given (level := pattern.level) (given_ := own_level pattern.names) (levels := by_place pattern.names.length levels)).trans ?_)
  exact congrArg (Level.meant · pattern.level) (funext fun _ => own_level_is long)
include right said declared alone in
theorem case_stands (fielded : pattern.Fielded M) (case : Fin pattern.cases.length) : Stands ℓ E M world pattern.cases[case].id :=
  have apart := right.type_apart.2 case
  stands_where (facts := pattern.facts) (declared.kinds (case_among case)) (alone.shortcut _ (case_among case)) (alone.text _ (case_among case))
    (fun _ known _ _ good _ _ typed => by cases (declared.case_is case).symm.trans known; exact (reads_long (read.case_ case) sane good typed).1)
    (fun _ known levels long => by
      cases (declared.case_is case).symm.trans known
      rw [case_type_read said read right.distinct case long, read.case_, ite_eq_left long]
      exact Branching.case_word_typed at_ sane (Branching.Text.stood at_ sane) case)
    (fun _ known kind => by cases (declared.case_is case).symm.trans known; cases kind)
    (fun _ _ _ known kind k of => absurd (of ▸ case_among case) (alone.proofs _ _ _ known kind k))
    (fun _ known is => absurd is (alone.counts _ known _ (case_among case)))
    (fun _ known => by rw [World.single, alone.blocks _ (case_among case) apart] at known; cases known)
    (fielded.part _ (case_among case))
include right said declared alone in
theorem recursor_stands (fielded : pattern.Fielded M) : Stands ℓ E M world pattern.recursor :=
  stands_where (facts := pattern.facts) (declared.kinds recursor_among) (alone.shortcut _ recursor_among) (alone.text _ recursor_among)
    (fun _ known _ _ good _ _ typed => by cases declared.recursor_is.symm.trans known; exact (reads_long read.recursor sane good typed).1)
    (fun _ known levels long => by
      cases declared.recursor_is.symm.trans known
      rw [recursor_type_read said read, read.recursor, ite_eq_left long]
      exact Branching.recursor_typed at_ sane (Branching.Text.stood at_ sane) (allowed right levels))
    (fun _ known _ _ n Γ good levels others before parameters fields place case rule A long case_is count rule_is typed => by
      cases declared.recursor_is.symm.trans known
      simp only [facts] at long case_is count rule_is ⊢
      rw [List.getElem?_map] at case_is count
      rw [List.getElem?_mapIdx] at rule_is
      obtain ⟨shape, at_place, rfl⟩ := Option.map_eq_some_iff.mp case_is
      rw [at_place] at count rule_is
      cases Option.some.inj rule_is
      obtain ⟨low, rfl⟩ := List.getElem?_eq_some_iff.mp at_place
      let case : Fin pattern.cases.length := ⟨place, low⟩
      obtain ⟨early, spots, rfl, early_long, spots_long⟩ : ∃ early spots, before = early ++ spots ∧ early.length = pattern.shared ∧ spots.length = pattern.indices := ⟨before.take pattern.shared, before.drop pattern.shared, (List.take_append_drop _ _).symm, by rw [List.length_take]; omega, by rw [List.length_drop]; omega⟩
      rw [List.take_left' early_long]
      obtain ⟨_, head⟩ := appList_head typed
      obtain ⟨_, recursor_⟩ := reads_long read.recursor sane good head
      obtain ⟨_, major⟩ := appList_each typed (M.call pattern.cases[case].id others (parameters ++ fields)) (by simp [case])
      obtain ⟨_, case_⟩ := reads_long (read.case_ case) sane good (appList_head major).choose_spec
      have rule_ := rule_read said read case (levels := levels)
      change E[Γ] ⊢ M.call pattern.recursor levels (early ++ spots ++ [M.call pattern.cases[case].id others (parameters ++ fields)]) : A at typed
      change E[Γ] ⊢ M.call pattern.recursor levels (early ++ spots ++ [M.call pattern.cases[case].id others (parameters ++ fields)]) ≡ ((pattern.rule case pattern.cases[case]).means M (by_name pattern.levels levels) fun _ => (.prop : Expr ζ ℓ 0)).wkClosed.appList (early ++ fields) : A
      rw [rule_]
      rw [Meanings.call, Meanings.call, recursor_, case_] at typed ⊢
      exact Branching.recursor_given (t := pattern.template) at_ sane (Branching.Text.stood at_ sane) good (allowed right levels) (early_long.trans (by simp only [shared]; omega)) spots_long (Option.some.inj count).symm typed)
    (fun _ _ _ known kind k of => absurd (of ▸ recursor_among) (alone.proofs _ _ _ known kind k))
    (fun _ known is => absurd is (alone.counts _ known _ recursor_among))
    (fun _ known => by rw [World.single, alone.blocks _ recursor_among right.type_apart.1] at known; cases known)
    (fielded.part _ recursor_among)

/-! ### A type of one case -/

omit at_ sane read in
include declared in
theorem single_is {single : Single} (known : world.single pattern.type = some single) : pattern.indices = 0 ∧ ∃ case : Fin pattern.cases.length, pattern.cases = [pattern.cases[case]] ∧ single = ⟨pattern.params, pattern.cases[case].id, pattern.cases[case].size, pattern.names, pattern.case_type pattern.cases[case], pattern.plain⟩ := by
  obtain ⟨bare, shape, one, rfl⟩ : pattern.indices = 0 ∧ ∃ shape, pattern.cases = [shape] ∧ single = ⟨pattern.params, shape.id, shape.size, pattern.names, pattern.case_type shape, pattern.plain⟩ := by
    rw [World.single, declared.block, Option.bind_some, Block.single, block] at known
    simp only [List.find?_cons, decide_true] at known
    rcases bare : pattern.indices with _ | _ <;> rw [bare] at known <;> rcases is : pattern.cases with _ | ⟨shape, _ | ⟨_, _⟩⟩ <;> rw [is] at known <;> cases known
    exact ⟨rfl, shape, rfl, rfl⟩
  have is : pattern.cases[0]'(by simp [one]) = shape := by simp [one]
  exact ⟨bare, ⟨0, by simp [one]⟩, by rw [Fin.getElem_fin, is]; exact one, by rw [Fin.getElem_fin, is]⟩
omit at_ sane read in
theorem lone_of (right : pattern.Right) (bare : pattern.indices = 0) {case : Fin pattern.cases.length} (one : pattern.cases = [pattern.cases[case]]) : pattern.cases[case].holds = 0 ∧ (pattern.above = false → pattern.template.lone = true) := by
  have holds := (right.single bare _ one).1
  refine ⟨holds, fun above => decide_eq_true ⟨by change pattern.cases.length = 1; rw [one]; rfl, fun other => ?_, above, bare⟩⟩
  have : ∀ shape ∈ pattern.cases, shape.holds = 0 := by intro other among; rw [one, List.mem_singleton] at among; exact among ▸ holds
  exact this _ (List.getElem_mem other.isLt)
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
/-- Where a case holds no value of the type, each it holds stands at the place its number says, and its type is as it was given. -/
theorem Shape.whole {shape : Shape} (none_ : shape.holds = 0) : shape.places false = List.range shape.size := by
  refine List.filter_eq_self.mpr fun place low => beq_iff_eq.mpr ?_
  have low := List.mem_range.mp low
  cases is : shape.turns[place] with
  | false => exact List.getElem?_eq_some_iff.mpr ⟨low, is⟩
  | true => exact absurd (Shape.places_are.mpr (List.getElem?_eq_some_iff.mpr ⟨low, is⟩)) (by rw [List.length_eq_zero_iff.mp none_]; exact List.not_mem_nil)
theorem Shape.all_fields {shape : Shape} (none_ : shape.holds = 0) : shape.fields = shape.size := by rw [Shape.fields, Shape.whole none_, List.length_range]
theorem Shape.whole_at {shape : Shape} (none_ : shape.holds = 0) {place : Nat} (low : place < shape.fields) : (shape.places false)[place] = place := by simp only [Shape.whole none_, List.getElem_range]
theorem gathered_same {function : Bool} {types types' : Nat → Term} {body : Term} {count : Nat} (same : ∀ place, place < count → types place = types' place) : Term.gathered function count types body = Term.gathered function count types' body := by
  have general : ∀ places : List Nat, (∀ place ∈ places, place < count) → places.foldr (fun place body => (if function then Term.lambda else Term.pi) (types place) body) body = places.foldr (fun place body => (if function then Term.lambda else Term.pi) (types' place) body) body := fun places => by
    induction places with
    | nil => exact fun _ => rfl
    | cons place rest ih => exact fun low => by rw [List.foldr_cons, List.foldr_cons, same _ (low _ List.mem_cons_self), ih fun other is => low _ (List.mem_cons_of_mem _ is)]
  exact general _ fun _ is => List.mem_range.mp is
theorem listed_append {one other : List (Expr ζ ℓ n)} {count more : Nat} (long : one.length = count) : (listed (one ++ other) : Subst ζ ℓ (count + more) n) = Fin.append (listed one) (listed other) := funext fun place => by
  subst long
  induction place using Fin.addCases with
  | left place => rw [Fin.append_left]; exact congrArg (·.getD .prop) (List.getElem?_append_left place.isLt)
  | right place => rw [Fin.append_right]; exact congrArg (·.getD .prop) ((List.getElem?_append_right (Nat.le_add_right _ _)).trans (congrArg (other[·]?) (Nat.add_sub_cancel_left _ _)))
namespace Pattern
variable {pattern : Pattern} {M : Meanings ζ} {η : Head ζ (.inductive pattern.template.sig)}
/-- The type a field has, given the parameters and those before it, is what it says, these read so. -/
theorem lies_is (said : pattern.Spoken M) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) (case : Fin pattern.cases.length) (field : Fin pattern.cases[case].fields) {ps : Subst ζ ℓ (0 + pattern.params) n} {xs : Subst ζ ℓ pattern.cases[case].fields n} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n}
    (early : ∀ one : Fin field.val, bound (field - 1 - one) = xs (one.castLE field.isLt.le)) (late : ∀ p : Fin pattern.params, bound (field + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) :
    Branching.Text.lies (t := pattern.template) (pattern.text M) (by_place pattern.template.levels levels) ps (case := case) xs field = (pattern.cases[case].field field).meant M (by_name pattern.names levels) free bound :=
  (told_given (said.known_field case field) long (fun _ _ => rfl) early late).symm
/-- The type of a case that holds no value of the type. -/
theorem lone_case_type (bare : pattern.indices = 0) {shape : Shape} (none_ : shape.holds = 0) : pattern.case_type shape = .gathered false pattern.params pattern.param (.gathered false shape.fields shape.field (pattern.at_type shape.fields [])) := by
  rw [case_type, ← Shape.all_fields none_, targets, bare]
  refine congrArg _ (gathered_same fun place low => ?_)
  have at_ : (shape.places false)[(⟨place, low⟩ : Fin shape.fields)] = place := Shape.whole_at none_ low
  have before_ : shape.before false place = place := by have := Shape.before_at (shape := shape) (own := false) ⟨place, low⟩; rwa [at_] at this
  have lies_ := lies_field (pattern := pattern) (shape := shape) (gap := 0) ⟨place, low⟩
  rw [at_] at lies_
  rw [lies_, Shape.seen, before_]
  refine Term.renumbered_still fun index => ?_
  split
  · next inner => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_of_le_of_lt (by omega) low : place - 1 - index < (shape.places false).length), Option.getD_some, Shape.whole_at none_]; omega
  · omega
variable (at_ : (E.get η).block = (pattern.text M).block) (sane : E ⊢ ok) (right : pattern.Right) (said : pattern.Spoken M) (declared : pattern.Declared world) (alone : pattern.Alone world) (read : pattern.Read M η) (fielded : pattern.Fielded M)
include at_ sane said in
/-- Nothing is taken out of a proof of what holds a value that is no proof, where the next field is of this value. -/
theorem hidden_unfolds {n : Nat} {Γ : Ctx ζ ℓ 0 n} {case : Fin pattern.cases.length} {levels : List (Metalean.Level ℓ)} {parameters : List (Expr ζ ℓ n)} {part : Nat → Expr ζ ℓ n} {place : Nat} {T : Expr ζ ℓ n} (good : E[Γ] ⊢ ok) (long : parameters.length = pattern.params) (levels_ : levels.length = pattern.names.length) (params : E[Γ] ⊢ (listed parameters : Subst ζ ℓ (0 + pattern.params) n) ⊣ (pattern.text M).params{by_place pattern.template.levels levels})
    (hidden : pattern.cases[case].Hidden) (low : place < pattern.cases[case].fields) {body : Term} (zero : pattern.level.Same .zero)
    (unfolds : Unfolds E Γ part (pattern.level.Same .zero) 0 place ((Term.rest pattern.cases[case].fields pattern.cases[case].field body pattern.cases[case].fields).meant M (by_name pattern.names levels) (fun _ => .prop) (put 0 parameters fun _ => .prop)) T) : False := by
  obtain ⟨some_, never, next⟩ := hidden
  -- the first field is no proof
  have first : ¬ E[Γ] ⊢ (pattern.cases[case].field 0).meant M (by_name pattern.names levels) (fun _ => .prop) (put 0 parameters fun _ => .prop) : .prop := fun typed => by
    have there := Branching.lies_typed (t := pattern.template) (Branching.Text.stood at_ sane) (xs := fun _ => .prop) params (case := case) ⟨0, some_⟩ fun before less => absurd less (Nat.not_lt_zero _)
    rw [lies_is said levels_ case ⟨0, some_⟩ (free := fun _ => .prop) (bound := put 0 parameters fun _ => .prop) nofun fun p => by have := after_params (part := part) long 0 p; simpa [after] using this] at there
    have zero_ := (there.uniqTy sane good typed).sort_inj sane good
    refine never (fun name => (by_name pattern.names levels name).eval fun _ => 0) ?_
    rw [← Level.meant_value]
    have named : ((pattern.cases[case].rank 0).meant (own_level pattern.names)){by_place pattern.names.length levels} = (pattern.cases[case].rank 0).meant (by_name pattern.names levels) := Level.meant_given.trans (congrArg (Level.meant · _) (funext fun _ => own_level_is levels_))
    rw [← named]; exact (congrArg (Metalean.Level.eval fun _ => 0) zero_).trans rfl
  obtain ⟨more, count⟩ : ∃ more, pattern.cases[case].fields = more + 1 := ⟨pattern.cases[case].fields - 1, by omega⟩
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
include at_ sane right said read declared fielded
/-- A type of one case stands with its fields: each is what the case was given, has the type the case gives it, and all of them make up a value. -/
theorem single_stands (zeroed : world.Zeroed) {single : Single} (known : world.single pattern.type = some single) : single.Stands ℓ E M world pattern.type pattern.level := by
  obtain ⟨bare, case, one, rfl⟩ := single_is declared known
  obtain ⟨holds, lone⟩ := lone_of right bare one
  have spoken := Branching.Text.stood at_ sane
  have given_ := fun {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {arguments : List (Expr ζ ℓ n)} {l : Metalean.Level ℓ} => type_given (Γ := Γ) at_ sane read good (levels := levels) (arguments := arguments) (l := l)
  have total := Shape.all_fields holds
  -- it has no indices, so whatever they are they are the same
  have nowhere : ∀ {ℓ n : Nat} {is is' : Subst ζ ℓ pattern.indices n}, is = is' := fun {_ _ _ _} => funext fun i => absurd i.isLt (by omega)
  have whole_ : ∀ {ℓ n : Nat} {parameters : List (Expr ζ ℓ n)} {is : Subst ζ ℓ pattern.indices n}, (listed parameters : Subst ζ ℓ (0 + pattern.params + pattern.indices) n) = Fin.append (listed parameters) is := fun {_ _ parameters _} => (Fin.append_castAdd_natAdd (f := listed parameters)).symm.trans (congrArg _ nowhere)
  -- a case given as many as it takes, where that has a type
  have cased_ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {parameters fields : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (long : parameters.length = pattern.params) (count : fields.length = pattern.cases[case].size) (typed : E[Γ] ⊢ M.call pattern.cases[case].id levels (parameters ++ fields) : A) :
      E[Γ] ⊢ M.call pattern.cases[case].id levels (parameters ++ fields) ≡ Branching.made η (by_place _ levels) (listed parameters) case (listed fields) : M.call pattern.type levels parameters ∧ E[Γ] ⊢ (listed parameters : Subst ζ ℓ (0 + pattern.params) n) ⊣ (pattern.text M).params{by_place pattern.template.levels levels} ∧
        Branching.Fits (t := pattern.template) E Γ (pattern.text M) (Branching.kind η (by_place _ levels) (listed parameters)) (by_place _ levels) (listed parameters) case (listed fields) (listed fields) := by
    obtain ⟨_, head⟩ := appList_head typed
    obtain ⟨levels_, is⟩ := reads_long (read.case_ case) sane good head
    have type_ : M.constant pattern.type levels = Branching.type_word (pattern.text M) η (by_place _ levels) := by rw [read.type, ite_eq_left levels_]
    have function_ := closed_anywhere (Γ := Γ) (Branching.case_word_typed (levels := by_place pattern.template.levels levels) at_ sane spoken case)
    have call_is : M.call pattern.cases[case].id levels (parameters ++ fields) = Branching.cased (pattern.text M) η (by_place pattern.template.levels levels) (listed parameters) case (listed fields) := by
      rw [Meanings.call, is, listed_fits (count := 0 + pattern.params + pattern.cases[case].size) (by rw [List.length_append]; omega), listed_append (by omega)]; rfl
    rw [call_is] at typed ⊢
    obtain ⟨params, fits⟩ := Branching.whole_fits.mp (closed_inverted sane good function_ typed).1
    have fits := fits.kind at_ spoken params
    have is := Branching.called_is (η := η) at_ spoken (Branching.targets_fit spoken params fits.others)
    have call_type : M.call pattern.type levels parameters = Branching.called (pattern.text M) η (by_place _ levels) (listed parameters) ((pattern.text M).targets (by_place pattern.template.levels levels) (listed parameters) case (Branching.others (t := pattern.template) (case := case) (listed fields))) := by
      rw [Meanings.call, type_, listed_fits (count := 0 + pattern.params + pattern.indices) (by omega), whole_]; rfl
    exact ⟨call_type ▸ .defeqDF is.symm (Branching.cased_is at_ sane spoken params fits), params, fits⟩
  have projection := fun apart place low {ℓ n : Nat} => fielded.type apart bare _ one place low (ℓ := ℓ) (n := n)
  -- a value of the type at these parameters
  have value_ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {parameters : List (Expr ζ ℓ n)} {e : Expr ζ ℓ n} (typed : E[Γ] ⊢ e : M.call pattern.type levels parameters) :
      levels.length = pattern.names.length ∧ ∃ is, E[Γ] ⊢ Fin.append (listed parameters) is ⊣ (pattern.text M).all{by_place pattern.template.levels levels} ∧ E[Γ] ⊢ e : Branching.kind η (by_place pattern.template.levels levels) (listed parameters) is ∧
        E[Γ] ⊢ M.call pattern.type levels parameters ≡ Branching.kind η (by_place pattern.template.levels levels) (listed parameters) is typ := by
    obtain ⟨_, lies⟩ := typed.regular
    obtain ⟨levels_, _, ⟨is, call_is, fit⟩, _⟩ := given_ good lies
    have same := Branching.called_is (η := η) at_ spoken fit
    rw [call_is] at typed ⊢
    exact ⟨levels_, is, fit, .defeqDF same typed, .ofDefEq same⟩
  exact {
    ranks := fun shortcut _ _ _ _ _ typed is => by rw [typed.level_of (world := world.computing shortcut) zeroed declared.type_is (gathered_ends (gathered_ends (level := pattern.level) rfl)) is]; exact fun _ => rfl
    proof := fun zero _ _ good levels parameters l typed => by rw [(given_ good typed).2.2.2]; exact zero.meant _
    long := fun good _ _ _ typed => (given_ good typed).2.1.trans (by rw [bare]; rfl)
    case_ := fun good levels parameters fields A long count typed => (cased_ good long count typed).1.left
    field := fun {n Γ} good levels parameters fields place value A long count is typed => by
      have count : fields.length = pattern.cases[case].size := count
      have long : parameters.length = pattern.params := long
      have low : place < pattern.cases[case].fields := by have := (List.getElem?_eq_some_iff.mp is).1; omega
      cases apart : pattern.above with
      | true => exact (untyped_is sane good (fielded.hidden apart _ _ ▸ typed)).elim
      | false =>
      have lone := lone apart
      have projection := fun place low {ℓ n : Nat} => projection apart place low (ℓ := ℓ) (n := n)
      rw [projection place low] at typed ⊢
      obtain ⟨_, of_⟩ := field_of sane good typed
      obtain ⟨made_, params, fits⟩ := cased_ good long count of_
      have first := field_same sane good (e' := Branching.made η (by_place pattern.template.levels levels) (listed parameters) case (listed fields)) (fun other => (made_.left.uniqTy sane good other).conv made_) typed
      obtain ⟨_, second⟩ := Branching.field_computes (t := pattern.template) at_ sane good lone ⟨place, low⟩ params fits
      have there : (listed fields : Subst ζ ℓ pattern.cases[case].size n) (Branching.at_field (t := pattern.template) (case := case) ⟨place, low⟩) = value := by
        change fields[(pattern.cases[case].places false)[place]]?.getD .prop = value
        rw [Shape.whole_at holds, is]; rfl
      have second := there ▸ second
      exact first.trans ((second.left.uniqTy sane good first.right).conv second)
    unfolds := fun {n Γ} good levels parameters e place T long typed unfolds => by
      obtain ⟨levels_, spot, fit, of_, _⟩ := value_ good typed
      have params := (Branching.all_are.mp fit).1
      have type_is : (pattern.case_type pattern.cases[case]).under pattern.params = Term.rest pattern.cases[case].fields pattern.cases[case].field (pattern.at_type pattern.cases[case].fields []) pattern.cases[case].fields := by
        rw [lone_case_type bare holds, under_gathered, rest_gathered]
      change Unfolds E Γ _ _ 0 place (((pattern.case_type pattern.cases[case]).under pattern.params).meant M (by_name pattern.names levels) (fun _ => .prop) (put 0 parameters fun _ => .prop)) T at unfolds
      rw [type_is] at unfolds
      obtain ⟨low, is⟩ := Unfolds.is (done := 0) (fun domain more same => by
        have read_ := at_type_read (given_ := by_name pattern.names levels) (free := fun _ => .prop) read (after_params (part := fun done => M.projection pattern.type (done + 1) e) long pattern.cases[case].fields) (is := spot) (indices := []) ⟨bare.symm, fun i => absurd i.isLt (by omega)⟩
        rw [own_levels_is right.distinct levels_] at read_
        have := (Branching.called_is (η := η) at_ spoken fit)
        have this := (congrArg (fun e => Defeq E Γ e (Branching.kind η (by_place pattern.template.levels levels) (listed parameters) spot) _) (read_.symm.trans same)).mp this
        exact Branching.kind_never sane good (.ofDefEq this.symm)) (Nat.zero_add _) unfolds
      cases apart : pattern.above with
      | true => exact (hidden_unfolds at_ sane said good long levels_ params ((right.single bare _ one).2 apart) low (right.above apart) unfolds).elim
      | false =>
      have lone := lone apart
      have projection := fun place low {ℓ n : Nat} => projection apart place low (ℓ := ℓ) (n := n)
      rw [projection place low]
      have there := Branching.field_congruent (t := pattern.template) (case := case) at_ sane lone ⟨place, low⟩ params of_
      have same : T = Branching.Text.lies (t := pattern.template) (pattern.text M) (by_place pattern.template.levels levels) (listed parameters) (case := case) (fun before => .proj before e) ⟨place, low⟩ := by
        rw [is, Nat.zero_add]
        refine (lies_is said levels_ case ⟨place, low⟩ (fun one => ?_) (after_params long place)).symm
        have less := one.isLt
        simp only at less ⊢
        rw [after_is, ite_eq_left (by omega), show place - 1 - (place - 1 - one.val) = one by omega]
        exact projection one (Nat.lt_trans less low) e
      rw [same]; exact there.left
    eta := fun plain _ _ _ good levels parameters e long typed => by
      have apart := (right.plain plain).1
      have lone := lone apart
      have projection := fun place low {ℓ n : Nat} => projection apart place low (ℓ := ℓ) (n := n)
      obtain ⟨levels_, spot, fit, of_, same⟩ := value_ good typed
      have params := (Branching.all_are.mp fit).1
      have whole := same.symm.conv (Branching.eta_cased (t := pattern.template) at_ sane good spoken lone case params of_)
      refine (congrArg (fun other => Defeq E _ e other _) ?_).mp whole
      change _ = M.call pattern.cases[case].id levels (parameters ++ (List.range pattern.cases[case].size).map _)
      rw [Meanings.call, read.case_, ite_eq_left levels_]
      have long : parameters.length = pattern.params := long
      refine (listed_fits (count := 0 + pattern.params + pattern.cases[case].size) (by rw [List.length_append, List.length_map, List.length_range]; omega)).trans (congrArg _ ((listed_append (by omega)).trans (congrArg (Fin.append _) (funext fun place => ?_)))) |>.symm
      have low : place.val < pattern.cases[case].fields := Nat.lt_of_lt_of_eq place.isLt total.symm
      rw [show place = Branching.at_field (t := pattern.template) (case := case) ⟨place, low⟩ from Fin.ext (Shape.whole_at holds low).symm, Branching.parts_field, listed]
      refine Eq.trans (b := M.projection pattern.type (place.val + 1) e) (congrArg (Option.getD · Expr.prop) (a₂ := some _) ?_) (projection place low e)
      change (List.map _ _)[(pattern.cases[case].places false)[place.val]]? = _
      rw [Shape.whole_at holds, List.getElem?_map, List.getElem?_range (show place.val < pattern.cases[case].size from place.isLt)]; rfl }
include alone in
theorem type_stands (zeroed : world.Zeroed) : Stands ℓ E M world pattern.type :=
  stands_where (facts := pattern.facts) (declared.kinds type_among) (alone.shortcut _ type_among) (alone.text _ type_among)
    (fun _ known _ _ good _ _ typed => by cases declared.type_is.symm.trans known; exact (reads_long read.type sane good typed).1)
    (fun _ known levels long => by
      cases declared.type_is.symm.trans known
      rw [header_read said long, read.type, ite_eq_left long]
      exact Branching.type_typed at_ (Branching.Text.stood at_ sane))
    (fun _ _ _ same => absurd same.symm right.type_apart.1)
    (fun _ _ _ known kind k of => absurd (of ▸ type_among) (alone.proofs _ _ _ known kind k))
    (fun _ known is => absurd is (alone.counts _ known _ type_among))
    (fun _ known => ⟨_, single_stands at_ sane right said declared read fielded zeroed known⟩)
    (fielded.part _ type_among)
include alone in
/-- Every constant it declares stands. -/
theorem all_stand (zeroed : world.Zeroed) : ∀ id ∈ pattern.ids, Stands ℓ E M world id := fun id among => by
  obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
  simp only [added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at inside
  rcases inside with (rfl | ⟨shape, inside, rfl⟩) | rfl
  · exact type_stands at_ sane right said declared alone read fielded zeroed
  · obtain ⟨place, low, rfl⟩ := List.getElem_of_mem inside
    exact case_stands at_ sane right said declared alone read fielded ⟨place, low⟩
  · exact recursor_stands at_ sane right said declared alone read fielded
end Pattern
#print axioms Pattern.all_stand
end Language.Kernel
