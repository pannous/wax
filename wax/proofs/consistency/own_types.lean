/- What an environment of MetaLean declares as types with cases stands for them (`Realised`): its own types, cases and eliminations. MetaLean takes the values of the type itself last, each with what is shown of it beside it; the premises here take them where they stand, and what is shown of them after all of them. -/
import mapped
import steady
namespace Language.Kernel
open Metalean
open scoped Metalean.Domain
open Chain (none_is function_wk)
namespace Branching
variable {t : Branching} {ζ : Sigs} {text : t.Text ζ} {E : Env ζ} {ℓ ℓ' n m : Nat} {η : Head ζ (.inductive t.sig)} {levels : Fin t.levels → Metalean.Level ℓ} {ps ps' : Subst ζ ℓ t.params n} {s : Fin t.sorts} {is is' : Subst ζ ℓ (t.indices s) n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {of one : Expr ζ ℓ n} {σ : Subst ζ ℓ n m} {case : t.Case} {held held' : Fin (t.size case) → Expr ζ ℓ n} {Γ : Ctx ζ ℓ 0 n} {minors shown : t.Case → Expr ζ ℓ n}

/-! ### MetaLean's own words -/

def args (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) : IndArgs ζ ℓ n t.sig := ⟨η, levels, ps, nofun⟩
/-- The type at these parameters and indices, a case given what it holds. -/
def own_kind (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (s : Fin t.sorts) (is : Subst ζ ℓ (t.indices s) n) : Expr ζ ℓ n := (args η levels ps).ind s is
def own_made (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : t.Case) (held : Fin (t.size case) → Expr ζ ℓ n) : Expr ζ ℓ n :=
  (args η levels ps).ctor case.1 case.2 (others held) (owns held)
def elimination (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ ℓ n) (minors : t.Case → Expr ζ ℓ n) : Eliminator ζ ℓ n t.sig :=
  ⟨args η levels ps, nofun, nofun, nofun, into, motive, fun s case => minors ⟨s, case⟩, fun s case own => choice_after (t.arms ⟨s, case⟩ own) .leaf⟩
/-- A value of the type itself among what MetaLean gives a premise, with what is shown of it. -/
def Text.lifted (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Fin t.sorts → Expr ζ ℓ n) (case : t.Case) (own : Fin (t.holds case)) : Lifting ζ ℓ (n + t.fields case) :=
  let lead : Subst ζ ℓ t.params (n + t.fields case) := fun p => (ps p).wkN _
  let vars : Subst ζ ℓ (t.fields case) (n + t.fields case) := fun field => .var (field.natAdd n)
  lifting_after (t.arms case own) (fun place => ((text.arm case own place){levels}).subst ((given lead vars (t.ahead_low case own)).liftN place)) (fun _ => .zero)
    ⟨own_kind η levels (fun p => (lead p).wkN _) (t.of case own) (text.aims levels lead vars own), .zero, .app ((((motive (t.of case own)).wkN _).wkN _).wk.apps fun i => (text.aims levels lead vars own i).wk) (.var (Fin.last _)), .prop⟩
/-- What MetaLean gives a premise: the values of other types, and then each of the type itself with what is shown of it. -/
def Text.gives (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Fin t.sorts → Expr ζ ℓ n) (case : t.Case) : Ctx ζ ℓ n (n + t.fields case + 2 * t.holds case) :=
  (Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels} : Ctx ζ ℓ n (n + t.fields case)) ++ Lifting.tele (text.lifted η levels ps motive case)
/-- All the case holds, in the order it stands, among what MetaLean gives. -/
def given_held (n : Nat) (case : t.Case) : Fin (t.size case) → Expr ζ ℓ (n + t.fields case + 2 * t.holds case) := fun place => match t.turn case place with
  | .inl field => .var ((field.natAdd n).castAdd _)
  | .inr own => .var (Fin.natAdd (n + t.fields case) (⟨2 * own.val, by omega⟩ : Fin (2 * t.holds case)))
def given_hopes (n : Nat) (case : t.Case) : Fin (t.holds case) → Expr ζ ℓ (n + t.fields case + 2 * t.holds case) := fun own => .var (Fin.natAdd (n + t.fields case) (⟨2 * own.val + 1, by omega⟩ : Fin (2 * t.holds case)))
theorem given_field (field : Fin (t.fields case)) : (given_held n case (at_field field) : Expr ζ ℓ _) = .var ((field.natAdd n).castAdd _) := by
  unfold given_held; rw [show t.turn case (at_field field) = .inl field from (t.turn case).apply_symm_apply _]
theorem given_own (own : Fin (t.holds case)) : (given_held n case (at_own own) : Expr ζ ℓ _) = .var (Fin.natAdd (n + t.fields case) (⟨2 * own.val, by omega⟩ : Fin (2 * t.holds case))) := by
  unfold given_held; rw [show t.turn case (at_own own) = .inr own from (t.turn case).apply_symm_apply _]
/-- A premise that takes what the case holds in its order and what is shown of it last, as MetaLean asks for it. -/
def turned (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Fin t.sorts → Expr ζ ℓ n) (case : t.Case) (shown : Expr ζ ℓ n) : Expr ζ ℓ n :=
  (text.gives η levels ps motive case).lam ((((shown.wkN _).wkN _).apps (given_held n case)).apps (given_hopes n case))
/-- A value taken apart, with premises that take what a case holds in its order. -/
def own_taken (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ ℓ n) (shown : t.Case → Expr ζ ℓ n) (s : Fin t.sorts) (is : Subst ζ ℓ (t.indices s) n) (of : Expr ζ ℓ n) : Expr ζ ℓ n :=
  (elimination η levels ps into motive fun case => turned text η levels ps motive case (shown case)).apply s is of
/-- Which field MetaLean takes for what stands at a place: those of other types come first. -/
def taken_at (case : t.Case) (place : Fin (t.size case)) : Nat := match t.turn case place with
  | .inl field => field
  | .inr own => t.fields case + own
/-! ### Elsewhere, at other levels and in a larger environment -/

theorem args_subst : (args η levels ps).subst σ = args η levels (ps.comp σ) := by simp only [args, IndArgs.subst]; congr 1; exact none_is
theorem own_kind_subst : (own_kind η levels ps s is).subst σ = own_kind η levels (ps.comp σ) s (is.comp σ) := by rw [own_kind, IndArgs.ind_subst, args_subst]; rfl
theorem own_made_subst : (own_made η levels ps case held).subst σ = own_made η levels (ps.comp σ) case fun place => (held place).subst σ := by rw [own_made, IndArgs.ctor_subst, args_subst]; rfl
theorem lifted_subst {own : Fin (t.holds case)} : (text.lifted η levels ps motive case own).subst (σ.liftN _) = text.lifted η levels (ps.comp σ) (fun s => (motive s).subst σ) case own := by
  have lead_ : Subst.comp (fun p => (ps p).wkN (t.fields case)) (σ.liftN _) = fun p => ((ps.comp σ) p).wkN _ := funext fun p => away
  have vars_ : Subst.comp (fun field : Fin (t.fields case) => (.var (field.natAdd n) : Expr ζ ℓ _)) (σ.liftN _) = fun field => .var (field.natAdd m) := funext fun field => Subst.liftN_var σ field
  have aims_ := aims_subst (text := text) (levels := levels) (ps := fun p => (ps p).wkN (t.fields case)) (xs := fun field => .var (field.natAdd n)) (own := own) (σ := σ.liftN _)
  rw [lead_, vars_] at aims_
  rw [Text.lifted, lifting_after_subst, Text.lifted]
  refine congrArg₂ (fun types lifting => lifting_after (t.arms case own) types _ lifting) (funext fun place => ?_) ?_
  · rw [Expr.subst_subst, Subst.liftN_comp, given_subst, lead_, vars_]
  · simp only [Lifting.subst, own_kind_subst, Expr.subst, Expr.subst_apps, Expr.wk_subst_lift, Subst.lift_last, away]
    rw [aims_, show Subst.comp (fun p => ((ps p).wkN (t.fields case)).wkN (t.arms case own)) ((σ.liftN _).liftN _) = fun p => (((ps.comp σ) p).wkN _).wkN _ from funext fun p => away.trans (congrArg (Expr.wkN · _) away)]
    exact congrArg (fun is => (⟨_, .zero, .app (Expr.apps _ is) _, .prop⟩ : Lifting ζ ℓ _)) (funext fun i => congrArg Expr.wk (congrFun aims_ i))
theorem turned_subst {one : Expr ζ ℓ n} : (turned text η levels ps motive case one).subst σ = turned text η levels (ps.comp σ) (fun s => (motive s).subst σ) case (one.subst σ) := by
  have split : ∀ {n : Nat} {ps : Subst ζ ℓ t.params n} {motive : Fin t.sorts → Expr ζ ℓ n} {body : Expr ζ ℓ (n + t.fields case + 2 * t.holds case)}, (text.gives η levels ps motive case).lam body = (Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels} : Ctx ζ ℓ n (n + t.fields case)).lam ((Lifting.tele (text.lifted η levels ps motive case)).lam body) := by
    intros; rw [Text.gives, Ctx.lam, Tele.foldr_append]
  rw [turned, turned, split, split, Ctx.lam_subst, Ctx.lam_subst, Lifting.tele_subst, Ctx.substN_substN]
  refine congrArg (fun body => Ctx.lam body _) (congrArg₂ Ctx.lam ?_ (congrArg Lifting.tele (funext fun own => lifted_subst)))
  rw [Expr.subst_apps, Expr.subst_apps, away, away]
  refine congrArg₂ (fun held hopes => Expr.apps (Expr.apps _ held) hopes) (funext (places (fun field => ?_) fun own => ?_)) (funext fun own => ?_)
  · rw [given_field, given_field]
    exact (Subst.liftN_castAdd _ _ _).trans ((congrArg (Expr.wkN · _) (Subst.liftN_var σ field)).trans (Expr.var_wkN _ _))
  · rw [given_own, given_own]; exact Subst.liftN_var _ _
  · exact Subst.liftN_var _ _
/-- What a value is taken apart with, elsewhere. -/
theorem elimination_subst {shown : t.Case → Expr ζ ℓ n} : (elimination η levels ps into motive fun case => turned text η levels ps motive case (shown case)).subst σ = elimination η levels (ps.comp σ) into (fun s => (motive s).subst σ) fun case => turned text η levels (ps.comp σ) (fun s => (motive s).subst σ) case ((shown case).subst σ) := by
  simp only [elimination, Eliminator.subst, args_subst, turned_subst]; congr 1
  any_goals exact none_is
  funext s c own
  have : ∀ {count n m : Nat} {σ : Subst ζ ℓ n m} {q : FieldElim ζ ℓ (n + count) (.leaf (t.of ⟨s, c⟩ own) : FieldSig t.sig.toIndArity)}, (choice_after count q).subst σ = choice_after count (q.subst (σ.liftN count)) := choice_after_subst
  exact this
theorem own_taken_subst : (own_taken text η levels ps into motive shown s is of).subst σ = own_taken text η levels (ps.comp σ) into (fun s => (motive s).subst σ) (fun case => (shown case).subst σ) s (is.comp σ) (of.subst σ) := by
  rw [own_taken, Eliminator.apply_subst, own_taken, elimination_subst]
section
variable (put_ : Param ℓ → Metalean.Level ℓ')
theorem args_instL : (args η levels ps){put_} = args η (fun p => (levels p){put_}) fun p => (ps p){put_} := by simp only [args, ← IndArgs.instL_eq, IndArgs.instL]; congr 1; exact Chain.none_is
theorem own_kind_instL : (own_kind η levels ps s is){put_} = own_kind η (fun p => (levels p){put_}) (fun p => (ps p){put_}) s fun i => (is i){put_} := by rw [own_kind, IndArgs.ind_instL, args_instL]; rfl
theorem own_made_instL : (own_made η levels ps case held){put_} = own_made η (fun p => (levels p){put_}) (fun p => (ps p){put_}) case fun place => (held place){put_} := by rw [own_made, IndArgs.ctor_instL, args_instL]; rfl
theorem elimination_instL : (elimination η levels ps into motive shown){put_} = elimination η (fun p => (levels p){put_}) (fun p => (ps p){put_}) (into{put_}) (fun s => (motive s){put_}) fun case => (shown case){put_} := by
  change Eliminator.instL _ _ = _
  simp only [elimination, Eliminator.instL, args_instL]; congr 1
  any_goals exact Chain.none_is
  exact funext fun s => funext fun c => funext fun own => choice_after_instL
theorem given_held_instL (place : Fin (t.size case)) : (given_held n case place : Expr ζ ℓ _){put_} = given_held n case place := by unfold given_held; split <;> rfl
theorem lifted_instL {own : Fin (t.holds case)} : (text.lifted η levels ps motive case own){put_} = text.lifted η (fun p => (levels p){put_}) (fun p => (ps p){put_}) (fun s => (motive s){put_}) case own := by
  have far : (fun p => ((ps p).wkN (t.fields case)){put_}) = fun p => ((ps p){put_}).wkN (t.fields case) := funext fun _ => Expr.wkN_instL ..
  have is := aims_instL put_ (text := text) (levels := levels) (ps := fun p => (ps p).wkN (t.fields case)) (xs := fun field => .var (field.natAdd n)) (own := own)
  rw [far] at is
  rw [Text.lifted, lifting_after_instL, Text.lifted]
  refine congrArg₂ (fun types lifting => lifting_after (t.arms case own) types _ lifting) (funext fun place => ?_) ?_
  · rw [Expr.instL_subst, Expr.instL_instL]
    refine congrArg (Expr.subst · _) ((Subst.instL_liftN ..).trans (congrArg (Subst.liftN · _) ((given_instL put_).trans ?_)))
    rw [far]; rfl
  · refine congrArg₂ (fun type predicate => (⟨type, .zero, predicate, .prop⟩ : Lifting ζ ℓ' _)) ?_ ?_
    · exact (own_kind_instL put_).trans (congrArg₂ (own_kind η _ · _ ·) (funext fun p => (Expr.wkN_instL ..).trans (congrArg (Expr.wkN · _) (congrFun far p))) is)
    · refine (congrArg (Expr.app · _) (Expr.instL_apps ..)).trans (congrArg (Expr.app · _) (congrArg₂ Expr.apps ?_ (funext fun i => ?_)))
      · exact (Expr.instL_wk ..).trans (congrArg Expr.wk ((Expr.wkN_instL ..).trans (congrArg (Expr.wkN · _) (Expr.wkN_instL ..))))
      · exact (Expr.instL_wk ..).trans (congrArg Expr.wk (congrFun is i))
theorem turned_instL : (turned text η levels ps motive case one){put_} = turned text η (fun p => (levels p){put_}) (fun p => (ps p){put_}) (fun s => (motive s){put_}) case (one{put_}) := by
  rw [turned, turned, Ctx.lam_instL, Text.gives, Ctx.instL_append]
  refine congrArg₂ Ctx.lam ?_ (congrArg₂ (· ++ ·) (by simp; rfl) ((Lifting.tele_instL put_ _).trans (congrArg Lifting.tele (funext fun _ => lifted_instL put_))))
  simp only [Expr.instL_apps, Expr.wkN_instL]
  exact congrArg₂ (fun held hopes => Expr.apps (Expr.apps _ held) hopes) (funext (given_held_instL put_)) rfl
theorem own_taken_instL : (own_taken text η levels ps into motive shown s is of){put_} = own_taken text η (fun p => (levels p){put_}) (fun p => (ps p){put_}) (into{put_}) (fun s => (motive s){put_}) (fun case => (shown case){put_}) s (fun i => (is i){put_}) (of{put_}) := by
  rw [own_taken, Eliminator.apply_instL, elimination_instL, own_taken]
  exact congrArg (fun shown => Eliminator.apply (elimination _ _ _ _ _ shown) _ _ _) (funext fun _ => turned_instL put_)
end
section
variable {ζ' : Sigs} {text' : t.Text ζ'} (within : ζ ≤ ζ')
theorem args_map : (args η levels ps).map within = args (η.map within) levels fun p => (ps p).map within := by simp only [args, IndArgs.map]; congr 1; exact Chain.none_is
theorem own_kind_map : (own_kind η levels ps s is).map within = own_kind (η.map within) levels (fun p => (ps p).map within) s fun i => (is i).map within := by rw [own_kind, IndArgs.ind_map, args_map]; rfl
theorem own_made_map : (own_made η levels ps case held).map within = own_made (η.map within) levels (fun p => (ps p).map within) case fun place => (held place).map within := by rw [own_made, IndArgs.ctor_map, args_map]; rfl
theorem elimination_map : (elimination η levels ps into motive shown).map within = elimination (η.map within) levels (fun p => (ps p).map within) into (fun s => (motive s).map within) fun case => (shown case).map within := by
  simp only [elimination, Eliminator.map, args_map]; congr 1
  any_goals exact Chain.none_is
  exact funext fun s => funext fun c => funext fun own => choice_after_map
theorem given_held_map (place : Fin (t.size case)) : (given_held n case place : Expr ζ ℓ _).map within = given_held n case place := by unfold given_held; split <;> rfl
variable {within} (same : text.Same within text')
include same
theorem lifted_map {own : Fin (t.holds case)} : (text.lifted η levels ps motive case own).map within = text'.lifted (η.map within) levels (fun p => (ps p).map within) (fun s => (motive s).map within) case own := by
  have far : (fun p => ((ps p).wkN (t.fields case)).map within) = fun p => ((ps p).map within).wkN (t.fields case) := funext fun _ => Expr.map_wkN ..
  have is := aims_map (ps := fun p => (ps p).wkN (t.fields case)) (xs := fun field => .var (field.natAdd n)) (levels := levels) (own := own) same
  rw [far] at is
  rw [Text.lifted, lifting_after_map, Text.lifted]
  refine congrArg₂ (fun types lifting => lifting_after (t.arms case own) types _ lifting) (funext fun place => ?_) ?_
  · rw [Expr.map_subst, Subst.map_liftN, Expr.map_instL, same.arm]
    refine congrArg (fun σ : Subst ζ' ℓ _ _ => Expr.subst (σ.liftN place) _) (funext fun v => ?_)
    induction v using Fin.addCases <;> simp [given]
  · refine congrArg₂ (fun type predicate => (⟨type, .zero, predicate, .prop⟩ : Lifting ζ' ℓ _)) ?_ ?_
    · exact (own_kind_map _).trans (congrArg₂ (own_kind (η.map within) levels · _ ·) (funext fun p => (Expr.map_wkN ..).trans (congrArg (Expr.wkN · _) (congrFun far p))) is)
    · refine congrArg (Expr.app · _) ((Expr.map_apps ..).trans (congrArg₂ Expr.apps ?_ (funext fun i => ?_)))
      · exact (Expr.map_wk ..).trans (congrArg Expr.wk ((Expr.map_wkN ..).trans (congrArg (Expr.wkN · _) (Expr.map_wkN ..))))
      · exact (Expr.map_wk ..).trans (congrArg Expr.wk (congrFun is i))
theorem turned_map : (turned text η levels ps motive case one).map within = turned text' (η.map within) levels (fun p => (ps p).map within) (fun s => (motive s).map within) case (one.map within) := by
  have fields : (text.fields case _ (Nat.le_refl _)).map within = text'.fields case _ (Nat.le_refl _) := by simp [Text.fields, same.field]
  simp only [turned, Text.gives, ← fields, Ctx.map_lam, Ctx.map_append, Ctx.map_substN, Ctx.map_instL, Lifting.tele_map, lifted_map same, Expr.map_apps, Expr.map_wkN, given_held_map]; rfl
theorem own_taken_map : (own_taken text η levels ps into motive shown s is of).map within = own_taken text' (η.map within) levels (fun p => (ps p).map within) into (fun s => (motive s).map within) (fun case => (shown case).map within) s (fun i => (is i).map within) (of.map within) := by
  rw [own_taken, Eliminator.apply_map, elimination_map, own_taken]
  exact congrArg (fun shown => Eliminator.apply (elimination _ _ _ _ _ shown) _ _ _) (funext fun _ => turned_map same)
end
open Text in
/-- What an environment declares as these types stands for them. -/
def itself (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) : Realised t ζ where
  kindIn within := own_kind (η.map within)
  madeIn within := own_made (η.map within)
  takenIn within := own_taken (text.map within) (η.map within)
  place := taken_at
  kind_given := own_kind_subst
  made_given := own_made_subst
  taken_given := own_taken_subst
  kind_levels := own_kind_instL
  made_levels := own_made_instL
  taken_levels := own_taken_instL
  kind_within more := own_kind_map more
  made_within more := own_made_map more
  taken_within more := own_taken_map ⟨by simp [Text.map], fun _ => by simp [Text.map], fun _ _ => by simp [Text.map], fun _ _ _ => by simp [Text.map], fun _ _ _ => by simp [Text.map], fun _ _ => by simp [Text.map]⟩
theorem own_taken_is : taken (itself text η) levels ps into motive shown s is of = own_taken text η levels ps into motive shown s is of := by
  change own_taken (text.map le_rfl) η levels ps into motive shown s is of = _
  rw [Text.map_refl]

/-! ### What an environment that declares them says of these -/

theorem params_are (at_ : (E.get η).block = text.block) : (∀ p, E[Γ] ⊢ ps p ≡ ps' p : (E.get η).block.paramType levels ps p) ↔ E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels} := by
  rw [at_]; exact (Inductive.forall_paramSubst text.block levels (Defeq E Γ)).symm
theorem args_same (at_ : (E.get η).block = text.block) (same : E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels}) : E[Γ] ⊢ (args η levels ps) ≡ (args η levels ps') args := ⟨rfl, rfl, (params_are at_).mpr same, fun i => i.elim0⟩
theorem kind_same (at_ : (E.get η).block = text.block) (same : E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps' is' ⊣ (text.all s){levels}) : E[Γ] ⊢ kind (itself text η) levels ps s is ≡ kind (itself text η) levels ps' s is' : .sort t.level{levels} := by
  obtain ⟨params, spots⟩ := all_are.mp same
  have := Defeq.indDF (E := E) (Γ := Γ) (a₁ := args η levels ps) (a₂ := args η levels ps') (s := s) (is₁ := is) (is₂ := is') rfl rfl ((params_are at_).mpr params) (fun i => i.elim0) (by rw [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl, at_]; exact spots)
  rwa [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl, at_] at this
theorem lies_is (at_ : (E.get η).block = text.block) (xs : Subst ζ ℓ (t.fields case) n) (field : Fin (t.fields case)) : ((E.get η).block.ctors case.1 case.2).ordinaryFieldExpr levels ps xs field = text.lies levels ps xs field := by rw [at_]; rfl
theorem owned_is (at_ : (E.get η).block = text.block) {fds : Subst ζ ℓ (t.fields case) n} {own : Fin (t.holds case)} : ((E.get η).block.ctors case.1 case.2).positiveFieldExpr (args η levels ps) fds own = text.branch (kinds (itself text η) levels) levels ps fds own := by
  rw [at_]
  change (PosField.subst (Fin.append ps fds) ((field_after _ _ _ (.leaf _)){levels})).type (args η levels ps) = _
  rw [field_after_instL, field_after_subst, field_after_type, Text.branch, arms_are]
  refine congrArg₂ Ctx.pi ?_ (congrArg Ctx.ofEntries (funext fun place => front_seen))
  change ((args η levels ps).subst (Subst.wkN _)).ind _ _ = _
  rw [args_subst]
  exact congrArg₂ (kind (itself text η) levels · _ ·) (funext fun p => (Expr.wkN_eq_subst _ _).symm) (funext fun i => front_seen)
theorem target_is (at_ : (E.get η).block = text.block) {fds : Subst ζ ℓ (t.fields case) n} : ((E.get η).block.ctors case.1 case.2).targetIndex levels ps fds = text.targets levels ps case fds := by rw [at_]; rfl
theorem made_same (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (same : E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels}) (each : Fits E Γ text (kinds (itself text η) levels) levels ps case held held') :
    E[Γ] ⊢ made (itself text η) levels ps case held ≡ made (itself text η) levels ps' case held' : kind (itself text η) levels ps case.1 (text.targets levels ps case (others held)) := by
  have := Defeq.ctor_congr (s := case.1) (c := case.2) (posFds₁ := owns held) (posFds₂ := owns held') sane (.id good) (args_same (η := η) at_ same) (fds₁ := others held) (fds₂ := others held') (fun f => by
    rw [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl]; exact (lies_is at_ _ f).symm ▸ each.others f) (fun i => by
    rw [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl, owned_is at_]; exact each.owns i)
  rwa [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl, target_is at_] at this
/-- What a case is given, where the whole has a type, is what it holds. -/
theorem made_inverted (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ made (itself text η) levels ps case held : A) : E[Γ] ⊢ ps ⊣ text.params{levels} ∧ Fits E Γ text (kinds (itself text η) levels) levels ps case held held := by
  obtain ⟨params, _, fields, positive⟩ := Defeq.ctor_typed sane good typed
  exact ⟨(params_are at_).mp params, fun f => lies_is at_ _ f ▸ fields f, fun i => owned_is at_ ▸ positive i⟩
/-- These are its types and cases there. -/
theorem itself_made (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) : (itself text η).Made E text where
  kind_same := kind_same at_
  made_same := made_same at_ sane
  made_inverted good typed := made_inverted at_ sane good typed
  kind_inj {ℓ n _ levels _ ps _ _ _ _} good same := by
    obtain ⟨rfl, params, _, spots⟩ := same.ind_inj sane good
    refine ⟨rfl, all_are.mpr ⟨(params_are at_).mp params, ?_⟩⟩
    rw [show (args (η.map (Preorder.le_refl ζ)) levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl, at_] at spots; exact spots
  kind_never good same := by
    have e := congrArg unpack (typeValue_eq sane good same)
    simp [value, kind, itself, own_kind, IndArgs.ind, eval_eq _ _ (.ind ..), eval_pi, pi, evaluate, inductiveCode] at e
theorem tele_alike {k : Nat} {one other : Fin k → Lifting ζ ℓ n} (same : ∀ j, (one j).type = (other j).type ∧ (one j).predicate = (other j).predicate) : Lifting.tele one = Lifting.tele other := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Lifting.tele]; rw [ih fun j => same j.castSucc]; simp only [Lifting.subst, same]
theorem field_is (at_ : (E.get η).block = text.block) : Eliminator.field E (elimination η levels ps into motive minors) case.1 case.2 = fun own =>
    let lead : Subst ζ ℓ t.params (n + t.fields case) := fun p => (ps p).wkN _
    let vars : Subst ζ ℓ (t.fields case) (n + t.fields case) := fun field => .var (field.natAdd n)
    lifting_after (t.arms case own) (fun place => ((text.arm case own place){levels}).subst ((given lead vars (t.ahead_low case own)).liftN place)) (fun place => (text.arm_rank case own place){levels})
      (.ofEliminator (((elimination η levels ps into motive minors).subst (Subst.wkN _)).subst (Subst.wkN _)) (t.of case own) (text.aims levels lead vars own)) := by
  funext own
  rw [Eliminator.field, IndArgs.posField, show (elimination η levels ps into motive minors).args.head = η from rfl, at_]
  change PosField.interpret E _ (PosField.subst (ps.liftN (t.fields case)) ((field_after (t.arms case own) _ _ (.leaf _)){levels})) (choice_after (t.arms case own) .leaf) = _
  rw [field_after_instL, field_after_subst, interpret_after, liftN_append]
  refine congrArg₂ (fun types lifting => lifting_after (t.arms case own) types _ lifting) (funext fun place => front_seen) ?_
  exact congrArg (Lifting.ofEliminator _ _) (funext fun i => front_seen)
theorem gives_is (at_ : (E.get η).block = text.block) : (elimination η levels ps into motive minors).caseTele E case.1 case.2 = text.gives η levels ps motive case := by
  rw [Eliminator.caseTele, field_is at_, Text.gives]
  refine congrArg₂ (fun Δ Ξ => Tele.append Δ Ξ) ?_ (tele_alike fun own => lifting_after_alike ⟨?_, ?_⟩)
  · rw [show (elimination η levels ps into motive minors).args.head = η from rfl, at_]; rfl
  · change (((args η levels ps).subst (Subst.wkN _)).subst (Subst.wkN _)).ind _ _ = _
    rw [args_subst, args_subst]; exact congrArg (kind (itself text η) levels · _ _) (funext fun p => ((Expr.wkN_eq_subst _ _).trans (congrArg (Expr.subst _) (Expr.wkN_eq_subst _ _))).symm)
  · simp only [Lifting.ofEliminator, elimination, Eliminator.subst, Inductive.motiveResult]; exact congrArg (fun motive : Expr ζ ℓ _ => Expr.app (motive.wk.apps _) _) ((Expr.wkN_eq_subst _ _).trans (congrArg (Expr.subst _) (Expr.wkN_eq_subst _ _))).symm
/-- What is to be shown of the case, there. -/
theorem goal_is (at_ : (E.get η).block = text.block) : (elimination η levels ps into motive minors).caseType E case.1 case.2 = text.due levels (fun p => ((ps p).wkN _).wkN _) (fun s => ((motive s).wkN _).wkN _) case (given_held n case) (made (itself text η) levels (fun p => ((ps p).wkN _).wkN _) case (given_held n case)) := by
  have ps_ : ps.comp ((Subst.wkN (t.fields case)).comp (Subst.wkN (2 * t.holds case))) = fun p => ((ps p).wkN _).wkN _ := funext fun p => wkN_twice
  have others_ : (CtorSig.caseOrdinary (n := n) ⟨t.fields case, t.holds case⟩ : Fin (t.fields case) → Expr ζ ℓ _) = others (given_held n case) := (funext given_field).symm
  have owns_ : (CtorSig.casePositive (n := n) ⟨t.fields case, t.holds case⟩ : Fin (t.holds case) → Expr ζ ℓ _) = owns (given_held n case) := (funext given_own).symm
  simp only [Eliminator.caseType, Eliminator.iotaType, Inductive.motiveResult, elimination, Eliminator.targetIndices]
  rw [args_subst, wkN_twice, Text.due, made]
  change Expr.app (Expr.apps _ (((E.get η).block.ctors case.1 case.2).targetIndex levels (ps.comp _) (CtorSig.caseOrdinary ⟨t.fields case, t.holds case⟩))) ((args η levels _).ctor case.1 case.2 (CtorSig.caseOrdinary ⟨t.fields case, t.holds case⟩) (CtorSig.casePositive ⟨t.fields case, t.holds case⟩)) = _
  rw [target_is at_, ps_, others_, owns_]; rfl
theorem motive_is (at_ : (E.get η).block = text.block) {s} : (elimination η levels ps into motive minors).motiveType s E = text.claims levels ps into s (kind (itself text η) levels) := by
  rw [Eliminator.motiveType, show (elimination η levels ps into motive minors).args.head = η from rfl, at_]
  change Ctx.pi (Expr.forallE (((args η levels ps).subst (Subst.wkN _)).ind s _) _) _ = _
  rw [args_subst]
  exact congrArg (Ctx.pi · _) (congrArg (fun ps => Expr.forallE (kind (itself text η) levels ps s _) _) (funext fun p => (Expr.wkN_eq_subst _ _).symm))
theorem choices_same (at_ : (E.get η).block = text.block) (s c j) :
    E[Γ ++ ((E.get (elimination η levels ps into motive minors).args.head).block.ctors s c).ordinaryFieldTele (elimination η levels ps into motive minors).args.levels (elimination η levels ps into motive minors).args.params] ⊢
      [(elimination η levels ps into motive minors).subst (Subst.wkN _); (elimination η levels ps into motive minors).args.posField E s c j] (elimination η levels ps into motive minors).choices s c j ≡
      [(elimination η levels ps into motive minors).subst (Subst.wkN _); (elimination η levels ps into motive minors).args.posField E s c j] (elimination η levels ps into motive minors).choices s c j := by
  rw [IndArgs.posField, show (elimination η levels ps into motive minors).args.head = η from rfl, at_]
  change ChoiceEq E _ _ _ (PosField.subst (ps.liftN (t.fields ⟨s, c⟩)) ((field_after (t.arms ⟨s, c⟩ j) _ _ (.leaf _)){levels})) (PosField.subst (ps.liftN (t.fields ⟨s, c⟩)) ((field_after (t.arms ⟨s, c⟩ j) _ _ (.leaf _)){levels})) (choice_after (t.arms ⟨s, c⟩ j) .leaf) (choice_after (t.arms ⟨s, c⟩ j) .leaf)
  rw [field_after_instL, field_after_subst]
  exact choice_after_same .leaf
theorem gives_right (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (what : ∀ s, E[Γ] ⊢ motive s : text.claims levels ps into s (kind (itself text η) levels)) (case : t.Case) : E[Γ] ⊢ (text.gives η levels ps motive case) ctx := by
  let F := elimination η levels ps into motive fun _ => .prop
  have hp := (args_same (η := η) at_ params).params
  have := InductiveWF.caseTele_congr (F₁ := F) (F₂ := F) (s := case.1) (c := case.2) (Γ := Γ) (sane.entryWF F.args.head).block rfl rfl hp fun j =>
    (Eliminator.field_congr (F₁ := F) (F₂ := F) sane good case.1 case.2 j rfl rfl hp (fun i => i.elim0) rfl (fun s => (motive_is (minors := fun _ => .prop) at_).symm ▸ what s) (choices_same at_ case.1 case.2 j)).1
  rw [gives_is at_] at this
  exact this.left
/-- What MetaLean gives a premise is what the case holds, and what is shown of its own values. -/
theorem gives_fit (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (what : ∀ s, E[Γ] ⊢ motive s : text.claims levels ps into s (kind (itself text η) levels)) (case : t.Case) :
    E[Γ ++ text.gives η levels ps motive case] ⊢ ok ∧ E[Γ ++ text.gives η levels ps motive case] ⊢ (fun p => ((ps p).wkN _).wkN _) ⊣ text.params{levels} ∧
      Fits E (Γ ++ text.gives η levels ps motive case) text (kinds (itself text η) levels) levels (fun p => ((ps p).wkN _).wkN _) case (given_held n case) (given_held n case) ∧
      ∀ own, E[Γ ++ text.gives η levels ps motive case] ⊢ given_hopes n case own : text.hoped levels (fun p => ((ps p).wkN _).wkN _) (fun s => ((motive s).wkN _).wkN _) case (given_held n case) own := by
  let F := elimination η levels ps into motive fun _ => .prop
  have good_ := (gives_right at_ sane good params what case).appendCtxWF good
  have places := Eliminator.caseFields (Γ := Γ) (F := F) (E := E) (s := case.1) (c := case.2) (motive := fun e T => E[Γ ++ F.caseTele E case.1 case.2] ⊢ e : T) (by rw [gives_is at_]; exact good_.var)
  rw [gives_is at_] at places
  obtain ⟨fields, owned⟩ := places
  have lead : (((args η levels ps).subst (Subst.wkN (t.fields case))).subst (Subst.wkN (2 * t.holds case)) : IndArgs ζ ℓ _ t.sig) = args η levels fun p => ((ps p).wkN _).wkN _ := by
    rw [args_subst, args_subst]; congr 1; funext p; exact (Expr.subst_subst ..).trans wkN_twice
  change ∀ f, E[_] ⊢ _ : ((E.get η).block.ctors case.1 case.2).ordinaryFieldExpr (((args η levels ps).subst (Subst.wkN (t.fields case))).subst (Subst.wkN (2 * t.holds case))).levels (((args η levels ps).subst (Subst.wkN (t.fields case))).subst (Subst.wkN (2 * t.holds case))).params _ f at fields
  change ∀ j, E[_] ⊢ _ : ((E.get η).block.ctors case.1 case.2).positiveFieldExpr (((args η levels ps).subst (Subst.wkN (t.fields case))).subst (Subst.wkN (2 * t.holds case))) _ j at owned
  rw [lead] at fields owned
  have others_ : others (given_held n case) = (CtorSig.caseOrdinary (n := n) ⟨t.fields case, t.holds case⟩ : Fin (t.fields case) → Expr ζ ℓ _) := funext given_field
  refine ⟨good_, ?_, ⟨fun field => ?_, fun own => ?_⟩, fun own => ?_⟩
  · rw [Text.gives, ← Tele.append_assoc]; exact fits_wkN (fits_wkN params)
  · have := fields field
    rw [lies_is at_] at this
    rw [given_field, others_]
    exact this
  · have := owned own
    rw [owned_is at_] at this
    rw [given_own, others_]; exact this
  · have there := good_.var (Fin.natAdd (n + t.fields case) (⟨2 * own.val + 1, by omega⟩ : Fin (2 * t.holds case)))
    rw [Text.gives, ← Tele.append_assoc] at there ⊢
    have type := Ctx.get_subst_append_right (Γ ++ (Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels} : Ctx ζ ℓ n (n + t.fields case))) (Lifting.tele (text.lifted η levels ps motive case)) (fun v => .var (v.castAdd _)) (fun f => .var (f.natAdd _)) ⟨2 * own.val + 1, by omega⟩
    rw [show Fin.append (fun v : Fin (n + t.fields case) => (.var (v.castAdd (2 * t.holds case)) : Expr ζ ℓ _)) (fun f => .var (f.natAdd _)) = Expr.var from Fin.append_castAdd_natAdd (f := Expr.var), (Lifting.tele_proj _ own).2] at type
    refine (congrArg (Defeq E _ _ _) ?_).mp there
    refine (Expr.subst_id _).symm.trans (type.trans ?_)
    -- where its type is read, what is shown of it is seen from past all given before
    let past : Subst ζ ℓ (n + t.fields case + (2 * own.val + 1)) (n + t.fields case + 2 * t.holds case) := Fin.append (fun v => .var (v.castAdd _)) fun j => .var (Fin.natAdd (n + t.fields case) (j.castLE (by omega)))
    have past_ : past = Subst.extend (Fin.init past) (given_held n case (at_own own)) := (Fin.snoc_init_self past).symm.trans (congrArg (Subst.extend (Fin.init past)) (by rw [given_own]; exact Fin.append_right _ _ (Fin.last (2 * own.val))))
    have moved : (Subst.wkN (2 * own.val)).comp (Fin.init past) = (Subst.wkN (2 * t.holds case) : Subst ζ ℓ _ _) := funext fun v => by
      change past (v.castAdd (2 * own.val + 1)) = _; exact Fin.append_left _ _ v
    change Expr.subst past ((text.lifted η levels ps motive case own).predicate.subst (Subst.wkN (2 * own.val)).lift) = _
    rw [past_, Expr.subst_subst, Subst.lift_comp_extend, moved, Text.lifted, lifting_after_at.1, Text.hoped, arms_are]
    have lead_ : Subst.comp (fun p => (ps p).wkN (t.fields case)) (Subst.wkN (2 * t.holds case)) = fun p => ((ps p).wkN _).wkN _ := funext fun p => (Expr.wkN_eq_subst _ _).symm
    have aims_ := aims_subst (text := text) (levels := levels) (ps := fun p => (ps p).wkN (t.fields case)) (xs := fun field => .var (field.natAdd n)) (own := own) (σ := Subst.wkN (2 * t.holds case))
    rw [lead_, show Subst.comp (fun field : Fin (t.fields case) => (.var (field.natAdd n) : Expr ζ ℓ _)) (Subst.wkN (2 * t.holds case)) = others (given_held n case) from others_.symm] at aims_
    refine congrArg₂ Ctx.pi (congrArg₂ Expr.app ?_ (Subst.extend_last _ _)) (congrArg Ctx.ofEntries (funext fun place => ?_))
    · rw [Expr.subst_apps, Expr.wk_subst_extend, away]
      exact congrArg₂ Expr.apps (congrArg (Expr.wkN · _) (Expr.wkN_eq_subst _ _).symm) (funext fun i => (Expr.wk_subst_extend ..).trans (congrFun aims_ i))
    · rw [Expr.subst_subst, Subst.liftN_comp, given_subst, lead_, others_]; rfl
theorem Text.Opens.recursed (opens : text.Opens into) : text.block.RecAllowed E into := opens.symm.imp_left fun ⟨apart, below, is⟩ => Text.large E apart below is
/-- So turned a premise is what MetaLean asks for. -/
theorem turned_typed (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (takes : Takes E Γ text (itself text η) levels ps into motive shown) (case : t.Case) :
    E[Γ] ⊢ turned text η levels ps motive case (shown case) : (elimination η levels ps into motive minors).caseFnType E case.1 case.2 ∧
      E[Γ ++ text.gives η levels ps motive case] ⊢ ((((shown case).wkN _).wkN _).apps (given_held n case)).apps (given_hopes n case) : (elimination η levels ps into motive minors).caseType E case.1 case.2 := by
  obtain ⟨good_, params_, fits, hopes⟩ := gives_fit (η := η) at_ sane good takes.params takes.what case
  have shows := ((takes.shows case).wkN (Δ := Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels})).wkN (Δ := Lifting.tele (text.lifted η levels ps motive case))
  have what := ((takes.what case.1).wkN (Δ := Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels})).wkN (Δ := Lifting.tele (text.lifted η levels ps motive case))
  rw [Tele.append_assoc, asked_wkN, asked_wkN] at shows
  rw [Tele.append_assoc, goal_wkN, goal_wkN] at what
  have given_ := asked_given shows (fits.called (itself_made at_ sane) right good_ params_) hopes
  have body := Defeq.defeqDF (claims_given (type := fun {_} => kind (itself text η) levels) kind_subst what (targets_fit right params_ fits.others) (cased_is (itself_made at_ sane) right good_ params_ fits)) given_
  rw [Eliminator.caseFnType, gives_is at_, goal_is at_]
  exact ⟨Ctx.lam_congr (gives_right at_ sane good takes.params takes.what case) body, body⟩
theorem taken_same (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (takes : Takes E Γ text (itself text η) levels ps into motive shown) (spots : E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps is' ⊣ (text.all s){levels}) {of' : Expr ζ ℓ n} (of_ : E[Γ] ⊢ of ≡ of' : kind (itself text η) levels ps s is) : E[Γ] ⊢ taken (itself text η) levels ps into motive shown s is of ≡ taken (itself text η) levels ps into motive shown s is' of' : .app ((motive s).apps is) of := by
  rw [own_taken_is, own_taken_is]
  let F := elimination η levels ps into motive fun case => turned text η levels ps motive case (shown case)
  exact Defeq.recr (F₁ := F) (F₂ := F) (s := s) (is₁ := is) (is₂ := is') (args_same at_ takes.params) rfl (fun i => i.elim0) (fun i => i.elim0) rfl (by rw [show F.args.head = η from rfl, at_]; exact takes.allowed.recursed)
    (fun s => by rw [motive_is at_]; exact takes.what s) (fun s c => (turned_typed at_ sane right good takes ⟨s, c⟩).1) (choices_same at_) (by rw [show F.args.head = η from rfl, at_]; exact (all_are.mp spots).2) of_
/-- It computes at each case to what shows it there, given all the case holds and each of its own values taken apart. -/
theorem taken_computes (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (takes : Takes E Γ text (itself text η) levels ps into motive shown) (fits : Fits E Γ text (kinds (itself text η) levels) levels ps case held held) :
    E[Γ] ⊢ taken (itself text η) levels ps into motive shown case.1 (text.targets levels ps case (others held)) (made (itself text η) levels ps case held) ≡ ((shown case).apps held).apps (onward text (itself text η) levels ps into motive shown held) : text.due levels ps motive case held (made (itself text η) levels ps case held) := by
  let F := elimination η levels ps into motive fun case => turned text η levels ps motive case (shown case)
  have head : F.args.head = η := rfl
  have params := (args_same (η := η) at_ takes.params).params
  have fields : ∀ f, E[Γ] ⊢ others held f : ((E.get F.args.head).block.ctors case.1 case.2).ordinaryFieldExpr F.args.levels F.args.params (others held) f := fun f => (lies_is (η := η) at_ _ f).symm ▸ fits.others f
  have a := fun s => (motive_is at_ (s := s) (into := into) (motive := motive) (minors := fun case => turned text η levels ps motive case (shown case))) ▸ takes.what s
  have b : ∀ s c, E[Γ] ⊢ F.minor s c : F.caseFnType E s c := fun s c => (turned_typed at_ sane right good takes ⟨s, c⟩).1
  have c : ∀ i, E[Γ] ⊢ owns held i : ((E.get F.args.head).block.ctors case.1 case.2).positiveFieldExpr F.args (others held) i := fun i => (owned_is (ps := ps) (fds := others held) (own := i) at_).symm ▸ fits.owns i
  have allowed : (E.get F.args.head).block.RecAllowed E into := by rw [head, at_]; exact takes.allowed.recursed
  have left := Eliminator.iotaLhs_hasType (F := F) (s := case.1) (c := case.2) sane (.id good) params (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) allowed a b (choices_same at_) fields c
  have right_ := Eliminator.iotaRhs_hasType (F := F) (s := case.1) (c := case.2) sane good params (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) allowed a b (choices_same at_) fields c
  have targets_ : F.targetIndices E case.1 case.2 (others held) = text.targets levels ps case (others held) := target_is (η := η) at_
  have type_is : F.iotaType E case.1 case.2 (others held) (owns held) = text.due levels ps motive case held (made (itself text η) levels ps case held) := by rw [Eliminator.iotaType, targets_]; rfl
  have left_is : F.iotaLhs E case.1 case.2 (others held) (owns held) = taken (itself text η) levels ps into motive shown case.1 (text.targets levels ps case (others held)) (made (itself text η) levels ps case held) := by rw [Eliminator.iotaLhs, targets_, own_taken_is]; rfl
  have hopes_ : F.iotaIH E case.1 case.2 (others held) (owns held) = onward text (itself text η) levels ps into motive shown held := by
    funext own
    have lead_ : Subst.comp (fun p => (ps p).wkN (t.fields case)) (Fin.append Subst.id (others held)) = ps := lead_once
    have vars_ : Subst.comp (fun field : Fin (t.fields case) => (.var (field.natAdd n) : Expr ζ ℓ _)) (Fin.append Subst.id (others held)) = others held := funext fun field => Fin.append_right _ _ field
    have aims_ := aims_subst (text := text) (levels := levels) (ps := fun p => (ps p).wkN (t.fields case)) (xs := fun field => .var (field.natAdd n)) (own := own) (σ := Fin.append Subst.id (others held))
    rw [lead_, vars_] at aims_
    rw [Eliminator.iotaIH, field_is at_]
    change Expr.subst (Subst.id.extend (held (at_own own))) (Expr.subst (Subst.lift (Fin.append Subst.id (others held))) (lifting_after _ _ _ _).value) = _
    rw [Expr.subst_subst, Subst.lift_comp_extend, Subst.comp_id, lifting_after_at.2, onward, arms_are]
    refine congrArg₂ Ctx.lam ?_ (congrArg Ctx.ofEntries (funext fun place => ?_))
    · simp only [Lifting.ofEliminator]
      rw [Eliminator.apply_subst, Eliminator.subst_subst, Eliminator.subst_subst, Eliminator.subst_subst, Subst.wk_comp_extend, own_taken_is, own_taken]
      have all_ : (Subst.wkN (t.fields case)).comp ((Subst.wkN (t.arms case own)).comp (Subst.liftN (Fin.append Subst.id (others held)) (t.arms case own))) = (Subst.wkN (t.arms case own) : Subst ζ ℓ n _) := by
        rw [Subst.wkN_comp_liftN, ← Subst.comp_assoc, Subst.wkN_comp_append, Subst.id_comp]
      rw [all_, elimination_subst, show ps.comp (Subst.wkN (t.arms case own)) = fun p => (ps p).wkN _ from funext fun p => (Expr.wkN_eq_subst _ _).symm]
      simp only [wkN_out]
      refine congrArg₂ (Eliminator.apply _ _) (funext fun i => ?_) (Subst.extend_last _ _)
      exact (Expr.wk_subst_extend ..).trans (congrFun aims_ i)
    · rw [Expr.subst_subst, Subst.liftN_comp, given_subst, lead_, vars_]
  have opened := Eliminator.iotaRhs_lam_of_fields (F := F) (s := case.1) (c := case.2) (fs := others held) (xs := owns held) sane (.id good) (by
      have := (turned_typed (minors := fun case => turned text η levels ps motive case (shown case)) at_ sane right good takes case).2
      rwa [← gives_is (into := into) (minors := fun case => turned text η levels ps motive case (shown case)) at_] at this) (by
      change turned text η levels ps motive case (shown case) = _
      rw [turned, ← gives_is (into := into) (minors := fun case => turned text η levels ps motive case (shown case)) at_]) params
    (fun j => (Eliminator.field_congr (F₁ := F) (F₂ := F) sane good case.1 case.2 j rfl rfl params (fun i => i.elim0) rfl a (choices_same at_ case.1 case.2 j)).2 (fun i => i.elim0) allowed b (choices_same at_)) fields c
  have opened_is : (((((shown case).wkN _).wkN _).apps (given_held n case)).apps (given_hopes n case)).subst (CtorSig.caseSubst ⟨t.fields case, t.holds case⟩ (others held) (owns held) (F.iotaIH E case.1 case.2 (others held) (owns held))) = ((shown case).apps held).apps (onward text (itself text η) levels ps into motive shown held) := by
    rw [Expr.subst_apps, Expr.subst_apps, CtorSig.caseSubst, wkN_append, wkN_append, Expr.subst_id, hopes_]
    refine congrArg₂ (fun held hopes => ((shown case).apps held).apps hopes) (funext (places (fun field => ?_) fun own => ?_)) (funext fun own => ?_)
    · rw [given_field]; exact (Fin.append_left _ _ _).trans (Fin.append_right _ _ _)
    · rw [given_own]; exact (Fin.append_right _ _ _).trans (Fin.interleave_left _ _ own)
    · exact (Fin.append_right _ _ _).trans (Fin.interleave_right _ _ own)
  rw [opened_is] at opened
  rw [type_is] at left right_ opened
  rw [left_is] at left
  have whole_ := claims_given (type := fun {_} => kind (itself text η) levels) kind_subst (takes.what case.1) (targets_fit right takes.params fits.others) (made_same at_ sane good takes.params fits)
  rcases takes.allowed.recursed (E := E) with large | rfl
  · have := Defeq.iota (F := F) (s := case.1) (c := case.2) (by rw [head, at_]; exact large) params (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) a b (choices_same at_) fields c (by rw [type_is]; exact whole_) (by rw [type_is, left_is]; exact left) (by rw [type_is]; exact right_)
    rw [type_is, left_is] at this
    exact this.trans opened
  · exact .proofIrrel whole_ left opened.right


/-! ### A type of one case, and what is taken of a value of it -/

theorem projectible {case : t.Case} (single : t.single case.1 = true) : Projectible t.sig case.1 case.2 :=
  have alone := of_decide_eq_true single
  { ctor_unique := fun d => Fin.ext (by have := alone.1; have := d.isLt; have := case.2.isLt; simp only at *; omega)
    no_indices := by change IsEmpty (Fin (t.indices case.1)); rw [alone.2.2]; exact Fin.isEmpty
    enabled := by simpa using single }
theorem parts_field (field : Fin (t.fields case)) : parts (itself text η) case of (at_field field) = .proj field of := by
  rw [parts, show (itself text η).place case _ = taken_at case _ from rfl, taken_at, show t.turn case (at_field field) = .inl field from (t.turn case).apply_symm_apply _]
theorem parts_own (own : Fin (t.holds case)) : parts (itself text η) case of (at_own own) = .proj (t.fields case + own) of := by
  rw [parts, show (itself text η).place case _ = taken_at case _ from rfl, taken_at, show t.turn case (at_own own) = .inr own from (t.turn case).apply_symm_apply _]
theorem parts_others : others (parts (itself text η) case of) = fun before : Fin (t.fields case) => .proj before of := funext parts_field
/-- What is taken of equal values is equal, and fits the case. -/
theorem parts_fit (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (single : t.single case.1 = true) {is : Subst ζ ℓ (t.indices case.1) n} {of of' : Expr ζ ℓ n} (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (same : E[Γ] ⊢ of ≡ of' : kind (itself text η) levels ps case.1 is) :
    Fits E Γ text (kinds (itself text η) levels) levels ps case (parts (itself text η) case of) (parts (itself text η) case of') := by
  have same : E[Γ] ⊢ of ≡ of' : (args η levels ps).ind case.1 (projectible single).indices := by rw [show (projectible single).indices = is from no_spots single]; exact same
  have args_ := args_same (η := η) at_ params
  refine ⟨fun field => ?_, fun own => ?_⟩ <;> rw [parts_others]
  · rw [parts_field, parts_field, ← lies_is at_]; exact (projectible single).projTerm_congr sane field args_ same
  · rw [parts_own, parts_own, ← owned_is at_]; exact (projectible single).projPositive_congr sane (.id good) own args_ same
/-- What is taken of a case is what it was given there. -/
theorem parts_compute (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (single : t.single case.1 = true) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (fits : Fits E Γ text (kinds (itself text η) levels) levels ps case held held) (place : Fin (t.size case)) :
    ∃ T, E[Γ] ⊢ parts (itself text η) case (made (itself text η) levels ps case held) place ≡ held place : T := by
  have whole := fun field => (projectible single).projection_ctor sane (.id good) field (a := args η levels ps) (fs := others held) (xs := owns held) (args_same (η := η) at_ params).params (fun i => i.elim0) (fun f => (lies_is (η := η) at_ _ f).symm ▸ fits.others f) fun own => (owned_is (η := η) (own := own) at_).symm ▸ fits.owns own
  refine places (motive := fun place => ∃ T, E[Γ] ⊢ parts (itself text η) case (made (itself text η) levels ps case held) place ≡ held place : T) (fun field => ?_) (fun own => ?_) place
  · rw [parts_field]; exact ⟨_, whole (.inl field)⟩
  · rw [parts_own]; exact ⟨_, whole (.inr own)⟩
/-- A value of a type of one case that holds none of these types is the case, given what is taken of it. -/
theorem parts_make (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (lone : t.lone = true) (case : t.Case) {is : Subst ζ ℓ (t.indices case.1) n} (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (of_ : E[Γ] ⊢ of : kind (itself text η) levels ps case.1 is) :
    E[Γ] ⊢ of ≡ made (itself text η) levels ps case (parts (itself text η) case of) : kind (itself text η) levels ps case.1 is := by
  have single := Text.lone_single lone case.1
  have h : IsStructure t.sig case.1 case.2 := { projectible single with no_recursive := fun j => (Text.lone_empty lone case).elim j, eta := by simpa using lone }
  have fits := parts_fit at_ sane good single params of_
  have made_ := made_same at_ sane good params fits
  have rebuilt : h.rebuildTerm (args η levels ps) of = made (itself text η) levels ps case (parts (itself text η) case of) := by
    change _ = own_made η levels ps case _
    rw [own_made, parts_others]; exact congrArg (IndArgs.ctor (args η levels ps) case.1 case.2 _) (funext fun i => (Text.lone_empty lone case).elim i)
  have spots : h.indices = is := no_spots single
  have := Defeq.etaStruct (E := E) (Γ := Γ) (maj := of) (a := args η levels ps) (is := h.indices) h ((args_same (η := η) at_ params).params) (fun i => i.elim0) (by rw [spots]; exact of_) (by rw [rebuilt, spots, show is = text.targets levels ps case (others (parts (itself text η) case of)) from no_spots single]; exact made_)
  rw [rebuilt, spots] at this
  exact this.symm
theorem Text.Same.block {ζ' : Sigs} {within : ζ ≤ ζ'} {text' : t.Text ζ'} (same : text.Same within text') (ranks : text.rank = text'.rank) (arm_ranks : text.arm_rank = text'.arm_rank) : text.block.map within = text'.block := by
  simp only [Text.block, Inductive.map, Ctor.map, Field.map]
  rw [same.params, ranks, arm_ranks]
  congr 1
  · exact Chain.none_is
  · exact funext same.indices
  · funext _ case; congr 1
    · funext place; exact congrArg (Metalean.Field.mk · _) (same.field ⟨_, case⟩ place)
    · have front_ : ∀ case (own : Fin (t.holds case)), Subst.map within (front case own (t.ahead_low case own)) = front case own (t.ahead_low case own) := fun case own => funext fun v => by induction v using Fin.addCases <;> simp [front, given]
      funext own
      refine (field_after_map (ι := t.sig)).trans ?_
      refine congrArg₂ (fun types field => field_after _ types _ field) (funext fun place => ?_) (congrArg PosField.leaf (funext fun i => ?_))
      · rw [Expr.map_subst, Subst.map_liftN, front_, same.arm]
      · refine (Expr.map_subst ..).trans ?_; rw [Subst.map_liftN, front_, same.aim]
    · exact funext fun i => same.target ⟨_, case⟩ i
/-- What an environment declares as such types stands for them there. -/
theorem itself_stands (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) : (itself text η).Stands E text where
  toMade := itself_made at_ sane
  right := Text.stood at_ sane
  taken_same good takes spots same := taken_same at_ sane (Text.stood at_ sane) good takes spots same
  taken_computes good takes := taken_computes at_ sane (Text.stood at_ sane) good takes
  parts_fit good single params same := parts_fit at_ sane good single params same
  parts_compute := parts_compute at_ sane
  parts_make {_ _ _ _ _ case _ _} good lone := parts_make at_ sane good lone case
/-- And in each larger one. -/
theorem itself_stays (at_ : (E.get η).block = text.block) : (itself text η).Stays E text where
  there {ζ' _} pre sane := by
    have there := itself_stands (text := text.map pre.sigs) (η := η.map pre.sigs) (by rw [Env.get_map pre, Entry.block_map, at_]; exact (Text.map_same _).block rfl rfl) sane
    have is : (itself text η).map pre.sigs = itself (text.map pre.sigs) (η.map pre.sigs) := by
      have : (fun {ζ'' : Sigs} (more : ζ' ≤ ζ'') {ℓ n : Nat} => own_taken (ℓ := ℓ) (n := n) (text.map (pre.sigs.trans more)) (η.map (pre.sigs.trans more))) = fun {ζ''} more {_ _} => own_taken ((text.map pre.sigs).map more) ((η.map pre.sigs).map more) := by
        funext _ more _ _; rw [Text.map_map]; rfl
      unfold Realised.map itself; congr 1
    rwa [is]
#print axioms itself_stays
end Branching
end Language.Kernel
