/- What an environment of MetaLean declares as types with cases, some of whose parameters may be opened, stands for them (`Realised`): its own types, cases and eliminations. MetaLean takes the values of opened parameters and those of the type itself last, each with what is shown of it beside it; the premises here take them where they stand, and what is shown of them after all of them. -/
import mapped
import steady
import opened_types
namespace Language.Kernel
open Metalean
open scoped Metalean.Domain
open Chain (none_is function_wk)
namespace Branching
variable {t : Branching} {ζ : Sigs} {text : t.Text ζ} {E : Env ζ} {ℓ ℓ' n m : Nat} {o : t.Opening} {η : Head ζ (.inductive o.sig)} {levels : Fin t.levels → Metalean.Level ℓ} {ps ps' : Subst ζ ℓ t.params n} {s : Fin t.sorts} {is is' : Subst ζ ℓ (t.indices s) n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {of one : Expr ζ ℓ n} {σ : Subst ζ ℓ n m} {case : t.Case} {held held' : Fin (t.size case) → Expr ζ ℓ n} {Γ : Ctx ζ ℓ 0 n} {minors shown : t.Case → Expr ζ ℓ n}

/-! ### MetaLean's own words -/

def args (η : Head ζ (.inductive o.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) : IndArgs ζ ℓ n o.sig := ⟨η, levels, fun p => ps (o.param p), fun i => ps (o.free i)⟩
/-- What is given for each positive field. -/
def posed (o : t.Opening) {case : t.Case} (held : Fin (t.size case) → Expr ζ ℓ n) : o.Positive case → Expr ζ ℓ n
  | .inl given => held (at_field (o.value given))
  | .inr own => held (at_own own)
theorem posed_of (o : t.Opening) {ζ' : Sigs} {ℓ' m : Nat} (g : Expr ζ ℓ n → Expr ζ' ℓ' m) {held : Fin (t.size case) → Expr ζ ℓ n} (one : o.Positive case) : g (posed o held one) = posed o (fun place => g (held place)) one := by cases one <;> rfl
/-- The type at these parameters and indices, a case given what it holds. -/
def own_kind (η : Head ζ (.inductive o.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (s : Fin t.sorts) (is : Subst ζ ℓ (t.indices s) n) : Expr ζ ℓ n := (args η levels ps).ind s is
def own_made (η : Head ζ (.inductive o.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : t.Case) (held : Fin (t.size case) → Expr ζ ℓ n) : Expr ζ ℓ n :=
  (args η levels ps).ctor case.1 case.2 (fun f => held (at_field (o.field f))) fun j => posed o held (o.positive j)
/-- What is chosen for a positive field: nothing for one of an opened parameter. -/
def chosen (o : t.Opening) {case : t.Case} : (one : o.Positive case) → FieldElim ζ ℓ n (o.shape one)
  | .inl _ => .skip
  | .inr own => choice_after (t.arms case own) .leaf
def elimination (η : Head ζ (.inductive o.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ ℓ n) (minors : t.Case → Expr ζ ℓ n) : Eliminator ζ ℓ n o.sig :=
  ⟨args η levels ps, fun i => (o.low i){levels}, fun i => (ps (o.free i)).wk, fun _ => .var (Fin.last _), into, motive, fun s case => minors ⟨s, case⟩, fun _ _ j => chosen o (o.positive j)⟩
/-- The kept fields as variables, the last of so many. -/
def vars (o : t.Opening) (n : Nat) (case : t.Case) : Subst ζ ℓ (t.fields case) (n + o.keeps case) := fun field => match o.fields case field with
  | .inl f => .var (f.natAdd n)
  | .inr _ => .prop
theorem vars_field {f : Fin (o.keeps case)} : (vars o n case (o.field f) : Expr ζ ℓ _) = .var (f.natAdd n) := by unfold vars; rw [show o.fields case (o.field f) = .inl f from (o.fields case).apply_symm_apply _]
/-- A positive field among what MetaLean gives a premise, with what is shown of it: of one of an opened parameter, no more than itself. -/
def Text.lifted (text : t.Text ζ) (η : Head ζ (.inductive o.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Fin t.sorts → Expr ζ ℓ n) (case : t.Case) : o.Positive case → Lifting ζ ℓ (n + o.keeps case)
  | .inl value =>
    let lies : Expr ζ ℓ (n + o.keeps case) := text.lies levels (fun p => (ps p).wkN _) (vars o n case) (o.value value)
    ⟨lies, .zero, lies.wk, .prop⟩
  | .inr own =>
    let lead : Subst ζ ℓ t.params (n + o.keeps case) := fun p => (ps p).wkN _
    lifting_after (t.arms case own) (fun place => ((text.arm case own place){levels}).subst ((given lead (vars o n case) (t.ahead_low case own)).liftN place)) (fun _ => .zero)
      ⟨own_kind η levels (fun p => (lead p).wkN _) (t.of case own) (text.aims levels lead (vars o n case) own), .zero, .app ((((motive (t.of case own)).wkN _).wkN _).wk.apps fun i => (text.aims levels lead (vars o n case) own i).wk) (.var (Fin.last _)), .prop⟩
/-- The kept fields as MetaLean is given them. -/
noncomputable def Text.keeps (text : t.Text ζ) (o : t.Opening) (case : t.Case) : Ctx ζ t.levels o.kept (o.kept + o.keeps case) := .ofEntries fun f => (text.field case (o.field f)).subst (out (abreast o.param (o.before f)))
/-- Where a positive field stands among these. -/
def seat (o : t.Opening) {case : t.Case} (one : o.Positive case) : Nat := (finSumFinEquiv one).val
theorem seat_low {one : o.Positive case} : seat o one < o.gives case + t.holds case := (finSumFinEquiv one).isLt
theorem seat_is {j : Fin (o.gives case + t.holds case)} : seat o (o.positive j) = j.val := congrArg Fin.val (finSumFinEquiv.apply_symm_apply j)
/-- What MetaLean gives a premise: the values of other types, and then each of the type itself with what is shown of it. -/
noncomputable def Text.gives (text : t.Text ζ) (η : Head ζ (.inductive o.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Fin t.sorts → Expr ζ ℓ n) (case : t.Case) : Ctx ζ ℓ n (n + o.keeps case + 2 * (o.gives case + t.holds case)) :=
  (Ctx.substN (fun p => ps (o.param p)) _ (text.keeps o case){levels} : Ctx ζ ℓ n (n + o.keeps case)) ++ Lifting.tele fun j => text.lifted η levels ps motive case (o.positive j)
/-- All the case holds, in the order it stands, among what MetaLean gives. -/
def given_at (o : t.Opening) (n : Nat) (case : t.Case) (one : o.Positive case) : Expr ζ ℓ (n + o.keeps case + 2 * (o.gives case + t.holds case)) := .var (Fin.natAdd (n + o.keeps case) (⟨2 * seat o one, by have := seat_low (one := one); omega⟩ : Fin (2 * (o.gives case + t.holds case))))
def given_held (o : t.Opening) (n : Nat) (case : t.Case) : Fin (t.size case) → Expr ζ ℓ (n + o.keeps case + 2 * (o.gives case + t.holds case)) := fun place => match t.turn case place with
  | .inl field => match o.fields case field with
    | .inl f => .var ((f.natAdd n).castAdd _)
    | .inr value => given_at o n case (.inl value)
  | .inr own => given_at o n case (.inr own)
def given_hopes (o : t.Opening) (n : Nat) (case : t.Case) : Fin (t.holds case) → Expr ζ ℓ (n + o.keeps case + 2 * (o.gives case + t.holds case)) := fun own => .var (Fin.natAdd (n + o.keeps case) (⟨2 * seat o (.inr own : o.Positive case) + 1, by have := seat_low (o := o) (one := .inr own); omega⟩ : Fin (2 * (o.gives case + t.holds case))))
theorem given_field (f : Fin (o.keeps case)) : (given_held o n case (at_field (o.field f)) : Expr ζ ℓ _) = .var ((f.natAdd n).castAdd _) := by
  unfold given_held; rw [show t.turn case (at_field (o.field f)) = .inl (o.field f) from (t.turn case).apply_symm_apply _]; simp only; rw [show o.fields case (o.field f) = .inl f from (o.fields case).apply_symm_apply _]
theorem given_posed (one : o.Positive case) : posed o (given_held o n case : _ → Expr ζ ℓ _) one = given_at o n case one := by
  cases one with
  | inl value => change given_held o n case (at_field (o.value value)) = _; unfold given_held; rw [show t.turn case (at_field (o.value value)) = .inl (o.value value) from (t.turn case).apply_symm_apply _]; simp only; rw [show o.fields case (o.value value) = .inr value from (o.fields case).apply_symm_apply _]
  | inr own => change given_held o n case (at_own own) = _; unfold given_held; rw [show t.turn case (at_own own) = .inr own from (t.turn case).apply_symm_apply _]
/-- What stands at a place of a case is a kept field, or one of the others. -/
theorem places_opened (o : t.Opening) {motive : Fin (t.size case) → Prop} (field : ∀ f, motive (at_field (o.field f))) (value : ∀ given, motive (at_field (o.value given))) (own : ∀ own, motive (at_own own)) (place : Fin (t.size case)) : motive place :=
  places (fun f => by
    rw [← (o.fields case).symm_apply_apply f]
    cases o.fields case f with
    | inl f => exact field f
    | inr given => exact value given) own place
/-- A premise that takes what the case holds in its order and what is shown of it last, as MetaLean asks for it. -/
noncomputable def turned (text : t.Text ζ) (η : Head ζ (.inductive o.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Fin t.sorts → Expr ζ ℓ n) (case : t.Case) (shown : Expr ζ ℓ n) : Expr ζ ℓ n :=
  (text.gives η levels ps motive case).lam ((((shown.wkN _).wkN _).apps (given_held o n case)).apps (given_hopes o n case))
/-- A value taken apart, with premises that take what a case holds in its order. -/
noncomputable def own_taken (text : t.Text ζ) (η : Head ζ (.inductive o.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ ℓ n) (shown : t.Case → Expr ζ ℓ n) (s : Fin t.sorts) (is : Subst ζ ℓ (t.indices s) n) (of : Expr ζ ℓ n) : Expr ζ ℓ n :=
  (elimination η levels ps into motive fun case => turned text η levels ps motive case (shown case)).apply s is of
/-- Which field MetaLean takes for what stands at a place: those of other types come first. -/
def taken_at (o : t.Opening) (case : t.Case) (place : Fin (t.size case)) : Nat := match t.turn case place with
  | .inl field => match o.fields case field with
    | .inl f => f
    | .inr value => o.keeps case + seat o (.inl value : o.Positive case)
  | .inr own => o.keeps case + seat o (.inr own : o.Positive case)
/-! ### Elsewhere, at other levels and in a larger environment -/

theorem args_subst : (args η levels ps).subst σ = args η levels (ps.comp σ) := by simp only [args, IndArgs.subst]; rfl
theorem own_kind_subst : (own_kind η levels ps s is).subst σ = own_kind η levels (ps.comp σ) s (is.comp σ) := by rw [own_kind, IndArgs.ind_subst, args_subst]; rfl
theorem own_made_subst : (own_made η levels ps case held).subst σ = own_made η levels (ps.comp σ) case fun place => (held place).subst σ := by rw [own_made, IndArgs.ctor_subst, args_subst]; exact congrArg (IndArgs.ctor _ _ _ _) (funext fun j => posed_of o (·.subst σ) _)
theorem vars_subst : Subst.comp (vars o n case) (σ.liftN _) = (vars o m case : Subst ζ ℓ _ _) := funext fun field => by
  simp only [Subst.comp, vars]; split
  · exact Subst.liftN_var σ _
  · rfl
theorem lifted_subst {one : o.Positive case} : (text.lifted η levels ps motive case one).subst (σ.liftN _) = text.lifted η levels (ps.comp σ) (fun s => (motive s).subst σ) case one := by
  cases one with
  | inl =>
    simp only [Text.lifted, Lifting.subst, Expr.wk_subst_lift, lies_subst, vars_subst]
    rw [show Subst.comp (fun p => (ps p).wkN (o.keeps case)) (σ.liftN _) = fun p => ((ps.comp σ) p).wkN _ from funext fun p => away]; rfl
  | inr own =>
    have lead_ : Subst.comp (fun p => (ps p).wkN (o.keeps case)) (σ.liftN _) = fun p => ((ps.comp σ) p).wkN _ := funext fun p => away
    have vars_ := vars_subst (ζ := ζ) (o := o) (case := case) (σ := σ)
    have aims_ := aims_subst (text := text) (levels := levels) (ps := fun p => (ps p).wkN (o.keeps case)) (xs := vars o n case) (own := own) (σ := σ.liftN _)
    rw [lead_, vars_] at aims_
    rw [Text.lifted, lifting_after_subst, Text.lifted]
    refine congrArg₂ (fun types lifting => lifting_after (t.arms case own) types _ lifting) (funext fun place => ?_) ?_
    · rw [Expr.subst_subst, Subst.liftN_comp, given_subst, lead_, vars_]
    · simp only [Lifting.subst, own_kind_subst, Expr.subst, Expr.subst_apps, Expr.wk_subst_lift, Subst.lift_last, away]
      rw [aims_, show Subst.comp (fun p => ((ps p).wkN (o.keeps case)).wkN (t.arms case own)) ((σ.liftN _).liftN _) = fun p => (((ps.comp σ) p).wkN _).wkN _ from funext fun p => away.trans (congrArg (Expr.wkN · _) away)]
      exact congrArg (fun is => (⟨_, .zero, .app (Expr.apps _ is) _, .prop⟩ : Lifting ζ ℓ _)) (funext fun i => congrArg Expr.wk (congrFun aims_ i))
theorem turned_subst {one : Expr ζ ℓ n} : (turned text η levels ps motive case one).subst σ = turned text η levels (ps.comp σ) (fun s => (motive s).subst σ) case (one.subst σ) := by
  have split : ∀ {n : Nat} {ps : Subst ζ ℓ t.params n} {motive : Fin t.sorts → Expr ζ ℓ n} {body : Expr ζ ℓ (n + o.keeps case + 2 * (o.gives case + t.holds case))}, (text.gives η levels ps motive case).lam body = (Ctx.substN (fun p => ps (o.param p)) _ (text.keeps o case){levels} : Ctx ζ ℓ n (n + o.keeps case)).lam ((Lifting.tele fun j => text.lifted η levels ps motive case (o.positive j)).lam body) := by
    intros; rw [Text.gives, Ctx.lam, Tele.foldr_append]
  rw [turned, turned, split, split, Ctx.lam_subst, Ctx.lam_subst, Lifting.tele_subst, Ctx.substN_substN]
  refine congrArg (fun body => Ctx.lam body _) (congrArg₂ Ctx.lam ?_ (congrArg Lifting.tele (funext fun own => lifted_subst)))
  rw [Expr.subst_apps, Expr.subst_apps, away, away]
  refine congrArg₂ (fun held hopes => Expr.apps (Expr.apps _ held) hopes) (funext (places_opened o (fun field => ?_) (fun value => ?_) fun own => ?_)) (funext fun own => ?_)
  · rw [given_field, given_field]
    exact (Subst.liftN_castAdd _ _ _).trans ((congrArg (Expr.wkN · _) (Subst.liftN_var σ field)).trans (Expr.var_wkN _ _))
  · exact (congrArg (Expr.subst _) (given_posed (.inl value))).trans ((Subst.liftN_var _ _).trans (given_posed (.inl value)).symm)
  · exact (congrArg (Expr.subst _) (given_posed (.inr own))).trans ((Subst.liftN_var _ _).trans (given_posed (.inr own)).symm)
  · exact Subst.liftN_var _ _
theorem chosen_subst (one : o.Positive case) : (chosen o one : FieldElim ζ ℓ n _).subst σ = chosen o one := by
  cases one with
  | inl => rfl
  | inr own => exact choice_after_subst
/-- What a value is taken apart with, elsewhere. -/
theorem elimination_subst {shown : t.Case → Expr ζ ℓ n} : (elimination η levels ps into motive fun case => turned text η levels ps motive case (shown case)).subst σ = elimination η levels (ps.comp σ) into (fun s => (motive s).subst σ) fun case => turned text η levels (ps.comp σ) (fun s => (motive s).subst σ) case ((shown case).subst σ) := by
  simp only [elimination, Eliminator.subst, args_subst, turned_subst]; congr 1
  · exact funext fun i => Expr.wk_subst_lift ..
  · exact funext fun i => Subst.lift_last _
  · exact funext fun s => funext fun c => funext fun j => chosen_subst (o.positive j)
theorem own_taken_subst : (own_taken text η levels ps into motive shown s is of).subst σ = own_taken text η levels (ps.comp σ) into (fun s => (motive s).subst σ) (fun case => (shown case).subst σ) s (is.comp σ) (of.subst σ) := by
  rw [own_taken, Eliminator.apply_subst, own_taken, elimination_subst]
section
variable (put_ : Param ℓ → Metalean.Level ℓ')
theorem args_instL : (args η levels ps){put_} = args η (fun p => (levels p){put_}) fun p => (ps p){put_} := by simp only [args, ← IndArgs.instL_eq, IndArgs.instL]; rfl
theorem own_kind_instL : (own_kind η levels ps s is){put_} = own_kind η (fun p => (levels p){put_}) (fun p => (ps p){put_}) s fun i => (is i){put_} := by rw [own_kind, IndArgs.ind_instL, args_instL]; rfl
theorem own_made_instL : (own_made η levels ps case held){put_} = own_made η (fun p => (levels p){put_}) (fun p => (ps p){put_}) case fun place => (held place){put_} := by rw [own_made, IndArgs.ctor_instL, args_instL]; exact congrArg (IndArgs.ctor _ _ _ _) (funext fun j => by change (posed o held (o.positive j)){put_} = _; exact posed_of o (·{put_}) (o.positive j))
theorem chosen_instL (one : o.Positive case) : (chosen o one : FieldElim ζ ℓ n _).instL put_ = chosen o one := by
  cases one with
  | inl => rfl
  | inr own => exact choice_after_instL
theorem elimination_instL : (elimination η levels ps into motive shown){put_} = elimination η (fun p => (levels p){put_}) (fun p => (ps p){put_}) (into{put_}) (fun s => (motive s){put_}) fun case => (shown case){put_} := by
  change Eliminator.instL _ _ = _
  simp only [elimination, Eliminator.instL, args_instL]; congr 1
  · exact funext fun i => Metalean.Level.inst_inst ..
  · exact funext fun i => Expr.instL_wk ..
  · exact funext fun s => funext fun c => funext fun j => chosen_instL put_ (o.positive j)
theorem given_held_instL (place : Fin (t.size case)) : (given_held o n case place : Expr ζ ℓ _){put_} = given_held o n case place := by unfold given_held; split <;> (try split) <;> rfl
theorem vars_instL : (fun field => (vars o n case field : Expr ζ ℓ _){put_}) = vars o n case := funext fun field => by unfold vars; split <;> rfl
theorem lifted_instL {one : o.Positive case} : (text.lifted η levels ps motive case one){put_} = text.lifted η (fun p => (levels p){put_}) (fun p => (ps p){put_}) (fun s => (motive s){put_}) case one := by
  cases one with
  | inl => 
    change Lifting.instL put_ _ = _
    simp only [Text.lifted, Lifting.instL, Expr.instL_wk, lies_instL, vars_instL, Expr.wkN_instL]; rfl
  | inr own =>
    have far : (fun p => ((ps p).wkN (o.keeps case)){put_}) = fun p => ((ps p){put_}).wkN (o.keeps case) := funext fun _ => Expr.wkN_instL ..
    have is := aims_instL put_ (text := text) (levels := levels) (ps := fun p => (ps p).wkN (o.keeps case)) (xs := vars o n case) (own := own)
    rw [far, vars_instL] at is
    rw [Text.lifted, lifting_after_instL, Text.lifted]
    refine congrArg₂ (fun types lifting => lifting_after (t.arms case own) types _ lifting) (funext fun place => ?_) ?_
    · rw [Expr.instL_subst, Expr.instL_instL]
      refine congrArg (Expr.subst · _) ((Subst.instL_liftN ..).trans (congrArg (Subst.liftN · _) ((given_instL put_).trans ?_)))
      rw [far, vars_instL]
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
theorem args_map : (args η levels ps).map within = args (η.map within) levels fun p => (ps p).map within := by simp only [args, IndArgs.map]
theorem own_kind_map : (own_kind η levels ps s is).map within = own_kind (η.map within) levels (fun p => (ps p).map within) s fun i => (is i).map within := by rw [own_kind, IndArgs.ind_map, args_map]; rfl
theorem own_made_map : (own_made η levels ps case held).map within = own_made (η.map within) levels (fun p => (ps p).map within) case fun place => (held place).map within := by rw [own_made, IndArgs.ctor_map, args_map]; exact congrArg (IndArgs.ctor _ _ _ _) (funext fun j => posed_of o (·.map within) _)
theorem chosen_map (one : o.Positive case) : (chosen o one : FieldElim ζ ℓ n _).map within = chosen o one := by
  cases one with
  | inl => rfl
  | inr own => exact choice_after_map
theorem elimination_map : (elimination η levels ps into motive shown).map within = elimination (η.map within) levels (fun p => (ps p).map within) into (fun s => (motive s).map within) fun case => (shown case).map within := by
  simp only [elimination, Eliminator.map, args_map]; congr 1
  · exact funext fun i => Expr.map_wk ..
  · exact funext fun s => funext fun c => funext fun j => chosen_map within (o.positive j)
theorem vars_map : (fun field => (vars o n case field : Expr ζ ℓ _).map within) = vars o n case := funext fun field => by unfold vars; split <;> rfl
theorem given_held_map (place : Fin (t.size case)) : (given_held o n case place : Expr ζ ℓ _).map within = given_held o n case place := by unfold given_held; split <;> (try split) <;> rfl
variable {within} (same : text.Same within text')
include same
theorem lifted_map {one : o.Positive case} : (text.lifted η levels ps motive case one).map within = text'.lifted (η.map within) levels (fun p => (ps p).map within) (fun s => (motive s).map within) case one := by
  cases one with
  | inl => simp only [Text.lifted, Lifting.map, Expr.map_wk, lies_map same, vars_map, Expr.map_wkN]; rfl
  | inr own =>
    have far : (fun p => ((ps p).wkN (o.keeps case)).map within) = fun p => ((ps p).map within).wkN (o.keeps case) := funext fun _ => Expr.map_wkN ..
    have is := aims_map (ps := fun p => (ps p).wkN (o.keeps case)) (xs := vars o n case) (levels := levels) (own := own) same
    rw [far, vars_map] at is
    rw [Text.lifted, lifting_after_map, Text.lifted]
    refine congrArg₂ (fun types lifting => lifting_after (t.arms case own) types _ lifting) (funext fun place => ?_) ?_
    · rw [Expr.map_subst, Subst.map_liftN, Expr.map_instL, same.arm]
      refine congrArg (fun σ : Subst ζ' ℓ _ _ => Expr.subst (σ.liftN place) _) (funext fun v => ?_)
      induction v using Fin.addCases with
      | left => simp [given]
      | right => simp only [given, Fin.append_right, Subst.map]; exact congrFun (vars_map within) _
    · refine congrArg₂ (fun type predicate => (⟨type, .zero, predicate, .prop⟩ : Lifting ζ' ℓ _)) ?_ ?_
      · exact (own_kind_map _).trans (congrArg₂ (own_kind (η.map within) levels · _ ·) (funext fun p => (Expr.map_wkN ..).trans (congrArg (Expr.wkN · _) (congrFun far p))) is)
      · refine congrArg (Expr.app · _) ((Expr.map_apps ..).trans (congrArg₂ Expr.apps ?_ (funext fun i => ?_)))
        · exact (Expr.map_wk ..).trans (congrArg Expr.wk ((Expr.map_wkN ..).trans (congrArg (Expr.wkN · _) (Expr.map_wkN ..))))
        · exact (Expr.map_wk ..).trans (congrArg Expr.wk (congrFun is i))
theorem turned_map : (turned text η levels ps motive case one).map within = turned text' (η.map within) levels (fun p => (ps p).map within) (fun s => (motive s).map within) case (one.map within) := by
  have fields : (text.keeps o case).map within = text'.keeps o case := by simp only [Text.keeps, Ctx.ofEntries_map, Expr.map_subst, out_map, same.field]
  simp only [turned, Text.gives, ← fields, Ctx.map_lam, Ctx.map_append, Ctx.map_substN, Ctx.map_instL, Lifting.tele_map, lifted_map same, Expr.map_apps, Expr.map_wkN, given_held_map]; rfl
theorem own_taken_map : (own_taken text η levels ps into motive shown s is of).map within = own_taken text' (η.map within) levels (fun p => (ps p).map within) into (fun s => (motive s).map within) (fun case => (shown case).map within) s (fun i => (is i).map within) (of.map within) := by
  rw [own_taken, Eliminator.apply_map, elimination_map, own_taken]
  exact congrArg (fun shown => Eliminator.apply (elimination _ _ _ _ _ shown) _ _ _) (funext fun _ => turned_map same)
end
open Text in
/-- What an environment declares as these types stands for them. -/
noncomputable def itself (o : t.Opening) (text : t.Text ζ) (η : Head ζ (.inductive o.sig)) : Realised t ζ where
  kindIn within := own_kind (η.map within)
  madeIn within := own_made (η.map within)
  takenIn within := own_taken (text.map within) (η.map within)
  place := taken_at o
  kind_given := own_kind_subst
  made_given := own_made_subst
  taken_given := own_taken_subst
  kind_levels := own_kind_instL
  made_levels := own_made_instL
  taken_levels := own_taken_instL
  kind_within more := own_kind_map more
  made_within more := own_made_map more
  taken_within more := own_taken_map ⟨by simp [Text.map], fun _ => by simp [Text.map], fun _ _ => by simp [Text.map], fun _ _ _ => by simp [Text.map], fun _ _ _ => by simp [Text.map], fun _ _ => by simp [Text.map]⟩
theorem own_taken_is : taken (itself o text η) levels ps into motive shown s is of = own_taken text η levels ps into motive shown s is of := by
  change own_taken (text.map le_rfl) η levels ps into motive shown s is of = _
  rw [Text.map_refl]

/-! ### What an environment that declares them says of these -/

/-- The environment declares them so, and where a field is a container of the types themselves it names these. -/
structure Opening.Said.At (said : o.Said text) (E : Env ζ) (η : Head ζ (.inductive o.sig)) : Prop where
  block : (E.get η).block = said.block
  told : o.deep = false ∨ ∀ s, said.itself s = own_kind η Metalean.Level.param (fun p => .var (p.castAdd _)) s fun i => .var (i.natAdd _)
theorem Opening.Said.At.flat {said : o.Said text} (flat : o.deep = false) (block : (E.get η).block = said.block) : said.At E η := ⟨block, .inl flat⟩

/-- The type of what is given for each positive field. -/
def Text.owed (text : t.Text ζ) (o : t.Opening) (type : t.Kinds ζ ℓ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) {case : t.Case} (xs : Subst ζ ℓ (t.fields case) n) : o.Positive case → Expr ζ ℓ n
  | .inl given => text.lies levels ps xs (o.value given)
  | .inr own => text.branch type levels ps xs own
section
variable (said : o.Said text)
include said
theorem kept_param {p : Fin o.kept} : ((text.params{levels}).get (o.param p)).subst ps = ((said.params{levels}).get p).subst fun p => ps (o.param p) := by
  rw [← Ctx.get_instL, ← Ctx.get_instL, said.param_is, Expr.instL_subst, Expr.subst_subst]; rfl
theorem free_param {i : Fin o.opened} : ((text.params{levels}).get (o.free i)).subst ps = .sort (o.low i){levels} := by rw [← Ctx.get_instL, said.free_is]; rfl
theorem params_are (at_ : said.At E η) : ((∀ p, E[Γ] ⊢ ps (o.param p) ≡ ps' (o.param p) : (E.get η).block.paramType levels (fun p => ps (o.param p)) p) ∧ ∀ i, E[Γ] ⊢ ps (o.free i) ≡ ps' (o.free i) : .sort (o.low i){levels}) ↔ E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels} := by
  have kept : (∀ p, E[Γ] ⊢ ps (o.param p) ≡ ps' (o.param p) : said.block.paramType levels (fun p => ps (o.param p)) p) ↔ E[Γ] ⊢ (fun p => ps (o.param p)) ≡ (fun p => ps' (o.param p)) ⊣ said.params{levels} := (Inductive.forall_paramSubst said.block levels (Defeq E Γ)).symm
  rw [at_.block, kept]
  constructor
  · rintro ⟨kept, free⟩ v
    rw [← o.params.symm_apply_apply v]
    cases o.params v with
    | inl p => exact (congrArg (Defeq E Γ _ _) (kept_param said)).mpr (kept p)
    | inr i => exact (congrArg (Defeq E Γ _ _) (free_param said)).mpr (free i)
  · exact fun all => ⟨fun p => (congrArg (Defeq E Γ _ _) (kept_param said)).mp (all (o.param p)), fun i => (congrArg (Defeq E Γ _ _) (free_param said)).mp (all (o.free i))⟩
theorem args_same (at_ : said.At E η) (same : E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels}) : E[Γ] ⊢ (args η levels ps) ≡ (args η levels ps') args :=
  ⟨rfl, rfl, ((params_are said at_).mpr same).1, fun i => by
    rw [show (args η levels ps : IndArgs ζ ℓ n o.sig).head = η from rfl, at_.block]; exact ((params_are said at_).mpr same).2 i⟩
/-- Parameters and the indices kept beside them fit where all do. -/
theorem spots_are : (∀ i, E[Γ] ⊢ is i ≡ is' i : said.block.indexType levels s (fun p => ps (o.param p)) is i) ↔ ∀ i, E[Γ] ⊢ is i ≡ is' i : text.block.indexType levels s ps is i :=
  forall_congr' fun i => iff_of_eq (congrArg (Defeq E Γ _ _) (by
    rw [Inductive.indexType, Inductive.indexType, show said.block.indices s = said.seen_indices s from rfl, Opening.Said.seen_indices, Ctx.proj_ofEntries]
    exact (said.indices s i).given fun v => by
      induction v using Fin.addCases with
      | left p => rw [abreast_left, Fin.append_left, Fin.append_left]
      | right i => rw [abreast_right, Fin.append_right, Fin.append_right]; rfl))
theorem kind_same (at_ : said.At E η) (same : E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps' is' ⊣ (text.all s){levels}) : E[Γ] ⊢ kind (itself o text η) levels ps s is ≡ kind (itself o text η) levels ps' s is' : .sort t.level{levels} := by
  obtain ⟨params, spots⟩ := all_are.mp same
  have args_ := args_same (η := η) said at_ params
  have := Defeq.indDF (E := E) (Γ := Γ) (a₁ := args η levels ps) (a₂ := args η levels ps') (s := s) (is₁ := is) (is₂ := is') rfl rfl args_.params args_.inputs (by rw [show (args η levels ps : IndArgs ζ ℓ n o.sig).head = η from rfl, at_.block]; exact (spots_are said).mpr spots)
  rwa [show (args η levels ps : IndArgs ζ ℓ n o.sig).head = η from rfl, at_.block] at this
omit said in
/-- What is given to the kept parameters and fields is what is given to them among all, whatever binders are gone into. -/
theorem kept_given {xs : Subst ζ ℓ (t.fields case) n} (v : Fin (o.kept + o.keeps case)) : Fin.append (fun p => ps (o.param p)) (fun f => xs (o.field f)) v = Fin.append ps xs (o.held case v) := by
  induction v using Fin.addCases with
  | left p => rw [Fin.append_left]; exact ((congrArg (Fin.append ps xs) (abreast_left p)).trans (Fin.append_left _ _ _)).symm
  | right f => rw [Fin.append_right]; exact ((congrArg (Fin.append ps xs) (abreast_right f)).trans (Fin.append_right _ _ _)).symm
omit said in
theorem kept_seen {xs : Subst ζ ℓ (t.fields case) n} {k : Nat} {e : Expr ζ t.levels (t.params + t.fields case + k)} (only : Only (abreast (o.held case) id) e) :
    ((e.subst (out (abreast (o.held case) id))){levels}).subst (Subst.liftN (Fin.append (fun p => ps (o.param p)) fun f => xs (o.field f)) k) = (e{levels}).subst (Subst.liftN (Fin.append ps xs) k) := only.given fun v => by
  induction v using Fin.addCases with
  | left v => rw [abreast_left]; exact (Subst.liftN_castAdd ..).trans ((congrArg (Expr.wkN · k) (kept_given v)).trans (Subst.liftN_castAdd ..).symm)
  | right v => rw [abreast_right]; exact (Subst.liftN_var ..).trans (Subst.liftN_var ..).symm
theorem lies_is (at_ : said.At E η) (xs : Subst ζ ℓ (t.fields case) n) (f : Fin (o.keeps case)) : ((E.get η).block.ctors case.1 case.2).ordinaryFieldExpr levels (fun p => ps (o.param p)) (fun f => xs (o.field f)) f = text.lies levels ps xs (o.field f) := by
  rw [at_.block]
  refine (said.field case f).given fun v => ?_
  induction v using Fin.addCases with
  | left p => rw [abreast_left, given, Fin.append_left, Fin.append_left]
  | right w => rw [abreast_right, given, Fin.append_right, Fin.append_right]; rfl
omit said in
theorem into_given {xs : Subst ζ ℓ (t.fields case) n} : Subst.comp (Kernel.into (o.held case)) (Fin.append ps xs) = Fin.append (fun p => ps (o.param p)) fun f => xs (o.field f) := funext fun v => (kept_given v).symm
/-- The type of a field of an opened parameter, or of a container of the types themselves, wherever it is said. -/
theorem value_lies (at_ : said.At E η) {xs : Subst ζ ℓ (t.fields case) n} {j : Fin (o.gives case)} : text.lies levels ps xs (o.value j) = (((said.given case j){levels}).subst (Fin.append (fun p => ps (o.param p)) fun f => xs (o.field f))).type (args η levels ps) := by
  have whole := congrArg (fun e => Expr.subst (Fin.append ps xs) (e{levels})) (said.value case j)
  simp only [given_over_instL, given_over_subst, Expr.instL_subst, PosField.instL_subst (ι := o.sig), Expr.subst_subst, PosField.subst_subst] at whole
  refine Eq.trans ?_ (whole.trans ?_)
  · rw [Text.lies]; refine congrArg (Expr.subst · _) (funext fun v => ?_)
    change _ = ((given _ _ _ v : Expr ζ t.levels _){levels}).subst (Fin.append ps xs)
    induction v using Fin.addCases with
    | left p => rw [given, given, Fin.append_left, Fin.append_left]; exact (Fin.append_left ps xs p).symm
    | right f => rw [given, given, Fin.append_right, Fin.append_right]; exact (Fin.append_right ps xs _).symm
  rw [given_over_type (ι := o.sig)]
  have frees : (fun i => ((Expr.var ((o.free i).castAdd (t.fields case)) : Expr ζ t.levels _){levels}).subst (Subst.liftN (Fin.append ps xs) 0)) = fun i => ps (o.free i) := funext fun i => Fin.append_left ps xs (o.free i)
  refine (congrArg₂ (fun field frees => given_over field frees _) (congrArg (PosField.subst · _) into_given) frees).trans ?_
  rcases at_.told with flat | told
  · exact given_over_apart (o.apart flat case j)
  · refine congrArg (given_over _ _) (funext fun s => ?_)
    rw [told, own_kind_instL, own_kind_subst, at_spots, args_subst]
    refine congrArg₂ (own_kind η levels · s ·) (funext fun p => ?_) (funext fun i => ?_)
    · change ((Subst.liftN (fun p => (.var (p.castAdd (t.fields case)) : Expr ζ t.levels _)) (t.indices s) (p.castAdd _)){levels}).subst (Subst.liftN (Fin.append ps xs) _) = (ps p).subst (Subst.wkN _)
      rw [Subst.liftN_castAdd, Expr.wkN_instL, away, wkN_out]; exact congrArg (Expr.wkN · _) (Fin.append_left ps xs p)
    · change ((Subst.liftN (fun p => (.var (p.castAdd (t.fields case)) : Expr ζ t.levels _)) (t.indices s) (i.natAdd _)){levels}).subst (Subst.liftN (Fin.append ps xs) _) = _
      rw [Subst.liftN_var]; exact Subst.liftN_var _ i
theorem owned_is (at_ : said.At E η) {xs : Subst ζ ℓ (t.fields case) n} {j : Fin (o.gives case + t.holds case)} : ((E.get η).block.ctors case.1 case.2).positiveFieldExpr (args η levels ps) (fun f => xs (o.field f)) j = text.owed o (kinds (itself o text η) levels) levels ps xs (o.positive j) := by
  rw [at_.block]
  change (PosField.subst (Fin.append (fun p => ps (o.param p)) fun f => xs (o.field f)) ((said.positive (o.positive j)){levels})).type (args η levels ps) = _
  generalize o.positive j = one
  cases one with
  | inl value =>
    exact (value_lies said at_).symm
  | inr own =>
    change (PosField.subst (Fin.append (fun p => ps (o.param p)) fun f => xs (o.field f)) ((field_after (α := o.sig.toIndArity) _ _ _ (.leaf _)){levels})).type (args η levels ps) = _
    rw [field_after_instL, field_after_subst, field_after_type, Text.owed, Text.branch, arms_are]
    refine congrArg₂ Ctx.pi ?_ (congrArg Ctx.ofEntries (funext fun place => (kept_seen (said.arm case own place)).trans front_seen))
    change ((args η levels ps).subst (Subst.wkN _)).ind _ _ = _
    rw [args_subst]
    refine congrArg₂ (kind (itself o text η) levels · _ ·) (funext fun p => (Expr.wkN_eq_subst _ _).symm) (funext fun i => (kept_seen (said.aim case own i)).trans ?_)
    rw [Text.seen_aim, Fin.append_right]; exact front_seen
theorem target_is (at_ : said.At E η) {xs : Subst ζ ℓ (t.fields case) n} : ((E.get η).block.ctors case.1 case.2).targetIndex levels (fun p => ps (o.param p)) (fun f => xs (o.field f)) = text.targets levels ps case xs := by
  rw [at_.block]; exact funext fun i => (said.target case i).given kept_given
omit said in
/-- Two that a case may be given are the same where the kept fields and the positive ones are. -/
theorem fits_are {type : t.Kinds ζ ℓ} : Fits E Γ text type levels ps case held held' ↔ (∀ f, E[Γ] ⊢ held (at_field (o.field f)) ≡ held' (at_field (o.field f)) : text.lies levels ps (others held) (o.field f)) ∧ ∀ one, E[Γ] ⊢ posed o held one ≡ posed o held' one : text.owed o type levels ps (others held) one := by
  constructor
  · refine fun fits => ⟨fun f => fits.others _, fun one => ?_⟩
    cases one with
    | inl value => exact fits.others _
    | inr own => exact fits.owns own
  · refine fun ⟨fields, owned⟩ => ⟨fun field => ?_, fun own => owned (.inr own)⟩
    rw [← (o.fields case).symm_apply_apply field]
    cases o.fields case field with
    | inl f => exact fields f
    | inr value => exact owned (.inl value)
theorem made_same (at_ : said.At E η) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (same : E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels}) (each : Fits E Γ text (kinds (itself o text η) levels) levels ps case held held') :
    E[Γ] ⊢ made (itself o text η) levels ps case held ≡ made (itself o text η) levels ps' case held' : kind (itself o text η) levels ps case.1 (text.targets levels ps case (others held)) := by
  obtain ⟨fields, owned⟩ := (fits_are (o := o)).mp each
  have := Defeq.ctor_congr (s := case.1) (c := case.2) (posFds₁ := fun j => posed o held (o.positive j)) (posFds₂ := fun j => posed o held' (o.positive j)) sane (.id good) (args_same (η := η) said at_ same) (fds₁ := fun f => others held (o.field f)) (fds₂ := fun f => others held' (o.field f)) (fun f => by
    rw [show (args η levels ps : IndArgs ζ ℓ n o.sig).head = η from rfl]; exact (lies_is said at_ (others held) f).symm ▸ fields f) (fun j => by
    rw [show (args η levels ps : IndArgs ζ ℓ n o.sig).head = η from rfl, owned_is said at_]; exact owned _)
  rwa [show (args η levels ps : IndArgs ζ ℓ n o.sig).head = η from rfl, show (((E.get η).block.ctors case.1 case.2).targetIndex (args η levels ps).levels (args η levels ps).params fun f => others held (o.field f)) = _ from target_is said at_] at this
/-- What a case is given, where the whole has a type, is what it holds. -/
theorem made_inverted (at_ : said.At E η) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ made (itself o text η) levels ps case held : A) : E[Γ] ⊢ ps ⊣ text.params{levels} ∧ Fits E Γ text (kinds (itself o text η) levels) levels ps case held held := by
  obtain ⟨params, inputs, fields, positive⟩ := Defeq.ctor_typed (a := args η levels ps) sane good typed
  rw [show (args η levels ps : IndArgs ζ ℓ n o.sig).head = η from rfl, at_.block] at inputs
  refine ⟨(params_are said at_).mp ⟨params, inputs⟩, fits_are.mpr ⟨fun f => lies_is said at_ (others held) f ▸ fields f, fun one => ?_⟩⟩
  have := positive (finSumFinEquiv one)
  rw [show (args η levels ps : IndArgs ζ ℓ n o.sig).head = η from rfl] at this
  have := owned_is (η := η) (xs := others held) (levels := levels) (ps := ps) said at_ ▸ this
  rwa [show o.positive (finSumFinEquiv one) = one from finSumFinEquiv.symm_apply_apply one] at this
/-- These are its types and cases there. -/
theorem itself_made (at_ : said.At E η) (sane : E ⊢ ok) : (itself o text η).Made E text where
  kind_same := kind_same said at_
  each s := {
    made_same := made_same said at_ sane
    made_inverted := fun good typed => made_inverted said at_ sane good typed
    kind_inj := fun {ℓ n _ levels _ ps _ _ _} good same => by
      obtain ⟨rfl, params, inputs, spots⟩ := same.ind_inj sane good
      rw [show (args (η.map (Preorder.le_refl ζ)) levels ps : IndArgs ζ ℓ n o.sig).head = η from rfl, at_.block] at spots inputs
      exact ⟨rfl, all_are.mpr ⟨(params_are said at_).mp ⟨params, inputs⟩, (spots_are said).mp spots⟩⟩
    kind_never := fun good same => by
      have e := congrArg unpack (typeValue_eq sane good same)
      simp [value, kind, itself, own_kind, IndArgs.ind, eval_eq _ _ (.ind ..), eval_pi, pi, evaluate, inductiveCode] at e }
end
section
variable (said : o.Said text)
theorem tele_alike {k : Nat} {one other : Fin k → Lifting ζ ℓ n} (same : ∀ j, (one j).type = (other j).type ∧ (one j).predicate = (other j).predicate) : Lifting.tele one = Lifting.tele other := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Lifting.tele]; rw [ih fun j => same j.castSucc]; simp only [Lifting.subst, same]
/-- What MetaLean reads a positive field as, with what is chosen for it. -/
noncomputable def read_field (E : Env ζ) (said : o.Said text) (η : Head ζ (.inductive o.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ ℓ n) (minors : t.Case → Expr ζ ℓ n) (case : t.Case) : o.Positive case → Lifting ζ ℓ (n + o.keeps case)
  | .inl value => .const (text.lies levels (fun p => (ps p).wkN _) (vars o n case) (o.value value)) ((said.given case value).level E said.block Metalean.Level.param){levels}
  | .inr own =>
    let lead : Subst ζ ℓ t.params (n + o.keeps case) := fun p => (ps p).wkN _
    lifting_after (t.arms case own) (fun place => ((text.arm case own place){levels}).subst ((given lead (vars o n case) (t.ahead_low case own)).liftN place)) (fun place => (text.arm_rank case own place){levels})
      (.ofEliminator (((elimination η levels ps into motive minors).subst (Subst.wkN _)).subst (Subst.wkN _)) (t.of case own) (text.aims levels lead (vars o n case) own))
include said
omit said in
theorem kept_lifted : Subst.liftN (fun p => ps (o.param p)) (o.keeps case) = Fin.append (fun p => (ps (o.param p)).wkN _) fun f => vars o n case (o.field f) := by
  rw [liftN_append]; exact congrArg (Fin.append _) (funext fun f => vars_field.symm)
theorem field_is (at_ : said.At E η) : Eliminator.field E (elimination η levels ps into motive minors) case.1 case.2 = fun j => read_field E said η levels ps into motive minors case (o.positive j) := by
  funext j
  rw [Eliminator.field, IndArgs.posField, show (elimination η levels ps into motive minors).args.head = η from rfl, at_.block]
  change PosField.interpret E ((elimination η levels ps into motive minors).subst (Subst.wkN _)) (PosField.subst (Subst.liftN (fun p => ps (o.param p)) (o.keeps case)) ((said.positive (o.positive j)){levels})) (chosen o (o.positive j)) = _
  generalize o.positive j = one
  rw [kept_lifted]
  cases one with
  | inl value =>
    change PosField.interpret E _ _ .skip = _
    rw [PosField.interpret_skip, PosField.skip]
    refine congrArg₂ Lifting.const ?_ ?_
    · refine Eq.trans ?_ (value_lies (ps := fun p => (ps p).wkN _) (xs := vars o n case) said at_).symm
      exact congrArg (fun a : IndArgs ζ ℓ _ o.sig => PosField.type a _) (args_subst.trans (congrArg (args η levels) (funext fun p => (Expr.wkN_eq_subst _ _).symm)))
    · change PosField.level E (E.get η).block levels _ = _
      rw [at_.block, PosField.level_subst, PosField.level_instL]; rfl
  | inr own =>
    change PosField.interpret E _ (PosField.subst (Fin.append (fun p => (ps (o.param p)).wkN _) fun f => vars o n case (o.field f)) ((field_after (α := o.sig.toIndArity) (t.arms case own) _ _ (.leaf _)){levels})) (choice_after (t.arms case own) .leaf) = _
    rw [field_after_instL, field_after_subst, interpret_after]
    refine congrArg₂ (fun types lifting => lifting_after (t.arms case own) types _ lifting) (funext fun place => (kept_seen (ps := fun p => (ps p).wkN _) (xs := vars o n case) (said.arm case own place)).trans front_seen) ?_
    exact congrArg (Lifting.ofEliminator _ _) (funext fun i => (kept_seen (ps := fun p => (ps p).wkN _) (xs := vars o n case) (said.aim case own i)).trans (by rw [Text.seen_aim, Fin.append_right]; exact front_seen))
theorem gives_is (at_ : said.At E η) : (elimination η levels ps into motive minors).caseTele E case.1 case.2 = text.gives η levels ps motive case := by
  rw [Eliminator.caseTele, field_is said at_, Text.gives]
  refine congrArg₂ (fun Δ Ξ => Tele.append Δ Ξ) ?_ (tele_alike fun j => ?_)
  · rw [show (elimination η levels ps into motive minors).args.head = η from rfl, at_.block]; rfl
  generalize o.positive j = one
  cases one with
  | inl => exact ⟨rfl, rfl⟩
  | inr own =>
  refine lifting_after_alike ⟨?_, ?_⟩
  · change (((args η levels ps).subst (Subst.wkN _)).subst (Subst.wkN _)).ind _ _ = _
    rw [args_subst, args_subst]; exact congrArg (kind (itself o text η) levels · _ _) (funext fun p => ((Expr.wkN_eq_subst _ _).trans (congrArg (Expr.subst _) (Expr.wkN_eq_subst _ _))).symm)
  · simp only [Lifting.ofEliminator, elimination, Eliminator.subst, Inductive.motiveResult]; exact congrArg (fun motive : Expr ζ ℓ _ => Expr.app (motive.wk.apps _) _) ((Expr.wkN_eq_subst _ _).trans (congrArg (Expr.subst _) (Expr.wkN_eq_subst _ _))).symm
omit said in
/-- What MetaLean numbers as the fields of a case are what the case holds, as given there. -/
theorem ordinary_is : (CtorSig.caseOrdinary (n := n) ⟨o.keeps case, o.gives case + t.holds case⟩ : Fin (o.keeps case) → Expr ζ ℓ _) = fun f => others (given_held o n case) (o.field f) := (funext given_field).symm
omit said in
theorem positive_is : (CtorSig.casePositive (n := n) ⟨o.keeps case, o.gives case + t.holds case⟩ : Fin (o.gives case + t.holds case) → Expr ζ ℓ _) = fun j => posed o (given_held o n case) (o.positive j) := funext fun j => by
  rw [given_posed]; simp only [CtorSig.casePositive, given_at, seat_is]
/-- What is to be shown of the case, there. -/
theorem goal_is (at_ : said.At E η) : (elimination η levels ps into motive minors).caseType E case.1 case.2 = text.due levels (fun p => ((ps p).wkN _).wkN _) (fun s => ((motive s).wkN _).wkN _) case (given_held o n case) (made (itself o text η) levels (fun p => ((ps p).wkN _).wkN _) case (given_held o n case)) := by
  have ps_ : ps.comp ((Subst.wkN (o.keeps case)).comp (Subst.wkN (2 * (o.gives case + t.holds case)))) = fun p => ((ps p).wkN _).wkN _ := funext fun p => wkN_twice
  simp only [Eliminator.caseType, Eliminator.iotaType, Inductive.motiveResult, elimination, Eliminator.targetIndices]
  rw [args_subst, wkN_twice, Text.due, ps_]
  change Expr.app (Expr.apps _ (((E.get η).block.ctors case.1 case.2).targetIndex levels (Subst.comp (fun p => ps (o.param p)) _) (CtorSig.caseOrdinary ⟨o.keeps case, o.gives case + t.holds case⟩))) ((args η levels _).ctor case.1 case.2 (CtorSig.caseOrdinary ⟨o.keeps case, o.gives case + t.holds case⟩) (CtorSig.casePositive ⟨o.keeps case, o.gives case + t.holds case⟩)) = _
  rw [show Subst.comp (fun p => ps (o.param p)) ((Subst.wkN (o.keeps case)).comp (Subst.wkN (2 * (o.gives case + t.holds case)))) = fun p => ((ps (o.param p)).wkN _).wkN _ from funext fun p => wkN_twice, ordinary_is, positive_is]
  exact congrArg₂ Expr.app (congrArg (Expr.apps _) (target_is (ps := fun p => ((ps p).wkN _).wkN _) said at_)) rfl
theorem motive_is (at_ : said.At E η) {s} : (elimination η levels ps into motive minors).motiveType s E = text.claims levels ps into s (kind (itself o text η) levels) := by
  rw [Eliminator.motiveType, show (elimination η levels ps into motive minors).args.head = η from rfl, at_.block]
  change Ctx.pi (Expr.forallE (((args η levels ps).subst (Subst.wkN _)).ind s _) _) _ = _
  rw [args_subst]
  refine congrArg₂ Ctx.pi ?_ ?_
  · exact congrArg (fun ps => Expr.forallE (kind (itself o text η) levels ps s _) _) (funext fun p => (Expr.wkN_eq_subst _ _).symm)
  · refine Ctx.ext _ _ fun i => ?_
    rw [Text.spots, Ctx.proj_substN, Ctx.proj_instL]
    refine (Ctx.proj_substN ..).trans ((congrArg (Expr.subst _) (Ctx.proj_instL ..)).trans ?_)
    rw [show said.block.indices s = said.seen_indices s from rfl, Opening.Said.seen_indices, Ctx.proj_ofEntries]
    refine (said.indices s i).given fun v => ?_
    induction v using Fin.addCases with
    | left p => rw [abreast_left]; exact (Subst.liftN_castAdd ..).trans (Subst.liftN_castAdd ps (o.param p) i).symm
    | right v => rw [abreast_right]; exact (Subst.liftN_var ..).trans (Subst.liftN_var ..).symm
theorem chosen_same {k : Nat} {Δ : Ctx ζ ℓ 0 k} {σ : Subst ζ ℓ (o.kept + o.keeps case) k} {F G : Eliminator ζ ℓ k o.sig} (one : o.Positive case) : E[Δ] ⊢ [F; ((said.positive one){levels}).subst σ] chosen o one ≡ [G; ((said.positive one){levels}).subst σ] chosen o one := by
  cases one with
  | inl => exact .skip
  | inr own =>
    change ChoiceEq E _ _ _ (PosField.subst _ ((field_after (α := o.sig.toIndArity) (t.arms case own) _ _ (.leaf _)){levels})) (PosField.subst _ ((field_after (α := o.sig.toIndArity) (t.arms case own) _ _ (.leaf _)){levels})) (choice_after (t.arms case own) .leaf) (choice_after (t.arms case own) .leaf)
    rw [field_after_instL, field_after_subst]
    exact choice_after_same .leaf
theorem choices_same (at_ : said.At E η) (s c j) :
    E[Γ ++ ((E.get (elimination η levels ps into motive minors).args.head).block.ctors s c).ordinaryFieldTele (elimination η levels ps into motive minors).args.levels (elimination η levels ps into motive minors).args.params] ⊢
      [(elimination η levels ps into motive minors).subst (Subst.wkN _); (elimination η levels ps into motive minors).args.posField E s c j] (elimination η levels ps into motive minors).choices s c j ≡
      [(elimination η levels ps into motive minors).subst (Subst.wkN _); (elimination η levels ps into motive minors).args.posField E s c j] (elimination η levels ps into motive minors).choices s c j := by
  rw [IndArgs.posField, show (elimination η levels ps into motive minors).args.head = η from rfl, at_.block]
  exact chosen_same said (o.positive (case := ⟨s, c⟩) j)
/-- What MetaLean asks of what is shown for an opened parameter holds: a value of it is itself what is shown of it. -/
theorem shown_free (at_ : said.At E η) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (good : E[Γ] ⊢ ok) (i : Fin o.opened) :
    E[Γ.snoc (ps (o.free i))] ⊢ (ps (o.free i)).wk : .sort (o.low i){levels} ∧ E[Γ.snoc (ps (o.free i))] ⊢ .var (Fin.last n) : (ps (o.free i)).wk := by
  have lies := ((params_are said at_).mpr params).2 i
  exact ⟨lies.wk _, CtxWF.varLast (good.snoc ⟨_, lies⟩)⟩
theorem predicates_same (at_ : said.At E η) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (good : E[Γ] ⊢ ok) (i : Fin o.opened) :
    PredicateEq E (Γ ++ (E.get (elimination η levels ps into motive minors).args.head).block.inputTele (elimination η levels ps into motive minors).args.levels (elimination η levels ps into motive minors).args.params i) ((E.get (elimination η levels ps into motive minors).args.head).block.inputLevels i){(elimination η levels ps into motive minors).args.levels} (inputLifting (elimination η levels ps into motive minors) i) (inputLifting (elimination η levels ps into motive minors) i) := by
  rw [show (elimination η levels ps into motive minors).args.head = η from rfl, at_.block]
  exact ⟨((params_are said at_).mpr params).2 i, rfl, (shown_free said at_ params good i).1⟩
theorem predicates_right (at_ : said.At E η) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (good : E[Γ] ⊢ ok) (i : Fin o.opened) :
    E[(Γ ++ (E.get (elimination η levels ps into motive minors).args.head).block.inputTele (elimination η levels ps into motive minors).args.levels (elimination η levels ps into motive minors).args.params i).snoc ((elimination η levels ps into motive minors).args.inputs i)] ⊢ (elimination η levels ps into motive minors).predicates i : .sort ((elimination η levels ps into motive minors).predLevels i) := by
  rw [show (elimination η levels ps into motive minors).args.head = η from rfl, at_.block]; exact (shown_free said at_ params good i).1
theorem sections_right (at_ : said.At E η) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (good : E[Γ] ⊢ ok) (i : Fin o.opened) :
    E[(Γ ++ (E.get (elimination η levels ps into motive minors).args.head).block.inputTele (elimination η levels ps into motive minors).args.levels (elimination η levels ps into motive minors).args.params i).snoc ((elimination η levels ps into motive minors).args.inputs i)] ⊢ (elimination η levels ps into motive minors).sections i : (elimination η levels ps into motive minors).predicates i := by
  rw [show (elimination η levels ps into motive minors).args.head = η from rfl, at_.block]; exact (shown_free said at_ params good i).2
omit said in
/-- The place among MetaLean's positive fields of a value of the type itself. -/
def own_seat (o : t.Opening) {case : t.Case} (own : Fin (t.holds case)) : Fin (o.gives case + t.holds case) := finSumFinEquiv (.inr own : o.Positive case)
omit said in
theorem own_seat_is {own : Fin (t.holds case)} : o.positive (own_seat o own) = .inr own := finSumFinEquiv.symm_apply_apply _
/-- What a value of the type itself is a function of, and where it lies, rests on the kept fields alone. -/
theorem arm_kept {xs ys : Subst ζ ℓ (t.fields case) n} (same : ∀ f, xs (o.field f) = ys (o.field f)) {own : Fin (t.holds case)} (place : Fin (t.arms case own)) : ((text.arm case own place){levels}).subst ((given ps xs (t.ahead_low case own)).liftN place) = ((text.arm case own place){levels}).subst ((given ps ys (t.ahead_low case own)).liftN place) :=
  front_seen.symm.trans ((kept_seen (said.arm case own place)).symm.trans ((congrArg (fun fs => Expr.subst (Subst.liftN (Fin.append (fun p => ps (o.param p)) fs) _) _) (funext same)).trans ((kept_seen (said.arm case own place)).trans front_seen)))
theorem aims_kept {xs ys : Subst ζ ℓ (t.fields case) n} (same : ∀ f, xs (o.field f) = ys (o.field f)) {own : Fin (t.holds case)} : text.aims levels ps xs own = text.aims levels ps ys own := funext fun i => by
  have only := said.aim case own i
  rw [Text.seen_aim, Fin.append_right] at only
  exact front_seen.symm.trans ((kept_seen only).symm.trans ((congrArg (fun fs => Expr.subst (Subst.liftN (Fin.append (fun p => ps (o.param p)) fs) _) _) (funext same)).trans ((kept_seen only).trans front_seen)))
theorem gives_right (at_ : said.At E η) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (what : ∀ s, E[Γ] ⊢ motive s : text.claims levels ps into s (kind (itself o text η) levels)) (case : t.Case) : E[Γ] ⊢ (text.gives η levels ps motive case) ctx := by
  let F := elimination η levels ps into motive fun _ => .prop
  have hp := (args_same (η := η) said at_ params).params
  have := InductiveWF.caseTele_congr (F₁ := F) (F₂ := F) (s := case.1) (c := case.2) (Γ := Γ) (sane.entryWF F.args.head).block rfl rfl hp fun j =>
    (Eliminator.field_congr (F₁ := F) (F₂ := F) sane good case.1 case.2 j rfl rfl hp (predicates_same said at_ params good) rfl (fun s => (motive_is (minors := fun _ => .prop) said at_).symm ▸ what s) (choices_same said at_ case.1 case.2 j)).1
  rw [gives_is said at_] at this
  exact this.left
/-- What MetaLean gives a premise is what the case holds, and what is shown of its own values. -/
theorem gives_fit (at_ : said.At E η) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (what : ∀ s, E[Γ] ⊢ motive s : text.claims levels ps into s (kind (itself o text η) levels)) (case : t.Case) :
    E[Γ ++ text.gives η levels ps motive case] ⊢ ok ∧ E[Γ ++ text.gives η levels ps motive case] ⊢ (fun p => ((ps p).wkN _).wkN _) ⊣ text.params{levels} ∧
      Fits E (Γ ++ text.gives η levels ps motive case) text (kinds (itself o text η) levels) levels (fun p => ((ps p).wkN _).wkN _) case (given_held o n case) (given_held o n case) ∧
      ∀ own, E[Γ ++ text.gives η levels ps motive case] ⊢ given_hopes o n case own : text.hoped levels (fun p => ((ps p).wkN _).wkN _) (fun s => ((motive s).wkN _).wkN _) case (given_held o n case) own := by
  let F := elimination η levels ps into motive fun _ => .prop
  have good_ := (gives_right said at_ sane good params what case).appendCtxWF good
  have places := Eliminator.caseFields (Γ := Γ) (F := F) (E := E) (s := case.1) (c := case.2) (motive := fun e T => E[Γ ++ F.caseTele E case.1 case.2] ⊢ e : T) (by rw [gives_is said at_]; exact good_.var)
  rw [gives_is said at_] at places
  obtain ⟨fields, owned⟩ := places
  have lead : (((args η levels ps).subst (Subst.wkN (o.keeps case))).subst (Subst.wkN (2 * (o.gives case + t.holds case))) : IndArgs ζ ℓ _ o.sig) = args η levels fun p => ((ps p).wkN _).wkN _ := by
    rw [args_subst, args_subst]; congr 1; funext p; exact (Expr.subst_subst ..).trans wkN_twice
  change ∀ f, E[_] ⊢ _ : ((E.get η).block.ctors case.1 case.2).ordinaryFieldExpr (((args η levels ps).subst (Subst.wkN (o.keeps case))).subst (Subst.wkN (2 * (o.gives case + t.holds case)))).levels (((args η levels ps).subst (Subst.wkN (o.keeps case))).subst (Subst.wkN (2 * (o.gives case + t.holds case)))).params _ f at fields
  change ∀ j, E[_] ⊢ _ : ((E.get η).block.ctors case.1 case.2).positiveFieldExpr (((args η levels ps).subst (Subst.wkN (o.keeps case))).subst (Subst.wkN (2 * (o.gives case + t.holds case)))) _ j at owned
  rw [lead] at fields owned
  rw [show (CtorSig.caseOrdinary (n := n) (o.sig.ctors case.1 case.2) : Fin (o.keeps case) → Expr ζ ℓ _) = fun f => others (given_held o n case) (o.field f) from ordinary_is] at fields owned
  rw [show (CtorSig.casePositive (n := n) (o.sig.ctors case.1 case.2) : Fin (o.gives case + t.holds case) → Expr ζ ℓ _) = fun j => posed o (given_held o n case) (o.positive j) from positive_is] at owned
  refine ⟨good_, ?_, (fits_are (o := o)).mpr ⟨fun f => ?_, fun one => ?_⟩, fun own => ?_⟩
  · rw [Text.gives, ← Tele.append_assoc]; exact fits_wkN (fits_wkN params)
  · exact (congrArg (Defeq E _ _ _) (lies_is (η := η) (levels := levels) (ps := fun p => ((ps p).wkN _).wkN _) said at_ (others (given_held o n case)) f)).mp (fields f)
  · have := (congrArg (Defeq E _ _ _) (owned_is (η := η) (levels := levels) (ps := fun p => ((ps p).wkN _).wkN _) (xs := others (given_held o n case)) said at_)).mp (owned (finSumFinEquiv one))
    simp only at this
    rwa [show o.positive (finSumFinEquiv one) = one from finSumFinEquiv.symm_apply_apply one] at this
  · have there := good_.var (Fin.natAdd (n + o.keeps case) (⟨2 * (own_seat o own).val + 1, by have := (own_seat o own).isLt; omega⟩ : Fin (2 * (o.gives case + t.holds case))))
    rw [Text.gives, ← Tele.append_assoc] at there ⊢
    have type := Ctx.get_subst_append_right (Γ ++ (Ctx.substN (fun p => ps (o.param p)) _ (text.keeps o case){levels} : Ctx ζ ℓ n (n + o.keeps case))) (Lifting.tele fun j => text.lifted η levels ps motive case (o.positive j)) (fun v => .var (v.castAdd _)) (fun f => .var (f.natAdd _)) ⟨2 * (own_seat o own).val + 1, by have := (own_seat o own).isLt; omega⟩
    rw [show Fin.append (fun v : Fin (n + o.keeps case) => (.var (v.castAdd (2 * (o.gives case + t.holds case))) : Expr ζ ℓ _)) (fun f => .var (f.natAdd _)) = Expr.var from Fin.append_castAdd_natAdd (f := Expr.var), (Lifting.tele_proj _ (own_seat o own)).2, own_seat_is] at type
    refine (congrArg (Defeq E _ _ _) ?_).mp there
    refine (Expr.subst_id _).symm.trans (type.trans ?_)
    -- where its type is read, what is shown of it is seen from past all given before
    let past : Subst ζ ℓ (n + o.keeps case + (2 * (own_seat o own).val + 1)) (n + o.keeps case + 2 * (o.gives case + t.holds case)) := Fin.append (fun v => .var (v.castAdd _)) fun j => .var (Fin.natAdd (n + o.keeps case) (j.castLE (by have := (own_seat o own).isLt; omega)))
    have past_ : past = Subst.extend (Fin.init past) (given_held o n case (at_own own)) := (Fin.snoc_init_self past).symm.trans (congrArg (Subst.extend (Fin.init past)) (by rw [show given_held o n case (at_own own) = _ from given_posed (.inr own)]; exact Fin.append_right _ _ (Fin.last (2 * (own_seat o own).val))))
    have moved : (Subst.wkN (2 * (own_seat o own).val)).comp (Fin.init past) = (Subst.wkN (2 * (o.gives case + t.holds case)) : Subst ζ ℓ _ _) := funext fun v => by
      change past (v.castAdd (2 * (own_seat o own).val + 1)) = _; exact Fin.append_left _ _ v
    change Expr.subst past ((text.lifted η levels ps motive case (.inr own)).predicate.subst (Subst.wkN (2 * (own_seat o own).val)).lift) = _
    rw [past_, Expr.subst_subst, Subst.lift_comp_extend, moved, Text.lifted, lifting_after_at.1, Text.hoped, arms_are]
    have lead_ : Subst.comp (fun p => (ps p).wkN (o.keeps case)) (Subst.wkN (2 * (o.gives case + t.holds case))) = fun p => ((ps p).wkN _).wkN _ := funext fun p => (Expr.wkN_eq_subst _ _).symm
    have aims_ := aims_subst (text := text) (levels := levels) (ps := fun p => (ps p).wkN (o.keeps case)) (xs := vars o n case) (own := own) (σ := Subst.wkN (2 * (o.gives case + t.holds case)))
    have others_ : ∀ f, Subst.comp (vars o n case) (Subst.wkN (2 * (o.gives case + t.holds case))) (o.field f) = (others (given_held o n case) (o.field f) : Expr ζ ℓ _) := fun f => (congrArg (Expr.subst _) vars_field).trans (given_field f).symm
    rw [lead_, aims_kept said others_] at aims_
    refine congrArg₂ Ctx.pi (congrArg₂ Expr.app ?_ (Subst.extend_last _ _)) (congrArg Ctx.ofEntries (funext fun place => ?_))
    · rw [Expr.subst_apps, Expr.wk_subst_extend, away]
      exact congrArg₂ Expr.apps (congrArg (Expr.wkN · _) (Expr.wkN_eq_subst _ _).symm) (funext fun i => (Expr.wk_subst_extend ..).trans (congrFun aims_ i))
    · rw [Expr.subst_subst, Subst.liftN_comp, given_subst, lead_]; exact arm_kept said others_ place
/-- It is taken apart into every level where it lies in no Prop, or is one type that has no case, or one that holds nothing but proofs, or is a proposition and holds nothing. -/
theorem Text.Opens.recursed (placed : said.Placed E) (opens : text.Opens into) : said.block.RecAllowed E into := by
  refine opens.symm.imp_left fun ⟨apart, below, is⟩ => ⟨by simp only [apart, placed.flat, Bool.not_false, Bool.and_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]; tauto, ?_⟩
  have low : ∀ s c (one : o.Positive ⟨s, c⟩), t.holds ⟨s, c⟩ = 0 → (said.positive one).level E said.block Metalean.Level.param ≤ t.level := fun s c one none_ => by
    cases one with
    | inl value => exact (placed.below ⟨s, c⟩ value).resolve_right (by simp [apart])
    | inr own => exact absurd own.isLt (by omega)
  have never : ∀ s c (one : o.Positive ⟨s, c⟩), t.holds ⟨s, c⟩ = 0 → (o.shape one).Nonrecursive := fun s c one none_ => by
    cases one with
    | inl value => exact o.apart placed.flat ⟨s, c⟩ value
    | inr own => exact absurd own.isLt (by omega)
  have single : (∀ s, t.cases s = 1) → ∀ (s : Fin t.sorts) (a b : Fin (t.cases s)), a = b := fun one s a b => Fin.ext (by have := one s; have := a.isLt; have := b.isLt; omega)
  rcases is with is | ⟨one, is⟩ | is | is
  · exact .inr is
  · have never : ∀ {s} (c : Fin (t.cases s)) {Any : Prop}, Any := fun {s} c _ => by have := is s; have := c.isLt; omega
    exact .inl ⟨one, fun _ c => never c, fun _ c => never c, fun _ c => never c, fun _ c => never c, fun _ c => never c⟩
  · have alone := of_decide_eq_true is
    exact .inl ⟨alone.1, single alone.2.1, fun s c j => never s c _ (alone.2.2.1 _), fun s c => .inl ⟨by simpa [Vector.get, placed.flat] using is, alone.2.2.2.2 s⟩, fun s c f => below ⟨s, c⟩ _, fun s c j => low s c _ (alone.2.2.1 _)⟩
  · have alone := of_decide_eq_true is
    exact .inl ⟨alone.1, single alone.2.1, fun s c j => never s c _ (alone.2.2.1 _).2, fun s c => .inr ⟨alone.2.2.2, by
      obtain ⟨fields_, holds_⟩ := alone.2.2.1 ⟨s, c⟩
      have all_ : t.fields ⟨s, c⟩ = o.keeps ⟨s, c⟩ + o.gives ⟨s, c⟩ := by simpa using Fintype.card_congr (o.fields ⟨s, c⟩)
      exact ⟨by change o.keeps _ = 0; omega, by change o.gives _ + t.holds _ = 0; omega⟩⟩, fun s c f => below ⟨s, c⟩ _, fun s c j => low s c _ (alone.2.2.1 _).2⟩
/-- So turned a premise is what MetaLean asks for. -/
theorem turned_typed (at_ : said.At E η) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (takes : Takes E Γ text (itself o text η) levels ps into motive shown) (case : t.Case) :
    E[Γ] ⊢ turned text η levels ps motive case (shown case) : (elimination η levels ps into motive minors).caseFnType E case.1 case.2 ∧
      E[Γ ++ text.gives η levels ps motive case] ⊢ ((((shown case).wkN _).wkN _).apps (given_held o n case)).apps (given_hopes o n case) : (elimination η levels ps into motive minors).caseType E case.1 case.2 := by
  obtain ⟨good_, params_, fits, hopes⟩ := gives_fit (η := η) said at_ sane good takes.params takes.what case
  have shows := ((takes.shows case).wkN (Δ := Ctx.substN (fun p => ps (o.param p)) _ (text.keeps o case){levels})).wkN (Δ := Lifting.tele fun j => text.lifted η levels ps motive case (o.positive j))
  have what := ((takes.what case.1).wkN (Δ := Ctx.substN (fun p => ps (o.param p)) _ (text.keeps o case){levels})).wkN (Δ := Lifting.tele fun j => text.lifted η levels ps motive case (o.positive j))
  rw [Tele.append_assoc, asked_wkN, asked_wkN] at shows
  rw [Tele.append_assoc, goal_wkN, goal_wkN] at what
  have given_ := asked_given shows (fits.called (itself_made said at_ sane) right good_ params_) hopes
  have body := Defeq.defeqDF (claims_given (type := fun {_} => kind (itself o text η) levels) kind_subst what (targets_fit right params_ fits.others) (cased_is (itself_made said at_ sane) right good_ params_ fits)) given_
  rw [Eliminator.caseFnType, gives_is said at_, goal_is said at_]
  exact ⟨Ctx.lam_congr (gives_right said at_ sane good takes.params takes.what case) body, body⟩
theorem taken_same (placed : said.Placed E) (at_ : said.At E η) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (takes : Takes E Γ text (itself o text η) levels ps into motive shown) (spots : E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps is' ⊣ (text.all s){levels}) {of' : Expr ζ ℓ n} (of_ : E[Γ] ⊢ of ≡ of' : kind (itself o text η) levels ps s is) : E[Γ] ⊢ taken (itself o text η) levels ps into motive shown s is of ≡ taken (itself o text η) levels ps into motive shown s is' of' : .app ((motive s).apps is) of := by
  rw [own_taken_is, own_taken_is]
  let F := elimination η levels ps into motive fun case => turned text η levels ps motive case (shown case)
  exact Defeq.recr (F₁ := F) (F₂ := F) (s := s) (is₁ := is) (is₂ := is') (args_same said at_ takes.params) rfl (predicates_right said at_ takes.params good) (sections_right said at_ takes.params good) rfl (by rw [show F.args.head = η from rfl, at_.block]; exact takes.allowed.recursed said placed)
    (fun s => by rw [motive_is said at_]; exact takes.what s) (fun s c => (turned_typed said at_ sane right good takes ⟨s, c⟩).1) (choices_same said at_) (by rw [show F.args.head = η from rfl, at_.block]; exact (spots_are said).mpr (all_are.mp spots).2) of_
/-- It computes at each case to what shows it there, given all the case holds and each of its own values taken apart. -/
theorem taken_computes (placed : said.Placed E) (at_ : said.At E η) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (takes : Takes E Γ text (itself o text η) levels ps into motive shown) (fits : Fits E Γ text (kinds (itself o text η) levels) levels ps case held held) :
    E[Γ] ⊢ taken (itself o text η) levels ps into motive shown case.1 (text.targets levels ps case (others held)) (made (itself o text η) levels ps case held) ≡ ((shown case).apps held).apps (onward text (itself o text η) levels ps into motive shown held) : text.due levels ps motive case held (made (itself o text η) levels ps case held) := by
  let F := elimination η levels ps into motive fun case => turned text η levels ps motive case (shown case)
  have head : F.args.head = η := rfl
  have args_ := args_same (η := η) said at_ takes.params
  have params := args_.params
  let fs : Fin (o.keeps case) → Expr ζ ℓ n := fun f => others held (o.field f)
  let xs : Fin (o.gives case + t.holds case) → Expr ζ ℓ n := fun j => posed o held (o.positive j)
  obtain ⟨kept_, owned_⟩ := (fits_are (o := o)).mp fits
  have fields : ∀ f, E[Γ] ⊢ fs f : ((E.get F.args.head).block.ctors case.1 case.2).ordinaryFieldExpr F.args.levels F.args.params fs f := fun f => (lies_is (η := η) said at_ (others held) f).symm ▸ kept_ f
  have a := fun s => (motive_is said at_ (s := s) (into := into) (motive := motive) (minors := fun case => turned text η levels ps motive case (shown case))) ▸ takes.what s
  have b : ∀ s c, E[Γ] ⊢ F.minor s c : F.caseFnType E s c := fun s c => (turned_typed said at_ sane right good takes ⟨s, c⟩).1
  have c : ∀ j, E[Γ] ⊢ xs j : ((E.get F.args.head).block.ctors case.1 case.2).positiveFieldExpr F.args fs j := fun j => (owned_is (ps := ps) (xs := others held) (j := j) said at_).symm ▸ owned_ _
  have allowed : (E.get F.args.head).block.RecAllowed E into := by rw [head, at_.block]; exact takes.allowed.recursed said placed
  have left := Eliminator.iotaLhs_hasType (F := F) (s := case.1) (c := case.2) sane (.id good) params args_.inputs (predicates_right said at_ takes.params good) (sections_right said at_ takes.params good) allowed a b (choices_same said at_) fields c
  have right_ := Eliminator.iotaRhs_hasType (F := F) (s := case.1) (c := case.2) sane good params args_.inputs (predicates_right said at_ takes.params good) (sections_right said at_ takes.params good) allowed a b (choices_same said at_) fields c
  have targets_ : F.targetIndices E case.1 case.2 fs = text.targets levels ps case (others held) := target_is (η := η) said at_
  have type_is : F.iotaType E case.1 case.2 fs xs = text.due levels ps motive case held (made (itself o text η) levels ps case held) := by rw [Eliminator.iotaType, targets_]; rfl
  have left_is : F.iotaLhs E case.1 case.2 fs xs = taken (itself o text η) levels ps into motive shown case.1 (text.targets levels ps case (others held)) (made (itself o text η) levels ps case held) := by rw [Eliminator.iotaLhs, targets_, own_taken_is]; rfl
  have hopes_ : ∀ own, F.iotaIH E case.1 case.2 fs xs (own_seat o own) = onward text (itself o text η) levels ps into motive shown held own := by
    intro own
    have lead_ : Subst.comp (fun p => (ps p).wkN (o.keeps case)) (Fin.append Subst.id (fs)) = ps := lead_once
    have vars_ : ∀ f, Subst.comp (vars o n case) (Fin.append Subst.id fs) (o.field f) = others held (o.field f) := fun f => (congrArg (Expr.subst _) vars_field).trans (Fin.append_right _ _ f)
    have aims_ := aims_subst (text := text) (levels := levels) (ps := fun p => (ps p).wkN (o.keeps case)) (xs := vars o n case) (own := own) (σ := Fin.append Subst.id (fs))
    rw [lead_, aims_kept said vars_] at aims_
    rw [Eliminator.iotaIH, field_is said at_, show xs (own_seat o own) = held (at_own own) from congrArg (posed o held) own_seat_is]; simp only; rw [own_seat_is]
    change Expr.subst (Subst.id.extend (held (at_own own))) (Expr.subst (Subst.lift (Fin.append Subst.id (fs))) (lifting_after _ _ _ _).value) = _
    rw [Expr.subst_subst, Subst.lift_comp_extend, Subst.comp_id, lifting_after_at.2, onward, arms_are]
    refine congrArg₂ Ctx.lam ?_ (congrArg Ctx.ofEntries (funext fun place => ?_))
    · simp only [Lifting.ofEliminator]
      rw [Eliminator.apply_subst, Eliminator.subst_subst, Eliminator.subst_subst, Eliminator.subst_subst, Subst.wk_comp_extend, own_taken_is, own_taken]
      have all_ : (Subst.wkN (o.keeps case)).comp ((Subst.wkN (t.arms case own)).comp (Subst.liftN (Fin.append Subst.id (fs)) (t.arms case own))) = (Subst.wkN (t.arms case own) : Subst ζ ℓ n _) := by
        rw [Subst.wkN_comp_liftN, ← Subst.comp_assoc, Subst.wkN_comp_append, Subst.id_comp]
      rw [all_, elimination_subst, show ps.comp (Subst.wkN (t.arms case own)) = fun p => (ps p).wkN _ from funext fun p => (Expr.wkN_eq_subst _ _).symm]
      simp only [wkN_out]
      refine congrArg₂ (Eliminator.apply _ _) (funext fun i => ?_) (Subst.extend_last _ _)
      exact (Expr.wk_subst_extend ..).trans (congrFun aims_ i)
    · rw [Expr.subst_subst, Subst.liftN_comp, given_subst, lead_]; exact arm_kept said vars_ place
  have opened := Eliminator.iotaRhs_lam_of_fields (F := F) (s := case.1) (c := case.2) (fs := fs) (xs := xs) sane (.id good) (by
      have := (turned_typed (minors := fun case => turned text η levels ps motive case (shown case)) said at_ sane right good takes case).2
      rwa [← gives_is (into := into) (minors := fun case => turned text η levels ps motive case (shown case)) said at_] at this) (by
      change turned text η levels ps motive case (shown case) = _
      rw [turned, ← gives_is (into := into) (minors := fun case => turned text η levels ps motive case (shown case)) said at_]) params
    (fun j => (Eliminator.field_congr (F₁ := F) (F₂ := F) sane good case.1 case.2 j rfl rfl params (predicates_same said at_ takes.params good) rfl a (choices_same said at_ case.1 case.2 j)).2 (sections_right said at_ takes.params good) allowed b (choices_same said at_)) fields c
  have opened_is : (((((shown case).wkN _).wkN _).apps (given_held o n case)).apps (given_hopes o n case)).subst (CtorSig.caseSubst ⟨o.keeps case, o.gives case + t.holds case⟩ fs xs (F.iotaIH E case.1 case.2 fs xs)) = ((shown case).apps held).apps (onward text (itself o text η) levels ps into motive shown held) := by
    rw [Expr.subst_apps, Expr.subst_apps, CtorSig.caseSubst, wkN_append, wkN_append, Expr.subst_id]
    have posed_ : ∀ one : o.Positive case, (given_at o n case one : Expr ζ ℓ _).subst (Fin.append (Fin.append Subst.id fs) (Fin.interleave xs (F.iotaIH E case.1 case.2 fs xs))) = posed o held one := fun one =>
      (Fin.append_right _ _ _).trans ((Fin.interleave_left _ _ (finSumFinEquiv one)).trans (congrArg (posed o held) (finSumFinEquiv.symm_apply_apply one)))
    refine congrArg₂ (fun held hopes => ((shown case).apps held).apps hopes) (funext (places_opened o (fun f => ?_) (fun value => ?_) fun own => ?_)) (funext fun own => ?_)
    · rw [given_field]; exact (Fin.append_left _ _ _).trans (Fin.append_right _ _ _)
    · exact (congrArg (Expr.subst _) (given_posed (.inl value))).trans (posed_ (.inl value))
    · exact (congrArg (Expr.subst _) (given_posed (.inr own))).trans (posed_ (.inr own))
    · exact ((Fin.append_right _ _ _).trans (Fin.interleave_right _ _ (own_seat o own))).trans (hopes_ own)
  rw [opened_is] at opened
  rw [type_is] at left right_ opened
  rw [left_is] at left
  have whole_ := claims_given (type := fun {_} => kind (itself o text η) levels) kind_subst (takes.what case.1) (targets_fit right takes.params fits.others) (made_same said at_ sane good takes.params fits)
  rcases takes.allowed.recursed said placed (E := E) with large | rfl
  · have := Defeq.iota (F := F) (s := case.1) (c := case.2) (by rw [head, at_.block]; exact large) params args_.inputs (predicates_right said at_ takes.params good) (sections_right said at_ takes.params good) a b (choices_same said at_) fields c (by rw [type_is]; exact whole_) (by rw [type_is, left_is]; exact left) (by rw [type_is]; exact right_)
    rw [type_is, left_is] at this
    exact this.trans opened
  · exact .proofIrrel whole_ left opened.right

/-! ### A type of one case, and what is taken of a value of it -/

omit said in
theorem projectible (single : t.single case.1 = true) : Projectible o.sig case.1 case.2 :=
  have alone := of_decide_eq_true single
  { ctor_unique := fun d => Fin.ext (by have := alone.1; have := d.isLt; have := case.2.isLt; simp only at *; omega)
    no_indices := by change IsEmpty (Fin (t.indices case.1)); rw [alone.2.2]; exact Fin.isEmpty
    enabled := by simpa using single }
omit said in
theorem parts_field (f : Fin (o.keeps case)) : parts (itself o text η) case of (at_field (o.field f)) = .proj f of := by
  rw [parts, show (itself o text η).place case _ = taken_at o case _ from rfl, taken_at, show t.turn case (at_field (o.field f)) = .inl (o.field f) from (t.turn case).apply_symm_apply _]; simp only
  rw [show o.fields case (o.field f) = .inl f from (o.fields case).apply_symm_apply _]
omit said in
theorem parts_posed (one : o.Positive case) : posed o (parts (itself o text η) case of) one = .proj (o.keeps case + seat o one) of := by
  cases one with
  | inl value =>
    change parts (itself o text η) case of (at_field (o.value value)) = _
    rw [parts, show (itself o text η).place case _ = taken_at o case _ from rfl, taken_at, show t.turn case (at_field (o.value value)) = .inl (o.value value) from (t.turn case).apply_symm_apply _]; simp only
    rw [show o.fields case (o.value value) = .inr value from (o.fields case).apply_symm_apply _]
  | inr own =>
    change parts (itself o text η) case of (at_own own) = _
    rw [parts, show (itself o text η).place case _ = taken_at o case _ from rfl, taken_at, show t.turn case (at_own own) = .inr own from (t.turn case).apply_symm_apply _]
omit said in
theorem parts_kept : (fun f => others (parts (itself o text η) case of) (o.field f)) = fun f : Fin (o.keeps case) => .proj f of := funext parts_field
/-- What is taken of equal values is equal, and fits the case. -/
theorem parts_fit (at_ : said.At E η) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (single : t.single case.1 = true) {is : Subst ζ ℓ (t.indices case.1) n} {of of' : Expr ζ ℓ n} (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (same : E[Γ] ⊢ of ≡ of' : kind (itself o text η) levels ps case.1 is) :
    Fits E Γ text (kinds (itself o text η) levels) levels ps case (parts (itself o text η) case of) (parts (itself o text η) case of') := by
  have same : E[Γ] ⊢ of ≡ of' : (args η levels ps).ind case.1 (projectible (o := o) single).indices := by rw [show (projectible (o := o) single).indices = is from no_spots single]; exact same
  have args_ := args_same (η := η) said at_ params
  refine (fits_are (o := o)).mpr ⟨fun f => ?_, fun one => ?_⟩
  · rw [parts_field, parts_field, ← lies_is said at_, parts_kept]; exact (projectible single).projTerm_congr sane f args_ same
  · have := (projectible (o := o) single).projPositive_congr sane (.id good) (finSumFinEquiv one) args_ same
    have type := owned_is (η := η) (levels := levels) (ps := ps) (xs := others (parts (itself o text η) case of)) (j := finSumFinEquiv one) said at_
    rw [show o.positive (finSumFinEquiv one) = one from finSumFinEquiv.symm_apply_apply one, parts_kept] at type
    rw [parts_posed, parts_posed, ← type]; exact this
/-- What is taken of a case is what it was given there. -/
theorem parts_compute (at_ : said.At E η) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (single : t.single case.1 = true) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (fits : Fits E Γ text (kinds (itself o text η) levels) levels ps case held held) (place : Fin (t.size case)) :
    ∃ T, E[Γ] ⊢ parts (itself o text η) case (made (itself o text η) levels ps case held) place ≡ held place : T := by
  obtain ⟨kept, owned⟩ := (fits_are (o := o)).mp fits
  have args_ := args_same (η := η) said at_ params
  have whole := fun field => (projectible (o := o) single).projection_ctor sane (.id good) field (a := args η levels ps) (fs := fun f => others held (o.field f)) (xs := fun j => posed o held (o.positive j)) args_.params args_.inputs (fun f => (lies_is (η := η) said at_ (others held) f).symm ▸ kept f) fun j => (owned_is (η := η) (xs := others held) (j := j) said at_).symm ▸ owned _
  have posed_ : ∀ one : o.Positive case, ∃ T, E[Γ] ⊢ posed o (parts (itself o text η) case (made (itself o text η) levels ps case held)) one ≡ posed o held one : T := fun one => by
    have := whole (.inr (finSumFinEquiv one))
    simp only [CtorSig.Field.index, Sum.elim_inr] at this
    rw [show o.positive (finSumFinEquiv one) = one from finSumFinEquiv.symm_apply_apply one] at this
    exact ⟨_, parts_posed (text := text) (η := η) one ▸ this⟩
  refine places_opened o (motive := fun place => ∃ T, E[Γ] ⊢ parts (itself o text η) case (made (itself o text η) levels ps case held) place ≡ held place : T) (fun f => ?_) (fun value => posed_ (.inl value)) (fun own => posed_ (.inr own)) place
  rw [parts_field]; exact ⟨_, whole (.inl f)⟩
/-- A value of a type of one case that holds none of these types is the case, given what is taken of it. -/
theorem parts_make (flat : o.deep = false) (at_ : said.At E η) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (lone : t.lone = true) (case : t.Case) {is : Subst ζ ℓ (t.indices case.1) n} (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (of_ : E[Γ] ⊢ of : kind (itself o text η) levels ps case.1 is) :
    E[Γ] ⊢ of ≡ made (itself o text η) levels ps case (parts (itself o text η) case of) : kind (itself o text η) levels ps case.1 is := by
  have single := Text.lone_single lone case.1
  have h : IsStructure o.sig case.1 case.2 := { projectible (o := o) single with
    no_recursive := fun j => by
      change (o.shape (o.positive j)).Nonrecursive
      generalize o.positive j = one
      cases one with
      | inl j => exact o.apart flat case j
      | inr own => exact (Text.lone_empty lone case).elim own
    eta := by simpa [flat] using lone }
  have fits := parts_fit said at_ sane good single params of_
  have made_ := made_same said at_ sane good params fits
  have args_ := args_same (η := η) said at_ params
  have rebuilt : h.rebuildTerm (args η levels ps) of = made (itself o text η) levels ps case (parts (itself o text η) case of) := by
    change _ = own_made η levels ps case _
    rw [own_made]; exact congrArg₂ (IndArgs.ctor (args η levels ps) case.1 case.2) parts_kept.symm (funext fun j => ((parts_posed _).trans (by rw [seat_is])).symm)
  have spots : h.indices = is := no_spots single
  have := Defeq.etaStruct (E := E) (Γ := Γ) (maj := of) (a := args η levels ps) (is := h.indices) h args_.params args_.inputs (by rw [spots]; exact of_) (by rw [rebuilt, spots, show is = text.targets levels ps case (others (parts (itself o text η) case of)) from no_spots single]; exact made_)
  rw [rebuilt, spots] at this
  exact this.symm
/-- What an environment declares as such types stands for them there. -/
theorem itself_stands (placed : said.Placed E) (at_ : said.At E η) (sane : E ⊢ ok) (right : text.Right E) : (itself o text η).Stands E text where
  toMade := itself_made said at_ sane
  right := right
  taken_same good takes spots same := taken_same said placed at_ sane right good takes spots same
  taken_computes good takes := taken_computes said placed at_ sane right good takes
  parts_fit good single params same := parts_fit said at_ sane good single params same
  parts_compute := parts_compute said at_ sane
  parts_make {_ _ _ _ _ case _ _} good lone := parts_make said placed.flat at_ sane good lone case
end

/-! ### In a larger environment -/

theorem Text.Right.map {ζ' : Sigs} {E' : Env ζ'} (right : text.Right E) (pre : Env.Prefix E E') : (text.map pre.sigs).Right E' := by
  have fields : ∀ case count low, (text.map pre.sigs).params ++ (text.map pre.sigs).fields case count low = (text.params ++ text.fields case count low).map pre.sigs := fun case count low => by simp [Text.map, Text.fields]
  have reach : ∀ case own count low, (text.map pre.sigs).reach case own count low = (text.reach case own count low).map pre.sigs := fun case own count low => by simp [Text.map, Text.reach]
  have fits : ∀ {n s : Nat} {Γ : Ctx ζ t.levels 0 n} {Δ : Ctx ζ t.levels 0 s} {σ : Subst ζ t.levels s n}, E[Γ] ⊢ σ ⊣ Δ → E'[Γ.map pre.sigs] ⊢ (fun v => (σ v).map pre.sigs) ⊣ Δ.map pre.sigs := fun fit v => by
    have := (fit v).map pre
    rwa [Expr.map_subst, ← Ctx.get_map] at this
  have row : ∀ {a b n : Nat} {σ : Subst ζ t.levels a n} {τ : Subst ζ t.levels b n}, (fun v => (Fin.append σ τ v).map pre.sigs) = Fin.append (fun v => (σ v).map pre.sigs) fun v => (τ v).map pre.sigs := funext fun v => by induction v using Fin.addCases <;> simp
  exact {
    params := right.params.map pre
    indices := fun s => (right.indices s).map pre
    field := fun case place => by rw [fields]; exact (right.field case place).map pre
    arms := fun case own place => by rw [fields, reach, ← Ctx.map_append]; exact (right.arms case own place).map pre
    aims := fun case own => by
      have := fits (right.aims case own)
      rw [row, Ctx.map_append, ← fields, ← reach] at this
      rw [show (text.map pre.sigs).all (t.of case own) = (text.all (t.of case own)).map pre.sigs by simp [Text.all, Text.map]]; exact this
    targets := fun case => by
      have := fits (right.targets case)
      rw [row, ← fields] at this
      rw [show (text.map pre.sigs).all case.1 = (text.all case.1).map pre.sigs by simp [Text.all, Text.map]]; exact this
    below := right.below
    arms_below := right.arms_below
    above := right.above }
theorem _root_.Language.Kernel.Only.map {ζ' : Sigs} {n m : Nat} {f : Fin n → Fin m} {e : Expr ζ ℓ m} (only : Only f e) (within : ζ ≤ ζ') : Only f (e.map within) := by
  have := congrArg (Expr.map within) only
  rwa [Expr.map_subst, Expr.map_subst, out_map] at this
theorem seen_arm_map {ζ' : Sigs} {within : ζ ≤ ζ'} {own : Fin (t.holds case)} {count : Nat} {low : t.ahead case own ≤ count} {place : Fin (t.arms case own)} : Text.seen_arm (text.map within) case own count low place = (Text.seen_arm text case own count low place).map within := by
  have front_ : Subst.map within (Text.front case own low : Subst ζ t.levels _ _) = Text.front case own low := funext fun v => by induction v using Fin.addCases <;> simp [Text.front, given]
  rw [Text.seen_arm, Text.seen_arm, Expr.map_subst, Subst.map_liftN, front_]; rfl
theorem seen_aim_map {ζ' : Sigs} {within : ζ ≤ ζ'} {own : Fin (t.holds case)} {count : Nat} {low : t.ahead case own ≤ count} (i : Fin (t.params + t.indices (t.of case own))) : Text.seen_aim (text.map within) case own count low i = (Text.seen_aim text case own count low i).map within := by
  have front_ : Subst.map within (Text.front case own low : Subst ζ t.levels _ _) = Text.front case own low := funext fun v => by induction v using Fin.addCases <;> simp [Text.front, given]
  induction i using Fin.addCases with
  | left p => rw [Text.seen_aim, Text.seen_aim, Fin.append_left, Fin.append_left]; rfl
  | right i => rw [Text.seen_aim, Text.seen_aim, Fin.append_right, Fin.append_right, Expr.map_subst, Subst.map_liftN, front_]; rfl
def Opening.Said.map {ζ' : Sigs} (said : o.Said text) (within : ζ ≤ ζ') : o.Said (text.map within) where
  params := said.params.map within
  param_is p := by change (text.params.map within).get _ = _; rw [Ctx.get_map, Ctx.get_map, said.param_is, Expr.map_subst]; rfl
  free_is i := by change (text.params.map within).get _ = _; rw [Ctx.get_map, said.free_is]; rfl
  indices s i := by change Only _ (((text.indices s).map within).proj i); rw [← Ctx.map_proj]; exact (said.indices s i).map within
  field case f := (said.field case f).map within
  itself s := (said.itself s).map within
  given case j := (said.given case j).map within
  value case j := by
    have := congrArg (Expr.map within) (said.value case j)
    rw [Expr.map_subst, given_over_map, PosField.map_subst (ι := o.sig)] at this
    refine Eq.trans (congrArg (Expr.subst · _) (funext fun v => ?_)) (this.trans (congrArg (given_over _ _) (funext fun s => ?_)))
    rotate_left
    · rw [Expr.map_subst, Subst.map_liftN]; rfl
    induction v using Fin.addCases <;> simp [Branching.given]
  arm case own place := by rw [seen_arm_map]; exact (said.arm case own place).map within
  aim case own i := by rw [seen_aim_map]; exact (said.aim case own i).map within
  target case i := (said.target case i).map within
theorem Opening.Said.block_map {ζ' : Sigs} (said : o.Said text) (within : ζ ≤ ζ') : said.block.map within = (said.map within).block := by
  simp only [Opening.Said.block, Inductive.map, Ctor.map, Field.map]
  congr 1
  · funext s; simp only [Opening.Said.seen_indices, Ctx.ofEntries_map, Expr.map_subst, out_map, Ctx.map_proj]; rfl
  · funext s c; congr 1
    · funext f; rw [Expr.map_subst, out_map]; rfl
    · funext j
      generalize o.positive (case := ⟨s, c⟩) j = one
      cases one with
      | inl => rfl
      | inr own =>
        refine (field_after_map (ι := o.sig)).trans ?_
        refine congrArg₂ (fun types field => field_after _ types _ field) (funext fun place => ?_) (congrArg PosField.leaf (funext fun i => ?_))
        · rw [Expr.map_subst, out_map, seen_arm_map]
        · refine (Expr.map_subst ..).trans ?_; rw [out_map, seen_aim_map]
    · funext i; rw [Expr.map_subst, out_map]; rfl
theorem Opening.Said.Placed.map {ζ' : Sigs} {E' : Env ζ'} {said : o.Said text} (placed : said.Placed E) (pre : Env.Prefix E E') : (said.map pre.sigs).Placed E' where
  flat := placed.flat
  right case j := by
    have := (placed.right case j).map pre
    rw [said.block_map] at this
    rw [show (said.map pre.sigs).params ++ (said.map pre.sigs).seen_fields case _ (Nat.le_refl _) = (said.params ++ said.seen_fields case _ (Nat.le_refl _)).map pre.sigs by
      rw [Ctx.map_append, Opening.Said.seen_fields, Opening.Said.seen_fields, Ctx.ofEntries_map]
      refine congrArg (_ ++ Ctx.ofEntries ·) (funext fun f => ?_)
      rw [Expr.map_subst, out_map]; rfl]
    exact this
  below case j := by rw [← said.block_map]; exact (PosField.level_map pre _ _ _).symm ▸ placed.below case j
theorem Opening.Said.At.map {ζ' : Sigs} {E' : Env ζ'} {said : o.Said text} (at_ : said.At E η) (pre : Env.Prefix E E') : (said.map pre.sigs).At E' (η.map pre.sigs) where
  block := by rw [Env.get_map pre, Entry.block_map, at_.block]; exact said.block_map _
  told := at_.told.imp_right fun told s => (congrArg (Expr.map pre.sigs) (told s)).trans (own_kind_map pre.sigs)
/-- What an environment declares as such types, well said there, stands for them there and in each larger one. -/
theorem itself_stays (said : o.Said text) (placed : said.Placed E) (at_ : said.At E η) (right : text.Right E) : (itself o text η).Stays E text where
  there {ζ' _} pre sane := by
    have there := itself_stands (η := η.map pre.sigs) (said.map pre.sigs) (placed.map pre) (at_.map pre) sane (right.map pre)
    have is : (itself o text η).map pre.sigs = itself o (text.map pre.sigs) (η.map pre.sigs) := by
      have : (fun {ζ'' : Sigs} (more : ζ' ≤ ζ'') {ℓ n : Nat} => own_taken (ℓ := ℓ) (n := n) (text.map (pre.sigs.trans more)) (η.map (pre.sigs.trans more))) = fun {ζ''} more {_ _} => own_taken ((text.map pre.sigs).map more) ((η.map pre.sigs).map more) := by
        funext _ more _ _; rw [Text.map_map]; rfl
      unfold Realised.map itself; congr 1
    rwa [is]
#print axioms itself_stays

end Branching
end Language.Kernel
