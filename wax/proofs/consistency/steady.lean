/- Each word of a type at some levels, with others put for the level parameters of these, is the word at what the levels become. -/
import equality_stands
import templates
import texts
namespace Language.Kernel
open Metalean

variable {ζ : Sigs} {ℓ ℓ' n : Nat} (put_ : Param ℓ → Metalean.Level ℓ')
theorem untyped_instL : (untyped : Expr ζ ℓ n){put_} = untyped := by simp [untyped]
theorem levels_instL {count : Nat} {levels : List (Metalean.Level ℓ)} : (fun place => (by_place count levels place){put_}) = by_place count (levels.map (·{put_})) := by
  funext place; simp only [by_place, List.getElem?_map]; cases levels[place.val]? <;> simp
theorem named_instL {names : List String} {levels : List (Metalean.Level ℓ)} : (fun name => (by_name names levels name){put_}) = by_name names (levels.map (·{put_})) := by
  funext name; simp only [by_name, List.getElem?_map]; cases levels[names.idxOf name]? <;> simp
namespace Chain
variable {chain : Chain} {η : Head ζ (.inductive chain.sig)} {levels : Fin chain.levels → Metalean.Level ℓ} {into : Metalean.Level ℓ} {motive of : Expr ζ ℓ n} {minors : Fin chain.cases → Expr ζ ℓ n} {case : Fin chain.cases}
theorem args_instL : (args η levels : IndArgs ζ ℓ n chain.sig){put_} = args η fun p => (levels p){put_} := by simp only [args, ← IndArgs.instL_eq, IndArgs.instL]; congr 1 <;> exact none_is
@[simp] theorem kind_instL : (kind η levels : Expr ζ ℓ n){put_} = kind η fun p => (levels p){put_} := by rw [kind, IndArgs.ind_instL, args_instL]; exact congrArg _ none_is
@[simp] theorem made_instL {held : Fin (chain.holds case).toNat → Expr ζ ℓ n} : (made η levels case held){put_} = made η (fun p => (levels p){put_}) case fun i => (held i){put_} := by
  rw [made, IndArgs.ctor_instL, args_instL]; exact congrArg (fun f => IndArgs.ctor (args η _) 0 case f _) none_is
@[simp] theorem word_instL : (word η levels case : Expr ζ ℓ n){put_} = word η (fun p => (levels p){put_}) case := by unfold word; split <;> simp
@[simp] theorem asked_instL : (asked η levels motive case){put_} = asked η (fun p => (levels p){put_}) (motive{put_}) case := by unfold asked; split <;> simp
theorem elimination_instL : (elimination η levels into motive minors){put_} = elimination η (fun p => (levels p){put_}) (into{put_}) (motive{put_}) fun case => (minors case){put_} := by
  change Eliminator.instL _ _ = _
  simp only [elimination, Eliminator.instL, args_instL]; congr 1 <;> exact none_is
@[simp] theorem taken_instL : (taken η levels into motive minors of){put_} = taken η (fun p => (levels p){put_}) (into{put_}) (motive{put_}) (fun case => (minors case){put_}) (of{put_}) := by
  rw [taken, Eliminator.apply_instL, elimination_instL]; exact congrArg (fun f => Eliminator.apply _ _ f _) none_is
@[simp] theorem recursor_instL : (recursor η levels into : Expr ζ ℓ n){put_} = recursor η (fun p => (levels p){put_}) (into{put_}) := by simp [recursor, over, telescope]
variable {letters : Nat} {η : Head ζ (.inductive (lettered letters).sig)}
@[simp] theorem texts_instL : (texts η : Expr ζ ℓ n){put_} = texts η := (kind_instL put_).trans (congrArg _ none_is)
@[simp] theorem spelled_instL {text : List (Fin letters)} : (spelled η text : Expr ζ ℓ n){put_} = spelled η text := by
  induction text with
  | nil => exact (made_instL put_).trans (congrArg₂ (fun levels held => made η levels (Fin.mk 0 (Nat.succ_pos letters)) held) none_is (funext fun i => i.elim0))
  | cons letter rest ih => exact (made_instL put_).trans (congrArg₂ (fun levels held => made η levels letter.succ held) none_is (funext fun _ => ih))
end Chain
namespace Template
variable {t : Template} {text : t.Text ζ} {η : Head ζ (.inductive t.sig)} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive of : Expr ζ ℓ n} {minors : Fin t.cases → Expr ζ ℓ n} {case : Fin t.cases}
theorem args_instL : (args η levels ps){put_} = args η (fun p => (levels p){put_}) fun p => (ps p){put_} := by simp only [args, ← IndArgs.instL_eq, IndArgs.instL]; congr 1; exact Chain.none_is
@[simp] theorem kind_instL : (kind η levels ps){put_} = kind η (fun p => (levels p){put_}) fun p => (ps p){put_} := by rw [kind, IndArgs.ind_instL, args_instL]; exact congrArg _ Chain.none_is
@[simp] theorem made_instL {xs : Subst ζ ℓ (t.params + t.fields case) n} {held : Expr ζ ℓ n} : (made η levels case xs held){put_} = made η (fun p => (levels p){put_}) case (fun v => (xs v){put_}) (held{put_}) := by rw [made, IndArgs.ctor_instL, args_instL]; rfl
theorem elimination_instL : (elimination η levels ps into motive minors){put_} = elimination η (fun p => (levels p){put_}) (fun p => (ps p){put_}) (into{put_}) (motive{put_}) fun case => (minors case){put_} := by
  change Eliminator.instL _ _ = _
  simp only [elimination, Eliminator.instL, args_instL]; congr 1 <;> exact Chain.none_is
@[simp] theorem taken_instL : (taken η levels ps into motive minors of){put_} = taken η (fun p => (levels p){put_}) (fun p => (ps p){put_}) (into{put_}) (motive{put_}) (fun case => (minors case){put_}) (of{put_}) := by
  rw [taken, Eliminator.apply_instL, elimination_instL]; exact congrArg (fun f => Eliminator.apply _ _ f _) Chain.none_is
@[simp] theorem type_word_instL : (type_word text η levels){put_} = type_word text η fun p => (levels p){put_} := by simp [type_word]
@[simp] theorem called_instL : (called text η levels ps){put_} = called text η (fun p => (levels p){put_}) fun p => (ps p){put_} := by simp [called]; rfl
@[simp] theorem case_word_instL : (case_word text η levels case){put_} = case_word text η (fun p => (levels p){put_}) case := by
  rw [case_word, Ctx.lam_instL, Ctx.instL_instL, case_word]
  refine congrArg (fun e => Ctx.lam e _) ?_
  split
  · simp; rfl
  · simp
@[simp] theorem cased_instL {xs : Subst ζ ℓ (t.params + t.fields case) n} {held : Expr ζ ℓ n} : (cased text η levels case xs held){put_} = cased text η (fun p => (levels p){put_}) case (fun v => (xs v){put_}) (held{put_}) := by
  unfold cased; split <;> simp <;> rfl
@[simp] theorem tells_instL {xs : Subst ζ ℓ (t.params + t.fields case) n} : (tells text η levels motive case xs){put_} = tells text η (fun p => (levels p){put_}) (motive{put_}) case fun v => (xs v){put_} := by
  unfold tells; split
  · simp; rfl
  · simp
theorem asked_instL : (asked text η levels ps motive case){put_} = asked text η (fun p => (levels p){put_}) (fun p => (ps p){put_}) (motive{put_}) case := by
  simp only [asked, Ctx.pi_instL, tells_instL]
  refine congrArg₂ (fun e Γ => Ctx.pi e Γ) (congrArg₂ (fun motive xs => tells text η _ motive case xs) (by simp) ?_) ?_
  · exact Subst.instL_liftN put_ ps (t.fields case)
  · simp only [Text.at]; simp; rfl
theorem recursor_instL : (recursor text η levels into){put_} = recursor text η (fun p => (levels p){put_}) (into{put_}) := by
  have shared_ : (shared text η levels into){put_} = shared text η (fun p => (levels p){put_}) (into{put_}) := by
    simp only [shared, Ctx.instL_append]
    refine congrArg₂ (fun (a : Ctx ζ ℓ' 0 (t.params + 1)) (b : Ctx ζ ℓ' (t.params + 1) _) => a ++ b) ?_ ?_
    · simp
    · rw [Ctx.ofTypes_instL]; exact congrArg Ctx.ofTypes (funext fun case => asked_instL put_)
  simp only [recursor, Ctx.lam_instL, shared_]; simp; rfl
end Template
namespace Equals
variable {η : Head ζ (.inductive Eq.sig)} {l into : Metalean.Level ℓ} {T a b P m h : Expr ζ ℓ n}
theorem args_instL : (args η l T a){put_} = args η (l{put_}) (T{put_}) (a{put_}) := by
  simp only [args, ← IndArgs.instL_eq, IndArgs.instL]; congr 1
  · funext i; obtain rfl := Fin.eq_zero i; rfl
  · funext i; match i with | 0 => rfl | 1 => rfl
  · exact none_is
theorem one_instL {b : Expr ζ ℓ n} : (![b]){put_} = ![b{put_}] := by funext i; obtain rfl := Fin.eq_zero i; rfl
@[simp] theorem kind_instL : (kind η l T a b){put_} = kind η (l{put_}) (T{put_}) (a{put_}) (b{put_}) := by rw [kind, IndArgs.ind_instL, args_instL]; exact congrArg _ (one_instL put_)
@[simp] theorem itself_instL : (itself η l T a){put_} = itself η (l{put_}) (T{put_}) (a{put_}) := by rw [itself, IndArgs.ctor_instL, args_instL]; exact congrArg₂ _ none_is none_is
theorem elimination_instL : (elimination η l into T a P m){put_} = elimination η (l{put_}) (into{put_}) (T{put_}) (a{put_}) (P{put_}) (m{put_}) := by
  change Eliminator.instL _ _ = _
  simp only [elimination, Eliminator.instL, args_instL]; congr 1
  · exact none_is
  · exact none_is
  · exact none_is
  · funext _ _ j; exact j.elim0
@[simp] theorem carried_instL : (carried η l into T a P m b h){put_} = carried η (l{put_}) (into{put_}) (T{put_}) (a{put_}) (P{put_}) (m{put_}) (b{put_}) (h{put_}) := by
  rw [carried, Eliminator.apply_instL, elimination_instL]; exact congrArg (fun f => Eliminator.apply _ _ f _) (one_instL put_)
@[simp] theorem type_word_instL : (type_word η l){put_} = type_word η (l{put_}) := by simp [type_word, over_type]
@[simp] theorem case_word_instL : (case_word η l){put_} = case_word η (l{put_}) := by simp [case_word, over_case]
@[simp] theorem recursor_word_instL : (recursor_word η l into){put_} = recursor_word η (l{put_}) (into{put_}) := by simp [recursor_word, over_all, over_rule, over_case, aim, called, made]
end Equals
end Language.Kernel
