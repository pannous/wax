/- Each word of a type at some levels, with others put for the level parameters of these, is the word at what the levels become. -/
import equality_stands
import branches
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
namespace Branching
variable {t : Branching} {text : t.Text ζ} {η : Head ζ (.inductive t.sig)} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {of one : Expr ζ ℓ n} {shown : t.Case → Expr ζ ℓ n} {s : Fin t.sorts} {case : t.Case} {held : Fin (t.size case) → Expr ζ ℓ n} {is : Subst ζ ℓ (t.indices s) n}
theorem args_instL : (args η levels ps){put_} = args η (fun p => (levels p){put_}) fun p => (ps p){put_} := by simp only [args, ← IndArgs.instL_eq, IndArgs.instL]; congr 1; exact Chain.none_is
@[simp] theorem kind_instL : (kind η levels ps s is){put_} = kind η (fun p => (levels p){put_}) (fun p => (ps p){put_}) s fun i => (is i){put_} := by rw [kind, IndArgs.ind_instL, args_instL]; rfl
@[simp] theorem made_instL : (made η levels ps case held){put_} = made η (fun p => (levels p){put_}) (fun p => (ps p){put_}) case fun place => (held place){put_} := by rw [made, IndArgs.ctor_instL, args_instL]; rfl
theorem elimination_instL : (elimination η levels ps into motive shown){put_} = elimination η (fun p => (levels p){put_}) (fun p => (ps p){put_}) (into{put_}) (fun s => (motive s){put_}) fun case => (shown case){put_} := by
  change Eliminator.instL _ _ = _
  simp only [elimination, Eliminator.instL, args_instL]; congr 1
  any_goals exact Chain.none_is
  exact funext fun s => funext fun c => funext fun own => choice_after_instL
@[simp] theorem given_held_instL (place : Fin (t.size case)) : (given_held n case place : Expr ζ ℓ _){put_} = given_held n case place := by unfold given_held; split <;> rfl
@[simp] theorem all_instL : ((text.all s){levels}){put_} = (text.all s){fun p => (levels p){put_}} := by simp
@[simp] theorem type_word_instL : (type_word text η levels s){put_} = type_word text η (fun p => (levels p){put_}) s := by simp [type_word]; rfl
@[simp] theorem called_instL : (called text η levels ps s is){put_} = called text η (fun p => (levels p){put_}) (fun p => (ps p){put_}) s fun i => (is i){put_} := by
  rw [called, Expr.instL_apps, Expr.instL_wkClosed, type_word_instL]
  exact congrArg _ (funext fun place => by change (Fin.append ps is place){put_} = _; induction place using Fin.addCases <;> simp)
theorem lies_instL {xs : Subst ζ ℓ (t.fields case) n} {field : Fin (t.fields case)} : (text.lies levels ps xs field){put_} = text.lies (fun p => (levels p){put_}) (fun p => (ps p){put_}) (fun p => (xs p){put_}) field := by
  simp [Text.lies, given]; rfl
theorem aims_instL {xs : Subst ζ ℓ (t.fields case) n} {own : Fin (t.holds case)} : (fun i => (text.aims levels ps xs own i){put_}) = text.aims (fun p => (levels p){put_}) (fun p => (ps p){put_}) (fun p => (xs p){put_}) own := funext fun i => by
  simp [Text.aims, given]; rfl
theorem given_instL {k count : Nat} {xs : Subst ζ ℓ k n} {low : count ≤ k} : (fun v => (given ps xs low v){put_}) = given (fun p => (ps p){put_}) (fun p => (xs p){put_}) low := funext fun v => by
  induction v using Fin.addCases <;> simp [given]
theorem arms_instL {xs : Subst ζ ℓ (t.fields case) n} {own : Fin (t.holds case)} : (text.arms levels ps xs own){put_} = text.arms (fun p => (levels p){put_}) (fun p => (ps p){put_}) (fun p => (xs p){put_}) own := by
  rw [Text.arms, Ctx.instL_substN, Ctx.instL_instL]
  exact congrArg (Ctx.substN · _ _) (given_instL put_)
theorem branch_instL {xs : Subst ζ ℓ (t.fields case) n} {own : Fin (t.holds case)} : (text.branch (calls text η levels) levels ps xs own){put_} = text.branch (calls text η fun p => (levels p){put_}) (fun p => (levels p){put_}) (fun p => (ps p){put_}) (fun p => (xs p){put_}) own := by
  rw [Text.branch, Ctx.pi_instL, arms_instL]
  exact congrArg (Ctx.pi · _) ((called_instL put_).trans (congrArg₂ (called text _ _ · _ ·) (funext fun _ => Expr.wkN_instL ..) (aims_instL put_)))
theorem targets_instL {xs : Subst ζ ℓ (t.fields case) n} : (fun i => (text.targets levels ps case xs i){put_}) = text.targets (fun p => (levels p){put_}) (fun p => (ps p){put_}) case fun p => (xs p){put_} := funext fun i => by
  simp [Text.targets]; rfl
theorem lying_instL {xs : Subst ζ ℓ (t.fields case) n} {place : Fin (t.size case)} : (text.lying η levels ps xs place){put_} = text.lying η (fun p => (levels p){put_}) (fun p => (ps p){put_}) (fun p => (xs p){put_}) place := by
  unfold Text.lying
  split
  · exact lies_instL put_
  · exact branch_instL put_
theorem seen_instL {place : Nat} : (fun before => (seen n case place before : Expr ζ ℓ _){put_}) = seen n case place := funext fun before => by unfold seen; split <;> rfl
theorem entries_instL : (text.entries η levels case){put_} = text.entries η (fun p => (levels p){put_}) case := by
  rw [Text.entries, Ctx.ofEntries_instL]
  refine congrArg Ctx.ofEntries (funext fun place => ?_)
  exact (lying_instL put_).trans (congrArg (fun xs => text.lying η _ _ xs place) (seen_instL put_))
@[simp] theorem held_at_instL : (text.held_at η levels case ps){put_} = text.held_at η (fun p => (levels p){put_}) case fun p => (ps p){put_} := by simp [Text.held_at, entries_instL]; rfl
@[simp] theorem case_word_instL : (case_word text η levels case){put_} = case_word text η (fun p => (levels p){put_}) case := by
  simp [case_word, Text.whole]
@[simp] theorem cased_instL : (cased text η levels ps case held){put_} = cased text η (fun p => (levels p){put_}) (fun p => (ps p){put_}) case fun place => (held place){put_} := by simp [cased]; rfl
theorem spots_instL : (text.spots levels ps s){put_} = text.spots (fun p => (levels p){put_}) (fun p => (ps p){put_}) s := by simp [Text.spots]; rfl
theorem claims_instL : (text.claims levels ps into s (called text η levels)){put_} = text.claims (fun p => (levels p){put_}) (fun p => (ps p){put_}) (into{put_}) s (called text η fun p => (levels p){put_}) := by
  rw [Text.claims, Ctx.pi_instL, spots_instL]
  exact congrArg (Ctx.pi · _) (congrArg (Expr.forallE · _) ((called_instL put_).trans (congrArg₂ (called text _ _ · s ·) (funext fun _ => Expr.wkN_instL ..) rfl)))
theorem hoped_instL {own : Fin (t.holds case)} : (text.hoped levels ps motive case held own){put_} = text.hoped (fun p => (levels p){put_}) (fun p => (ps p){put_}) (fun s => (motive s){put_}) case (fun place => (held place){put_}) own := by
  rw [Text.hoped, Ctx.pi_instL, arms_instL, Expr.instL_app, Expr.instL_apps, reached_instL, Expr.wkN_instL]; exact congrArg (fun is => Ctx.pi (Expr.app (Expr.apps _ is) _) _) (aims_instL put_)
theorem due_instL {whole : Expr ζ ℓ n} : (text.due levels ps motive case held whole){put_} = text.due (fun p => (levels p){put_}) (fun p => (ps p){put_}) (fun s => (motive s){put_}) case (fun place => (held place){put_}) (whole{put_}) :=
  (congrArg (Expr.app · _) (Expr.instL_apps ..)).trans (congrArg (fun is => Expr.app (Expr.apps _ is) _) (targets_instL put_))
theorem asked_instL : (asked text η levels ps motive case){put_} = asked text η (fun p => (levels p){put_}) (fun p => (ps p){put_}) (fun s => (motive s){put_}) case := by
  simp [asked, hoped_instL, due_instL]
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
    · exact (kind_instL put_).trans (congrArg₂ (kind η _ · _ ·) (funext fun p => (Expr.wkN_instL ..).trans (congrArg (Expr.wkN · _) (congrFun far p))) is)
    · refine (congrArg (Expr.app · _) (Expr.instL_apps ..)).trans (congrArg (Expr.app · _) (congrArg₂ Expr.apps ?_ (funext fun i => ?_)))
      · exact (Expr.instL_wk ..).trans (congrArg Expr.wk ((Expr.wkN_instL ..).trans (congrArg (Expr.wkN · _) (Expr.wkN_instL ..))))
      · exact (Expr.instL_wk ..).trans (congrArg Expr.wk (congrFun is i))
theorem turned_instL : (turned text η levels ps motive case one){put_} = turned text η (fun p => (levels p){put_}) (fun p => (ps p){put_}) (fun s => (motive s){put_}) case (one{put_}) := by
  rw [turned, turned, Ctx.lam_instL, Text.gives, Ctx.instL_append]
  refine congrArg₂ Ctx.lam ?_ (congrArg₂ (· ++ ·) (by simp; rfl) ((Lifting.tele_instL put_ _).trans (congrArg Lifting.tele (funext fun _ => lifted_instL put_))))
  simp only [Expr.instL_apps, Expr.wkN_instL]
  exact congrArg₂ (fun held hopes => Expr.apps (Expr.apps _ held) hopes) (funext (given_held_instL put_)) rfl
theorem taken_instL : (taken text η levels ps into motive shown s is of){put_} = taken text η (fun p => (levels p){put_}) (fun p => (ps p){put_}) (into{put_}) (fun s => (motive s){put_}) (fun case => (shown case){put_}) s (fun i => (is i){put_}) (of{put_}) := by
  rw [taken, Eliminator.apply_instL, elimination_instL, taken]
  exact congrArg (fun shown => Eliminator.apply (elimination _ _ _ _ _ shown) _ _ _) (funext fun _ => turned_instL put_)
theorem recursor_instL : (recursor text η levels into s){put_} = recursor text η (fun p => (levels p){put_}) (into{put_}) s := by
  have goals_ : (text.goals η levels into){put_} = text.goals η (fun p => (levels p){put_}) (into{put_}) := by
    rw [Text.goals, Ctx.instL_append, Ctx.ofTypes_instL]
    exact congrArg₂ (fun (a : Ctx ζ ℓ' 0 t.params) (b : Ctx ζ ℓ' t.params _) => a ++ b) (Ctx.instL_instL ..) (congrArg Ctx.ofTypes (funext fun s => claims_instL put_))
  have shared_ : (shared text η levels into){put_} = shared text η (fun p => (levels p){put_}) (into{put_}) := by
    rw [shared, Ctx.instL_append, goals_, Ctx.ofTypes_instL]
    exact congrArg (_ ++ Ctx.ofTypes ·) (funext fun at_ => asked_instL put_)
  rw [recursor, Ctx.lam_instL]
  refine congrArg₂ Ctx.lam ((taken_instL put_).trans ?_) ?_
  · have far : ∀ v : Fin (t.params + t.sorts + t.total), (Shares.within (t := t) (.var : Shares t ζ ℓ _) (t.indices s) v){put_} = Shares.within (t := t) .var (t.indices s) v := fun v => (Expr.instL_wk ..).trans (congrArg Expr.wk (Expr.wkN_instL ..))
    congr 1 <;> exact funext fun _ => far _
  · exact congrArg₂ Tele.snoc ((Ctx.instL_append ..).trans (congrArg₂ (· ++ ·) shared_ (spots_instL put_))) ((called_instL put_).trans (congrArg₂ (called text η _ · s ·) (funext fun _ => Expr.wkN_instL ..) rfl))
end Branching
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
