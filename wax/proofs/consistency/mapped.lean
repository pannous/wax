/- Each word of a type stays the same word where the environment is larger. -/
import equality_stands
import branches
import texts
import quotients
namespace Language.Kernel
open Metalean

variable {ζ ζ' : Sigs} {ℓ n : Nat} (within : ζ ≤ ζ')
theorem untyped_map : (untyped : Expr ζ ℓ n).map within = untyped := by simp [untyped]
namespace Chain
variable {chain : Chain} {η : Head ζ (.inductive chain.sig)} {levels : Fin chain.levels → Metalean.Level ℓ} {into : Metalean.Level ℓ} {motive of type start : Expr ζ ℓ n} {minors step : Fin chain.cases → Expr ζ ℓ n} {case : Fin chain.cases}
theorem args_map : (args η levels : IndArgs ζ ℓ n chain.sig).map within = args (η.map within) levels := by simp only [args, IndArgs.map]; congr 1 <;> exact none_is
@[simp] theorem kind_map : (kind η levels : Expr ζ ℓ n).map within = kind (η.map within) levels := by rw [kind, IndArgs.ind_map, args_map]; exact congrArg _ none_is
@[simp] theorem made_map {held : Fin (chain.holds case).toNat → Expr ζ ℓ n} : (made η levels case held).map within = made (η.map within) levels case fun i => (held i).map within := by
  rw [made, IndArgs.ctor_map, args_map]; exact congrArg (fun f => IndArgs.ctor (args (η.map within) levels) 0 case f _) none_is
theorem elimination_map : (elimination η levels into motive minors).map within = elimination (η.map within) levels into (motive.map within) fun case => (minors case).map within := by
  simp only [elimination, Eliminator.map, args_map]; congr 1 <;> exact none_is
@[simp] theorem taken_map : (taken η levels into motive minors of).map within = taken (η.map within) levels into (motive.map within) (fun case => (minors case).map within) (of.map within) := by
  rw [taken, Eliminator.apply_map, elimination_map]; exact congrArg (fun f => Eliminator.apply _ _ f _) none_is
@[simp] theorem word_map : (word η levels case : Expr ζ ℓ n).map within = word (η.map within) levels case := by unfold word; split <;> simp
@[simp] theorem asked_map : (asked η levels motive case).map within = asked (η.map within) levels (motive.map within) case := by unfold asked; split <;> simp
@[simp] theorem recursor_map : (recursor η levels into : Expr ζ ℓ n).map within = recursor (η.map within) levels into := by simp [recursor, over, telescope]
@[simp] theorem fold_map : (fold η levels into type start step of).map within = fold (η.map within) levels into (type.map within) (start.map within) (fun case => (step case).map within) (of.map within) := by
  simp only [fold, taken_map, Expr.map, kind_map, Expr.map_wk, apply_ite (Expr.map within)]
variable {letters : Nat} {η : Head ζ (.inductive (lettered letters).sig)}
@[simp] theorem texts_map : (texts η : Expr ζ ℓ n).map within = texts (η.map within) := kind_map within
@[simp] theorem before_map {letter : Fin letters} {rest : Expr ζ ℓ n} : (before η letter rest).map within = before (η.map within) letter (rest.map within) := made_map within
@[simp] theorem spelled_map {text : List (Fin letters)} : (spelled η text : Expr ζ ℓ n).map within = spelled (η.map within) text := by
  induction text with
  | nil => exact made_map within
  | cons letter rest ih => rw [spelled, before_map, ih, spelled]
@[simp] theorem told_map {step : Fin letters → Expr ζ ℓ n} : (told η into type start step of).map within = told (η.map within) into (type.map within) (start.map within) (fun letter => (step letter).map within) (of.map within) := by
  rw [told, fold_map, told]; congr 1; funext case; cases case using Fin.cases <;> simp [at_letter]
@[simp] theorem joining_map : (joining η : Expr ζ ℓ n).map within = joining (η.map within) := by simp [joining]; congr 1; funext letter; simp [again_before]
@[simp] theorem matching_map {step : Fin letters → Expr ζ ℓ n} : (matching η into type start step).map within = matching (η.map within) into (type.map within) (start.map within) fun letter => (step letter).map within := by simp [matching]
@[simp] theorem comparing_map {truth yes no : Expr ζ ℓ n} : (comparing η into truth yes no).map within = comparing (η.map within) into (truth.map within) (yes.map within) (no.map within) := by
  have whatever_ : ∀ {n : Nat} {type value : Expr ζ ℓ n}, (whatever η type value).map within = whatever (η.map within) (type.map within) (value.map within) := by simp [whatever]
  have next : ∀ {n : Nat} {truth no same : Expr ζ ℓ n} {letter other : Fin letters}, (next_compared η truth no same letter other).map within = next_compared (η.map within) (truth.map within) (no.map within) (same.map within) letter other := by
    intro n truth no same letter other; unfold next_compared; split <;> simp [whatever_]
  simp only [comparing, matching_map, arrow, Expr.map, texts_map, Expr.map_wk, whatever_, letter_compared, next]
  rfl
end Chain
namespace Branching
variable {t : Branching} {text : t.Text ζ} {text' : t.Text ζ'} {η : Head ζ (.inductive t.sig)} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {of one : Expr ζ ℓ n} {shown : t.Case → Expr ζ ℓ n} {s : Fin t.sorts} {case : t.Case} {held : Fin (t.size case) → Expr ζ ℓ n} {is : Subst ζ ℓ (t.indices s) n}
theorem args_map : (args η levels ps).map within = args (η.map within) levels fun p => (ps p).map within := by simp only [args, IndArgs.map]; congr 1; exact Chain.none_is
@[simp] theorem kind_map : (kind η levels ps s is).map within = kind (η.map within) levels (fun p => (ps p).map within) s fun i => (is i).map within := by rw [kind, IndArgs.ind_map, args_map]; rfl
@[simp] theorem made_map : (made η levels ps case held).map within = made (η.map within) levels (fun p => (ps p).map within) case fun place => (held place).map within := by rw [made, IndArgs.ctor_map, args_map]; rfl
theorem elimination_map : (elimination η levels ps into motive shown).map within = elimination (η.map within) levels (fun p => (ps p).map within) into (fun s => (motive s).map within) fun case => (shown case).map within := by
  simp only [elimination, Eliminator.map, args_map]; congr 1
  any_goals exact Chain.none_is
  exact funext fun s => funext fun c => funext fun own => choice_after_map
theorem given_held_map (place : Fin (t.size case)) : (given_held n case place : Expr ζ ℓ _).map within = given_held n case place := by unfold given_held; split <;> rfl
/-- It says the same in both environments. -/
structure Text.Same (text : t.Text ζ) (text' : t.Text ζ') : Prop where
  params : text.params.map within = text'.params
  indices : ∀ s, (text.indices s).map within = text'.indices s
  field : ∀ case place, (text.field case place).map within = text'.field case place
  arm : ∀ case own place, (text.arm case own place).map within = text'.arm case own place
  aim : ∀ case own i, (text.aim case own i).map within = text'.aim case own i
  target : ∀ case i, (text.target case i).map within = text'.target case i
variable {within} (same : text.Same within text')
include same
theorem params_map : (text.params{levels}).map within = text'.params{levels} := by rw [← same.params]; simp
theorem all_map : ((text.all s){levels}).map within = (text'.all s){levels} := by rw [Text.all, Text.all, ← same.params, ← same.indices]; simp
theorem type_word_map : (type_word text η levels s).map within = type_word text' (η.map within) levels s := by simp [type_word, all_map same]; rfl
theorem called_map : (called text η levels ps s is).map within = called text' (η.map within) levels (fun p => (ps p).map within) s fun i => (is i).map within := by
  rw [called, Expr.map_apps, Expr.map_wkClosed, type_word_map same]
  exact congrArg _ (funext fun place => by induction place using Fin.addCases <;> simp)
theorem lies_map {xs : Subst ζ ℓ (t.fields case) n} {field : Fin (t.fields case)} : (text.lies levels ps xs field).map within = text'.lies levels (fun p => (ps p).map within) (fun p => (xs p).map within) field := by
  simp only [Text.lies, ← same.field, given]; simp
theorem aims_map {xs : Subst ζ ℓ (t.fields case) n} {own : Fin (t.holds case)} : (fun i => (text.aims levels ps xs own i).map within) = text'.aims levels (fun p => (ps p).map within) (fun p => (xs p).map within) own := funext fun i => by
  simp only [Text.aims, ← same.aim, given]; simp
theorem arms_map {xs : Subst ζ ℓ (t.fields case) n} {own : Fin (t.holds case)} : (text.arms levels ps xs own).map within = text'.arms levels (fun p => (ps p).map within) (fun p => (xs p).map within) own := by
  rw [Text.arms, Ctx.map_substN, Ctx.map_instL, Text.reach, Ctx.ofEntries_map, Text.arms, Text.reach]
  refine congrArg₂ (fun σ types => Ctx.substN σ _ (Ctx.ofEntries types){levels}) (funext fun v => ?_) (funext fun place => same.arm case own place)
  induction v using Fin.addCases <;> simp [given]
theorem branch_map {xs : Subst ζ ℓ (t.fields case) n} {own : Fin (t.holds case)} : (text.branch (calls text η levels) levels ps xs own).map within = text'.branch (calls text' (η.map within) levels) levels (fun p => (ps p).map within) (fun p => (xs p).map within) own := by
  rw [Text.branch, Ctx.map_pi, arms_map same]
  exact congrArg (Ctx.pi · _) ((called_map same).trans (congrArg₂ (called text' _ levels · _ ·) (funext fun _ => Expr.map_wkN ..) (aims_map same)))
theorem targets_map {xs : Subst ζ ℓ (t.fields case) n} : (fun i => (text.targets levels ps case xs i).map within) = text'.targets levels (fun p => (ps p).map within) case fun p => (xs p).map within := funext fun i => by
  simp only [Text.targets, ← same.target]; simp
theorem lying_map {xs : Subst ζ ℓ (t.fields case) n} {place : Fin (t.size case)} : (text.lying η levels ps xs place).map within = text'.lying (η.map within) levels (fun p => (ps p).map within) (fun p => (xs p).map within) place := by
  unfold Text.lying
  split
  · exact lies_map same
  · exact branch_map same
omit same in
theorem seen_map {place : Nat} : (fun before => (seen n case place before : Expr ζ ℓ _).map within) = seen n case place := funext fun before => by unfold seen; split <;> rfl
theorem entries_map : (text.entries η levels case).map within = text'.entries (η.map within) levels case := by
  refine (Ctx.ofEntries_map _ within).trans (congrArg Ctx.ofEntries (funext fun place => ?_))
  exact (lying_map same).trans (congrArg (fun xs => text'.lying _ levels _ xs place) seen_map)
theorem held_at_map : (text.held_at η levels case ps).map within = text'.held_at (η.map within) levels case fun p => (ps p).map within := by simp [Text.held_at, entries_map same]
theorem case_word_map : (case_word text η levels case).map within = case_word text' (η.map within) levels case := by
  simp [case_word, Text.whole, params_map same, held_at_map same]
theorem cased_map : (cased text η levels ps case held).map within = cased text' (η.map within) levels (fun p => (ps p).map within) case fun place => (held place).map within := by
  rw [cased, Expr.map_apps, Expr.map_wkClosed, case_word_map same]
  exact congrArg _ (funext fun place => by induction place using Fin.addCases <;> simp)
theorem spots_map : (text.spots levels ps s).map within = text'.spots levels (fun p => (ps p).map within) s := by rw [Text.spots, Ctx.map_substN, Ctx.map_instL, same.indices]; rfl
theorem claims_map : (text.claims levels ps into s (called text η levels)).map within = text'.claims levels (fun p => (ps p).map within) into s (called text' (η.map within) levels) := by
  rw [Text.claims, Ctx.map_pi, spots_map same]
  exact congrArg (Ctx.pi · _) (congrArg (Expr.forallE · _) ((called_map same).trans (congrArg₂ (called text' _ levels · s ·) (funext fun _ => Expr.map_wkN ..) rfl)))
theorem hoped_map {own : Fin (t.holds case)} : (text.hoped levels ps motive case held own).map within = text'.hoped levels (fun p => (ps p).map within) (fun s => (motive s).map within) case (fun place => (held place).map within) own := by
  rw [Text.hoped, Ctx.map_pi, arms_map same, Expr.map, Expr.map_apps, reached_map, Expr.map_wkN]; exact congrArg (fun is => Ctx.pi (Expr.app (Expr.apps _ is) _) _) (aims_map same)
theorem due_map {whole : Expr ζ ℓ n} : (text.due levels ps motive case held whole).map within = text'.due levels (fun p => (ps p).map within) (fun s => (motive s).map within) case (fun place => (held place).map within) (whole.map within) := by
  rw [Text.due, Expr.map, Expr.map_apps]; exact congrArg (fun is => Expr.app (Expr.apps _ is) _) (targets_map same)
theorem asked_map : (asked text η levels ps motive case).map within = asked text' (η.map within) levels (fun p => (ps p).map within) (fun s => (motive s).map within) case := by
  simp [asked, held_at_map same, cased_map same, hoped_map same, due_map same, Ctx.ofTypes, Ctx.ofEntries_map]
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
    · exact (kind_map _).trans (congrArg₂ (kind (η.map within) levels · _ ·) (funext fun p => (Expr.map_wkN ..).trans (congrArg (Expr.wkN · _) (congrFun far p))) is)
    · refine congrArg (Expr.app · _) ((Expr.map_apps ..).trans (congrArg₂ Expr.apps ?_ (funext fun i => ?_)))
      · exact (Expr.map_wk ..).trans (congrArg Expr.wk ((Expr.map_wkN ..).trans (congrArg (Expr.wkN · _) (Expr.map_wkN ..))))
      · exact (Expr.map_wk ..).trans (congrArg Expr.wk (congrFun is i))
theorem turned_map : (turned text η levels ps motive case one).map within = turned text' (η.map within) levels (fun p => (ps p).map within) (fun s => (motive s).map within) case (one.map within) := by
  have fields : (text.fields case _ (Nat.le_refl _)).map within = text'.fields case _ (Nat.le_refl _) := by simp [Text.fields, same.field]
  simp only [turned, Text.gives, ← fields, Ctx.map_lam, Ctx.map_append, Ctx.map_substN, Ctx.map_instL, Lifting.tele_map, lifted_map same, Expr.map_apps, Expr.map_wkN, given_held_map]; rfl
theorem taken_map : (taken text η levels ps into motive shown s is of).map within = taken text' (η.map within) levels (fun p => (ps p).map within) into (fun s => (motive s).map within) (fun case => (shown case).map within) s (fun i => (is i).map within) (of.map within) := by
  rw [taken, Eliminator.apply_map, elimination_map, taken]
  exact congrArg (fun shown => Eliminator.apply (elimination _ _ _ _ _ shown) _ _ _) (funext fun _ => turned_map same)
theorem recursor_map : (recursor text η levels into s).map within = recursor text' (η.map within) levels into s := by
  have shared_ : (shared text η levels into).map within = shared text' (η.map within) levels into := by
    simp only [shared, Text.goals, Ctx.map_append, params_map same, claims_map same, Ctx.ofTypes, Ctx.ofEntries_map, Expr.map, Expr.map_wkN, asked_map same]
  simp only [recursor, taking, Ctx.map_lam, Ctx.map_append, Tele.map_snoc, shared_, spots_map same, called_map same, taken_map same, Shares.within, Shares.leads, Shares.goal, Shares.shows, Expr.map_wk, Expr.map_wkN, Expr.map]; rfl
end Branching
namespace Equals
variable {within} {η : Head ζ (.inductive Eq.sig)} {l into : Metalean.Level ℓ} {T a b P m h : Expr ζ ℓ n}
theorem args_map : (args η l T a).map within = args (η.map within) l (T.map within) (a.map within) := by
  simp only [args, IndArgs.map]; congr 1
  · funext i; match i with | 0 => rfl | 1 => rfl
  · exact none_is
theorem one_map {b : Expr ζ ℓ n} : (fun i => (![b] i : Expr ζ ℓ n).map within) = ![b.map within] := by funext i; obtain rfl := Fin.eq_zero i; rfl
@[simp] theorem kind_map : (kind η l T a b).map within = kind (η.map within) l (T.map within) (a.map within) (b.map within) := by rw [kind, IndArgs.ind_map, args_map]; exact congrArg _ one_map
@[simp] theorem itself_map : (itself η l T a).map within = itself (η.map within) l (T.map within) (a.map within) := by rw [itself, IndArgs.ctor_map, args_map]; exact congrArg₂ _ none_is none_is
theorem elimination_map : (elimination η l into T a P m).map within = elimination (η.map within) l into (T.map within) (a.map within) (P.map within) (m.map within) := by
  simp only [elimination, Eliminator.map, args_map]; congr 1
  · exact none_is
  · exact none_is
  · funext _ _ j; exact j.elim0
@[simp] theorem carried_map : (carried η l into T a P m b h).map within = carried (η.map within) l into (T.map within) (a.map within) (P.map within) (m.map within) (b.map within) (h.map within) := by
  rw [carried, Eliminator.apply_map, elimination_map]; exact congrArg (fun f => Eliminator.apply _ _ f _) one_map
@[simp] theorem type_word_map : (type_word η l).map within = type_word (η.map within) l := by simp [type_word, over_type]
@[simp] theorem case_word_map : (case_word η l).map within = case_word (η.map within) l := by simp [case_word, over_case]
@[simp] theorem recursor_word_map : (recursor_word η l into).map within = recursor_word (η.map within) l into := by simp [recursor_word, over_all, over_rule, over_case, aim, called, made]
end Equals
namespace Quotiented
variable {within} {η : Head ζ .init_quot} {same : Head ζ (.inductive Eq.sig)} {l into : Metalean.Level ℓ} {T r a B f h q P : Expr ζ ℓ n}
@[simp] theorem kind_map : (kind η l T r).map within = kind (η.map within) l (T.map within) (r.map within) := by unfold kind; split <;> rfl
@[simp] theorem made_map : (made η l T r a).map within = made (η.map within) l (T.map within) (r.map within) (a.map within) := by unfold made; split <;> rfl
@[simp] theorem lifted_map : (lifted η l into T r B f h q).map within = lifted (η.map within) l into (T.map within) (r.map within) (B.map within) (f.map within) (h.map within) (q.map within) := by unfold lifted; split <;> rfl
@[simp] theorem induced_map : (induced η l T r P h q).map within = induced (η.map within) l (T.map within) (r.map within) (P.map within) (h.map within) (q.map within) := by unfold induced; split <;> rfl
@[simp] theorem kind_word_map : (kind_word η l).map within = kind_word (η.map within) l := by simp [kind_word, over_kind]
@[simp] theorem made_word_map : (made_word η l).map within = made_word (η.map within) l := by simp [made_word, over_made, over_kind]
@[simp] theorem lifted_word_map : (lifted_word η same l into).map within = lifted_word (η.map within) (same.map within) l into := by simp [lifted_word, over_lifted, over_kind, respects, Equals.called, called]
@[simp] theorem induced_word_map : (induced_word η l).map within = induced_word (η.map within) l := by simp [induced_word, over_induced, over_kind, shown, called_made, called]
end Quotiented
end Language.Kernel
