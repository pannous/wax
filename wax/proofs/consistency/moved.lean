/- Each word of a type stays the same word where the environment is larger. -/
import equality_stands
import patterns_stand
import patterns_name
import texts
import chained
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
namespace Template
variable {t : Template} {text : t.Text ζ} {text' : t.Text ζ'} {η : Head ζ (.inductive t.sig)} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive of : Expr ζ ℓ n} {minors : Fin t.cases → Expr ζ ℓ n} {case : Fin t.cases}
theorem args_map : (args η levels ps).map within = args (η.map within) levels fun p => (ps p).map within := by simp only [args, IndArgs.map]; congr 1; exact Chain.none_is
@[simp] theorem kind_map : (kind η levels ps).map within = kind (η.map within) levels fun p => (ps p).map within := by rw [kind, IndArgs.ind_map, args_map]; exact congrArg _ Chain.none_is
@[simp] theorem made_map {xs : Subst ζ ℓ (t.params + t.fields case) n} {held : Expr ζ ℓ n} : (made η levels case xs held).map within = made (η.map within) levels case (fun v => (xs v).map within) (held.map within) := by rw [made, IndArgs.ctor_map, args_map]; rfl
theorem elimination_map : (elimination η levels ps into motive minors).map within = elimination (η.map within) levels (fun p => (ps p).map within) into (motive.map within) fun case => (minors case).map within := by
  simp only [elimination, Eliminator.map, args_map]; congr 1 <;> exact Chain.none_is
@[simp] theorem taken_map : (taken η levels ps into motive minors of).map within = taken (η.map within) levels (fun p => (ps p).map within) into (motive.map within) (fun case => (minors case).map within) (of.map within) := by
  rw [taken, Eliminator.apply_map, elimination_map]; exact congrArg (fun f => Eliminator.apply _ _ f _) Chain.none_is
/-- It says the same in both environments. -/
structure Text.Same (text : t.Text ζ) (text' : t.Text ζ') : Prop where
  params : text.params.map within = text'.params
  field : ∀ case place, (text.field case place).map within = text'.field case place
variable {within} (same : text.Same within text')
include same
theorem params_map : (text.params{levels}).map within = text'.params{levels} := by rw [← same.params]; simp
theorem type_word_map : (type_word text η levels).map within = type_word text' (η.map within) levels := by simp [type_word, params_map same]
theorem called_map : (called text η levels ps).map within = called text' (η.map within) levels fun p => (ps p).map within := by simp [called, type_word_map same]
theorem whole_map : ((text.whole case){levels}).map within = (text'.whole case){levels} := by
  have : (text.whole case).map within = text'.whole case := by simp [Text.whole, same.params, Text.fields, same.field]
  rw [← this]; simp
theorem case_word_map : (case_word text η levels case).map within = case_word text' (η.map within) levels case := by
  simp [case_word, whole_map same, apply_ite (Expr.map within), called_map same, leading]; rfl
theorem cased_map {xs : Subst ζ ℓ (t.params + t.fields case) n} {held : Expr ζ ℓ n} : (cased text η levels case xs held).map within = cased text' (η.map within) levels case (fun v => (xs v).map within) (held.map within) := by
  simp [cased, case_word_map same, apply_ite (Expr.map within)]
theorem tells_map {xs : Subst ζ ℓ (t.params + t.fields case) n} : (tells text η levels motive case xs).map within = tells text' (η.map within) levels (motive.map within) case fun v => (xs v).map within := by
  simp [tells, called_map same, cased_map same, apply_ite (Expr.map within)]; rfl
theorem asked_map : (asked text η levels ps motive case).map within = asked text' (η.map within) levels (fun p => (ps p).map within) (motive.map within) case := by
  have fields : (text.fields case _ (Nat.le_refl _)).map within = text'.fields case _ (Nat.le_refl _) := by simp [Text.fields, same.field]
  rw [asked, Ctx.map_pi, tells_map same, asked]
  refine congrArg₂ (fun e Γ => Ctx.pi e Γ) ?_ ?_
  · refine congrArg₂ (fun motive xs => tells text' (η.map within) levels motive case xs) (by simp) ?_
    exact Subst.map_liftN within ps (t.fields case)
  · simp only [Text.at, ← fields]; simp
theorem recursor_map : (recursor text η levels into).map within = recursor text' (η.map within) levels into := by
  have shared_ : (shared text η levels into).map within = shared text' (η.map within) levels into := by
    simp only [shared, Ctx.map_append, Tele.map_snoc, params_map same, Ctx.ofTypes, Ctx.ofEntries_map, Expr.map, Expr.map_wkN, asked_map same, called_map same]
  simp only [recursor, Ctx.map_lam, shared_, Expr.map, called_map same, taken_map]; rfl
end Template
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

/-! ### All words of a world -/

variable {world : World} {chains : List Links} {patterns : List Pattern} {equalities : List Equating} {within}
theorem Links.reading_map {links : Links} {η : Head ζ (.inductive links.chain.sig)} {id : Int} {levels : List (Metalean.Level ℓ)} : (links.reading η id levels).map within = links.reading (η.map within) id levels := by
  unfold Links.reading; repeat' split
  all_goals first | exact untyped_map _ | exact Chain.kind_map _ | exact Chain.recursor_map _ | exact Chain.word_map _
theorem Pattern.Right.text_same {pattern : Pattern} (right : pattern.Right) : (pattern.text ζ).Same within (pattern.text ζ') where
  params := by
    refine (Ctx.ofEntries_map _ within).trans (congrArg Ctx.ofEntries (funext fun place => ?_))
    obtain ⟨clear, _, bare, _⟩ := right.said.params place place.isLt
    refine (clear.meant_map (M' := nowhere)).trans (Term.meant_congr (by simp [bare]) fun index _ => congrFun deeper_map index)
  field := fun case place => by
    obtain ⟨clear, _, bare, _⟩ := right.said.fields _ (List.getElem_mem case.isLt) place place.isLt
    exact (clear.meant_map (M' := nowhere)).trans (Term.meant_congr (by simp [bare]) fun index _ => (congrFun deeper_map index).trans (congrArg (fun bound => Links.deeper bound place index) deeper_map))
theorem Pattern.reading_map {pattern : Pattern} (right : pattern.Right) {η : Head ζ (.inductive pattern.template.sig)} {id : Int} {levels : List (Metalean.Level ℓ)} : (pattern.reading η id levels).map within = pattern.reading (η.map within) id levels := by
  have same := right.text_same (within := within)
  unfold Pattern.reading; repeat' split
  all_goals first | exact untyped_map _ | exact Template.type_word_map same | exact Template.recursor_map same | exact Template.case_word_map same
theorem Equating.reading_map {equating : Equating} {η : Head ζ (.inductive Eq.sig)} {id : Int} {levels : List (Metalean.Level ℓ)} : (equating.reading η id levels).map within = equating.reading (η.map within) id levels := by
  unfold Equating.reading; simp only [apply_ite (Expr.map within), untyped_map, Equals.type_word_map, Equals.case_word_map, Equals.recursor_word_map]
/-- The same types, in a larger environment. -/
def Placed.moved {E : Env ζ} {E' : Env ζ'} (placed : Placed world chains patterns E) (right : ∀ pattern ∈ patterns, pattern.Right) (pre : Env.Prefix E E') (sane : E' ⊢ ok) : Placed world chains patterns E' where
  sane := sane
  text := placed.text.map pre.sigs
  text_at := by rw [Env.get_map pre, Entry.block_map, placed.text_at]; exact (Chain.lettered letters).declarable_right.still pre.sigs
  same := placed.same.map pre.sigs
  same_at := by rw [Env.get_map pre, Entry.block_map, placed.same_at]; exact Eq.block_map pre.sigs
  heads := fun place => (placed.heads place).map pre.sigs
  each := fun place => by rw [Env.get_map pre, Entry.block_map, placed.each]; exact chains[place].chain.declarable_right.still pre.sigs
  forms := fun pattern among => (placed.forms pattern among).map pre.sigs
  formed := fun pattern among => by rw [Env.get_map pre, Entry.block_map, placed.formed]; exact (Pattern.declarable_right (right pattern among)).still pre.sigs
  number := fun count {_} => (placed.number count).map pre.sigs
  uncounted := fun none_ count {_} => (congrArg (Expr.map pre.sigs) (placed.uncounted none_ count)).trans (untyped_map _)
  numbers := fun counting known => by
    obtain ⟨place, zero, successor, a, b, c, d, e, f, is⟩ := placed.numbers counting known
    exact ⟨place, zero, successor, a, b, c, d, e, f, fun {ℓ} => ⟨by rw [(is (ℓ := ℓ)).1]; exact Chain.word_map _, fun count => by rw [(is (ℓ := ℓ)).2, Expr.map]; exact congrArg (Expr.app · _) (Chain.word_map _)⟩⟩
  operation := fun what {_} => (placed.operation what).map pre.sigs
  joins := fun {_} => (congrArg (Expr.map pre.sigs) placed.joins).trans (Chain.joining_map _)
  untrue := fun none_ {_} => (congrArg (Expr.map pre.sigs) (placed.untrue none_)).trans (Chain.joining_map _)
  compares := fun yes no known => by
    obtain ⟨place, one, two, a, b, c, d, e, is⟩ := placed.compares yes no known
    exact ⟨place, one, two, a, b, c, d, e, fun {ℓ} => by
      refine (congrArg (Expr.map pre.sigs) is).trans ((Chain.comparing_map _).trans ?_)
      unfold comparison; congr 1 <;> first | exact Chain.kind_map _ | exact Chain.word_map _⟩
/-- What each constant is read as there is what it was read as before. -/
theorem Placed.moved_constant {E : Env ζ} {E' : Env ζ'} (placed : Placed world chains patterns E) (right : ∀ pattern ∈ patterns, pattern.Right) (pre : Env.Prefix E E') (sane : E' ⊢ ok) {id : Int} {levels : List (Metalean.Level ℓ)} :
    ((placed.moved right pre sane).words equalities).constant id levels = ((placed.words equalities).constant id levels).map pre.sigs := by
  simp only [Placed.words, readings, Placed.moved]
  symm
  split
  · exact Links.reading_map
  split
  · next own => exact Pattern.reading_map (right _ own.choose_spec.choose)
  split
  · exact Equating.reading_map
  split
  · rfl
  split
  · exact Chain.texts_map _
  · exact untyped_map _
theorem Placed.moved_text {E : Env ζ} {E' : Env ζ'} (placed : Placed world chains patterns E) (right : ∀ pattern ∈ patterns, pattern.Right) (pre : Env.Prefix E E') (sane : E' ⊢ ok) {value : String} : (((placed.moved right pre sane).words equalities).text value : Expr ζ' ℓ 0) = ((placed.words equalities).text value).map pre.sigs := (Chain.spelled_map _).symm
end Language.Kernel
