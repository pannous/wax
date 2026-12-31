/- A value taken apart of a type that is another block's at arguments, as a list of trees is: by what MetaLean takes the other's values apart with, once that says of each value of the block's own types a case holds what is said of it here. -/
import contained
import premises
namespace Language.Kernel
open Metalean
namespace Branching
variable {t : Branching} {ζ : Sigs} {text : t.Text ζ} {η : Realised t ζ} {E : Env ζ} {ℓ n : Nat} {s : Fin t.sorts}

namespace Contained
/-- Where in the other block MetaLean finds each value of the block's own types that a case holds, and that the indices stand in the same order. -/
structure Seats (c : Contained t ζ s) (o : c.of.Opening) where
  index_is : ∀ i, (c.index i).val = i.val
  seat (one : Fin (t.cases s)) : Fin (t.holds ⟨s, one⟩) → o.Positive (c.other one)
  seat_is : ∀ one own, c.place one (o.stands (seat one own)) = at_own own
variable {c : Contained t ζ s} {o : c.of.Opening} (seats : c.Seats o)
/-- So a premise in the order of this block finds all it takes among what MetaLean gives. -/
def Seats.laid (one : Fin (t.cases s)) : Laid (o.sig.ctors c.sort (c.case one)) (t.size ⟨s, one⟩) (t.holds ⟨s, one⟩) := ⟨fun place => o.which ((c.place one).symm place), fun own => finSumFinEquiv (seats.seat one own)⟩
theorem Seats.laid_is {one : Fin (t.cases s)} {held : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ n} : (seats.laid one).of (fun f => c.holding held (at_field (o.field f))) (fun j => posed o (c.holding held) (o.positive j)) = held := funext fun place => by
  simp only [Opening.posed_is]
  refine (o.which_is (held := c.holding held) ((c.place one).symm place)).trans ?_
  exact congrArg held ((c.place one).apply_symm_apply place)
theorem Seats.spots_apps (seats : c.Seats o) {f : Expr ζ ℓ n} {is : Subst ζ ℓ (t.indices s) n} : f.apps (c.spots is) = f.apps is := by
  have same : ∀ {a b : Nat} (long : a = b) {xs : Subst ζ ℓ a n} {ys : Subst ζ ℓ b n}, (∀ i, xs i = ys (i.cast long)) → f.apps xs = f.apps ys := fun long _ _ each => by
    subst long; exact congrArg _ (funext each)
  exact same (by simpa using Fintype.card_congr c.index) fun i => congrArg is (Fin.ext (seats.index_is i))
variable {said : o.Said c.words} {head : Head ζ (.inductive o.sig)} {Γ : Ctx ζ ℓ 0 n} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {shown : t.Case → Expr ζ ℓ n} {F : Eliminator ζ ℓ n o.sig}
theorem given_subst {m : Nat} {σ : Subst ζ ℓ n m} : (c.given levels ps).comp σ = c.given levels (ps.comp σ) := funext fun _ => Expr.subst_subst ..
/-- A premise that shows in wax's order what is asked at a case is one MetaLean takes there, where what it gives of each value of the block's own types is what is to be shown of that. -/
theorem Seats.premise_typed (framed : Framed E Γ F) (right : c.Right E text η) (at_ : said.At E head) (stand_is : c.stand = itself o c.words head) (words : text.Right E) (made_ : η.Made E text) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok)
    (given_ : F.args = Branching.args head (c.at_levels levels) (c.given levels ps)) (what_ : F.motive c.sort = motive s) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (what : ∀ s, E[Γ] ⊢ motive s : text.claims levels ps into s (kind η levels)) (one : Fin (t.cases s)) (shows_ : E[Γ] ⊢ shown ⟨s, one⟩ : asked text η levels ps motive ⟨s, one⟩)
    (owed : ∀ {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} {held : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ m}, E[Δ] ⊢ ok → E[Δ] ⊢ ps.comp σ ⊣ text.params{levels} → (∀ s, E[Δ] ⊢ (motive s).subst σ : text.claims levels (ps.comp σ) into s (kind η levels)) → Fits E Δ text (kinds η levels) levels (ps.comp σ) ⟨s, one⟩ held held → ∀ own,
      E[Δ] ⊢ owing E (F.subst σ) c.sort (c.case one) (fun f => c.holding held (at_field (o.field f))) (finSumFinEquiv (seats.seat one own)) (held (at_own own)) ≡ text.hoped levels (ps.comp σ) (fun s => (motive s).subst σ) ⟨s, one⟩ held own typ) :
    E[Γ] ⊢ (F.caseTele E c.sort (c.case one)).lam ((seats.laid one).body (shown ⟨s, one⟩)) : F.caseFnType E c.sort (c.case one) := by
  obtain ⟨tele, good_, fields, held_, hopes⟩ := framed.given sane good c.sort (c.case one)
  -- all the case holds, in this block's order
  let χ := o.sig.ctors c.sort (c.case one)
  let σ : Subst ζ ℓ n (n + χ.nfields + 2 * χ.nposFields) := (Subst.wkN χ.nfields).comp (Subst.wkN (2 * χ.nposFields))
  let held : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ (n + χ.nfields + 2 * χ.nposFields) := (seats.laid one).of χ.caseOrdinary χ.casePositive
  have far : ∀ e : Expr ζ ℓ n, e.subst σ = (e.wkN _).wkN _ := fun e => wkN_twice
  have fs_is : (fun f => c.holding held (at_field (o.field f))) = χ.caseOrdinary := funext fun f => by
    change Sum.elim _ _ (o.which ((c.place one).symm (c.place one _))) = _; rw [Equiv.symm_apply_apply, o.which_field]; rfl
  have xs_is : (fun j => posed o (c.holding held) (o.positive j)) = χ.casePositive := funext fun j => by
    rw [o.posed_is]; change Sum.elim _ _ (o.which ((c.place one).symm (c.place one _))) = _; rw [Equiv.symm_apply_apply, o.which_stands, Opening.positive, Equiv.apply_symm_apply]; rfl
  have params_ : E[Γ ++ F.caseTele E c.sort (c.case one)] ⊢ ps.comp σ ⊣ text.params{levels} := by
    rw [show ps.comp σ = fun p => ((ps p).wkN _).wkN _ from funext fun p => far _, Eliminator.caseTele, ← Tele.append_assoc]; exact fits_wkN (fits_wkN params)
  have args_ : (past F c.sort (c.case one)).args = Branching.args head (c.at_levels levels) (c.given levels (ps.comp σ)) := by
    change F.args.subst σ = _; rw [given_, args_subst, given_subst]
  have there : Fits E (Γ ++ F.caseTele E c.sort (c.case one)) c.words (kinds (itself o c.words head) (c.at_levels levels)) (c.at_levels levels) (c.given levels (ps.comp σ)) (c.other one) (c.holding held) (c.holding held) := by
    refine (fits_are (o := o)).mpr ⟨fun f => ?_, fun at_one => ?_⟩
    · have := fields f
      rw [args_, ← fs_is] at this
      exact (congrArg (Defeq E _ _ _) (lies_is (η := head) (levels := c.at_levels levels) (ps := c.given levels (ps.comp σ)) said at_ (others (c.holding held)) f)).mp (by rw [given_] at this; exact this)
    · have := held_ (finSumFinEquiv at_one)
      rw [args_, ← fs_is, ← xs_is] at this
      have := (congrArg (Defeq E _ _ _) (owned_is (η := head) (levels := c.at_levels levels) (ps := c.given levels (ps.comp σ)) (xs := others (c.holding held)) (j := finSumFinEquiv at_one) said at_)).mp (by rw [given_] at this; exact this)
      simp only at this
      rwa [show o.positive (finSumFinEquiv at_one) = at_one from finSumFinEquiv.symm_apply_apply at_one] at this
  rw [show kinds (itself o c.words head) (c.at_levels levels) = kinds c.stand (c.at_levels levels) by rw [stand_is]] at there
  have called_ := (right.fits_same params_).mpr (there.called right.made.toKinded right.right good_ (right.given_fits words params_))
  have fits := called_.kind made_.toKinded words good_ params_
  have shows' := (shows_.wkN (Δ := ((E.get F.args.head).block.ctors c.sort (c.case one)).ordinaryFieldTele F.args.levels F.args.params)).wkN (Δ := Lifting.tele (F.field E c.sort (c.case one)))
  have what' : ∀ s, E[Γ ++ F.caseTele E c.sort (c.case one)] ⊢ (motive s).subst σ : text.claims levels (ps.comp σ) into s (kind η levels) := fun s => by
    have := ((what s).wkN (Δ := ((E.get F.args.head).block.ctors c.sort (c.case one)).ordinaryFieldTele F.args.levels F.args.params)).wkN (Δ := Lifting.tele (F.field E c.sort (c.case one)))
    rw [Tele.append_assoc, ← far (Text.claims ..), claims_subst (type := fun {_} => kind η levels) kind_subst, ← far] at this
    exact this
  rw [Tele.append_assoc, ← far (asked ..), asked_subst] at shows'
  have body := asked_given shows' called_ fun own => (owed good_ params_ what' fits own).conv (by
    have := hopes (finSumFinEquiv (seats.seat one own))
    rw [← fs_is, ← xs_is] at this
    simp only [Opening.posed_is, show o.positive (finSumFinEquiv (seats.seat one own)) = seats.seat one own from finSumFinEquiv.symm_apply_apply _] at this
    rw [show c.holding held (o.stands (seats.seat one own)) = held (at_own own) from congrArg held (seats.seat_is one own)] at this
    exact this)
  -- and the case ends at the same indices there
  let ends : Subst ζ ℓ (t.indices s) _ := fun i => c.words.targets (c.at_levels levels) (c.given levels (ps.comp σ)) (c.other one) (others (c.holding held)) (c.index.symm i)
  have ends_ : c.spots ends = c.words.targets (c.at_levels levels) (c.given levels (ps.comp σ)) (c.other one) (others (c.holding held)) := funext fun i => congrArg (c.words.targets _ _ _ _) (c.index.symm_apply_apply i)
  have same := right.end_same params_ called_
  rw [right.kind_is, ← ends_] at same
  have spots := right.spots_back_fit words params_ (right.made.kind_inj good_ same).2
  have type := claims_given (type := fun {_} => kind η levels) kind_subst (what' s) spots (cased_is made_ words good_ params_ fits)
  have type_is : F.caseType E c.sort (c.case one) = .app (((motive s).subst σ).apps ends) (made η levels (ps.comp σ) ⟨s, one⟩ held) := by
    change Expr.app (Expr.apps (F.motive c.sort |>.subst σ) (((E.get (past F c.sort (c.case one)).args.head).block.ctors c.sort (c.case one)).targetIndex (past F c.sort (c.case one)).args.levels (past F c.sort (c.case one)).args.params χ.caseOrdinary)) ((past F c.sort (c.case one)).args.ctor c.sort (c.case one) χ.caseOrdinary χ.casePositive) = _
    rw [args_, what_, right.made_is, stand_is, ← seats.spots_apps, ends_, ← fs_is, ← xs_is]
    exact congrArg (fun is => Expr.app (Expr.apps _ is) _) (target_is (η := head) (levels := c.at_levels levels) (ps := c.given levels (ps.comp σ)) (case := c.other one) (xs := others (c.holding held)) said at_)
  rw [Eliminator.caseFnType, type_is]
  exact Ctx.lam_congr tele (.defeqDF type body)
#print axioms Seats.premise_typed
/-- What takes the other block's values apart does so here: it is of the block at these arguments, shows of a value of this type what is to be shown of it, by the premises given here, and says of each value of the block's own types what takes that apart. -/
structure Seats.Taken (seats : c.Seats o) (head : Head ζ (.inductive o.sig)) (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ ℓ n) (shown : t.Case → Expr ζ ℓ n) (F : Eliminator ζ ℓ n o.sig) : Prop where
  right : Eliminates E Γ F
  given_ : F.args = Branching.args head (c.at_levels levels) (c.given levels ps)
  what : F.motive c.sort = motive s
  premise : ∀ one, F.minor c.sort (c.case one) = (F.caseTele E c.sort (c.case one)).lam ((seats.laid one).body (shown ⟨s, one⟩))
  apart {is : Subst ζ ℓ (t.indices s) n} {of : Expr ζ ℓ n} : Branching.taken η levels ps into motive shown s is of = F.apply c.sort (c.spots is) of
  hopes : ∀ {one} {held : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ n}, Fits E Γ text (kinds η levels) levels ps ⟨s, one⟩ held held → ∀ own,
    E[Γ] ⊢ F.iotaIH E c.sort (c.case one) (fun f => c.holding held (at_field (o.field f))) (fun j => posed o (c.holding held) (o.positive j)) (finSumFinEquiv (seats.seat one own)) ≡ onward text η levels ps into motive shown held own : text.hoped levels ps motive ⟨s, one⟩ held own
namespace Seats.Taken
variable {seats : c.Seats o} (takes : seats.Taken head E Γ text η levels ps into motive shown F) (right : c.Right E text η) (at_ : said.At E head) (stand_is : c.stand = itself o c.words head) (words : text.Right E)
include takes right at_ stand_is
/-- Equal values at equal indices are taken apart alike. -/
theorem same {is : Subst ζ ℓ (t.indices s) n} {spots' : Subst ζ ℓ (c.of.indices c.sort) n} {of of' : Expr ζ ℓ n}
    (spots : E[Γ] ⊢ Fin.append (c.given levels ps) (c.spots is) ≡ Fin.append (c.given levels ps) spots' ⊣ (c.words.all c.sort){c.at_levels levels}) (same : E[Γ] ⊢ of ≡ of' : kind η levels ps s is) :
    E[Γ] ⊢ Branching.taken η levels ps into motive shown s is of ≡ F.apply c.sort spots' of' : .app ((motive s).apps is) of := by
  rw [takes.apart]
  rw [right.kind_is, stand_is] at same
  have := takes.right.taken (s := c.sort) (is := c.spots is) (is' := spots') (of := of) (of' := of') (by
    rw [takes.given_, show (Branching.args head (c.at_levels levels) (c.given levels ps)).head = head from rfl, at_.block]
    exact (spots_are said).mpr (all_are.mp spots).2) (by rw [takes.given_]; exact same)
  rw [takes.what, Inductive.motiveResult, seats.spots_apps] at this
  exact this
include words in
/-- At a case the value computes to what shows it there, given all the case holds, and each value of the block's own types taken apart. -/
theorem computes (made_ : η.Made E text) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (asks : Takes E Γ text η levels ps into motive shown) {one : Fin (t.cases s)} {held : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ n} (fits : Fits E Γ text (kinds η levels) levels ps ⟨s, one⟩ held held) :
    E[Γ] ⊢ Branching.taken η levels ps into motive shown s (text.targets levels ps ⟨s, one⟩ (others held)) (made η levels ps ⟨s, one⟩ held) ≡ ((shown ⟨s, one⟩).apps held).apps (onward text η levels ps into motive shown held) : text.due levels ps motive ⟨s, one⟩ held (made η levels ps ⟨s, one⟩ held) := by
  have params := asks.params
  have called_ := fits.called made_.toKinded words good params
  have join {a b c : Expr ζ ℓ n} {A B : Expr ζ ℓ n} (first : E[Γ] ⊢ a ≡ b : A) (next : E[Γ] ⊢ b ≡ c : B) : E[Γ] ⊢ a ≡ c : A := first.trans ((next.left.uniqTy sane good first.right).conv next)
  -- both blocks end the case at the same indices
  have ends := right.end_same params called_
  rw [right.kind_is] at ends
  have first := takes.same right at_ stand_is (right.made.kind_inj good ends).2 (made_.made_same good (fun p => params p) fits)
  -- there it is a case of the other block
  have there := ((right.fits_same params).mp called_).kind right.made.toKinded right.right good (right.given_fits words params)
  rw [show kinds c.stand (c.at_levels levels) = kinds (itself o c.words head) (c.at_levels levels) by rw [stand_is]] at there
  obtain ⟨kept, owned⟩ := (fits_are (o := o)).mp there
  have next := takes.right.computes_laid sane good (takes.premise one) (fs := fun f => c.holding held (at_field (o.field f))) (xs := fun j => posed o (c.holding held) (o.positive j))
    (fun f => by rw [takes.given_]; exact (congrArg (Defeq E Γ _ _) (lies_is (η := head) (levels := c.at_levels levels) (ps := c.given levels ps) said at_ (others (c.holding held)) f)).mpr (kept f))
    (fun j => by rw [takes.given_]; exact (congrArg (Defeq E Γ _ _) (owned_is (η := head) (levels := c.at_levels levels) (ps := c.given levels ps) (xs := others (c.holding held)) (j := j) said at_)).mpr (owned _))
  rw [seats.laid_is] at next
  have left : F.iotaLhs E c.sort (c.case one) (fun f => c.holding held (at_field (o.field f))) (fun j => posed o (c.holding held) (o.positive j)) = F.apply c.sort (c.words.targets (c.at_levels levels) (c.given levels ps) (c.other one) (others (c.holding held))) (made η levels ps ⟨s, one⟩ held) := by
    rw [Eliminator.iotaLhs, Eliminator.targetIndices, takes.given_, right.made_is, stand_is]
    exact congrArg (F.apply c.sort · _) (target_is (η := head) (levels := c.at_levels levels) (ps := c.given levels ps) (case := c.other one) (xs := others (c.holding held)) said at_)
  rw [left] at next
  exact join (join first next) (asked_given (asks.shows ⟨s, one⟩) called_ (takes.hopes fits))
#print axioms computes
end Seats.Taken
/-- What is taken of a value of the other block is taken of one here, and that is a type of one case where this is, and one that holds nothing of its own where this does. -/
structure Parted (c : Contained t ζ s) (o : c.of.Opening) (η : Realised t ζ) : Prop where
  place_is : ∀ one place, η.place ⟨s, one⟩ (c.place one place) = c.stand.place (c.other one) place
  single : t.single s = true → c.of.single c.sort = true
  lone : t.lone = true → c.of.lone = true ∧ o.deep = false
namespace Parted
variable (parted : c.Parted o η) (right : c.Right E text η) (words : text.Right E) (made_ : η.Made E text)
include parted
theorem parts_is {one : Fin (t.cases s)} {of : Expr ζ ℓ n} : c.holding (parts η ⟨s, one⟩ of) = parts c.stand (c.other one) of := funext fun place => congrArg (Expr.proj · of) (parted.place_is one place)
include right words
include made_ in
theorem fit (stand_is : c.stand = itself o c.words head) (at_ : said.At E head) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {one : Fin (t.cases s)} (single : t.single s = true) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) {is : Subst ζ ℓ (t.indices s) n} {of of' : Expr ζ ℓ n} (same : E[Γ] ⊢ of ≡ of' : kind η levels ps s is) :
    Fits E Γ text (kinds η levels) levels ps ⟨s, one⟩ (parts η ⟨s, one⟩ of) (parts η ⟨s, one⟩ of') := by
  have params_ := right.given_fits words params
  have there := parts_fit (case := c.other one) (levels := c.at_levels levels) (ps := c.given levels ps) (is := c.spots is) (of := of) (of' := of') said at_ sane good (parted.single single) params_ (by rwa [right.kind_is, stand_is] at same)
  rw [← stand_is, ← parted.parts_is, ← parted.parts_is] at there
  exact ((right.fits_same params).mpr (there.called right.made.toKinded right.right good params_)).kind made_.toKinded words good params
include made_ in
theorem compute (stand_is : c.stand = itself o c.words head) (at_ : said.At E head) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {one : Fin (t.cases s)} (single : t.single s = true) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) {held : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ n} (fits : Fits E Γ text (kinds η levels) levels ps ⟨s, one⟩ held held) (place : Fin (t.size ⟨s, one⟩)) :
    ∃ T, E[Γ] ⊢ parts η ⟨s, one⟩ (made η levels ps ⟨s, one⟩ held) place ≡ held place : T := by
  have params_ := right.given_fits words params
  have there := ((right.fits_same params).mp (fits.called made_.toKinded words good params)).kind right.made.toKinded right.right good params_
  rw [show kinds c.stand (c.at_levels levels) = kinds (itself o c.words head) (c.at_levels levels) by rw [stand_is]] at there
  obtain ⟨T, same⟩ := parts_compute said at_ sane good (parted.single single) params_ there ((c.place one).symm place)
  rw [← stand_is, ← right.made_is, ← parted.parts_is] at same
  refine ⟨T, ?_⟩
  simpa only [holding, Equiv.apply_symm_apply] using same
theorem make (stand_is : c.stand = itself o c.words head) (at_ : said.At E head) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {one : Fin (t.cases s)} (lone : t.lone = true) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) {is : Subst ζ ℓ (t.indices s) n} {of : Expr ζ ℓ n} (of_ : E[Γ] ⊢ of : kind η levels ps s is) :
    E[Γ] ⊢ of ≡ made η levels ps ⟨s, one⟩ (parts η ⟨s, one⟩ of) : kind η levels ps s is := by
  obtain ⟨lone_, flat⟩ := parted.lone lone
  rw [right.kind_is, stand_is] at of_
  have := parts_make said flat at_ sane good lone_ (c.other one) (right.given_fits words params) of_
  rwa [← stand_is, ← parted.parts_is, ← right.made_is, ← right.kind_is] at this
end Parted
end Contained
/-- What stands for a block each of whose types is one of another block of MetaLean's at arguments does as such types do, where each value is taken apart so. -/
theorem contained_stands (sane : E ⊢ ok) (words : text.Right E) (made_ : η.Made E text)
    (parts_ : ∀ s, ∃ (c : Contained t ζ s) (o : c.of.Opening) (said : o.Said c.words) (head : Head ζ (.inductive o.sig)) (seats : c.Seats o), c.Right E text η ∧ said.At E head ∧ c.stand = itself o c.words head ∧ c.Parted o η ∧
      ∀ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {shown : t.Case → Expr ζ ℓ n}, E[Γ] ⊢ ok → Takes E Γ text η levels ps into motive shown → ∃ F, seats.Taken head E Γ text η levels ps into motive shown F) : η.Stands E text where
  toMade := made_
  right := words
  taken_same {_ _ _ _ _ _ _ _ s _ _ _ _} good asks spots same := by
    obtain ⟨c, o, said, head, seats, right, at_, stand_is, _, takes⟩ := parts_ s
    obtain ⟨F, takes⟩ := takes good asks
    have := takes.same right at_ stand_is (right.spots_fit words spots) same
    rwa [← takes.apart] at this
  taken_computes {_ _ _ _ _ _ _ _ case _} good asks fits := by
    obtain ⟨c, o, said, head, seats, right, at_, stand_is, _, takes⟩ := parts_ case.1
    obtain ⟨F, takes⟩ := takes good asks
    exact takes.computes right at_ stand_is words made_ sane good asks fits
  parts_fit {_ _ _ _ _ case _ _ _} good single params same := by
    obtain ⟨c, o, said, head, _, right, at_, stand_is, parted, _⟩ := parts_ case.1
    exact parted.fit right words made_ stand_is at_ sane good single params same
  parts_compute {_ _ _ _ _ case _} good single params fits := by
    obtain ⟨c, o, said, head, _, right, at_, stand_is, parted, _⟩ := parts_ case.1
    exact parted.compute right words made_ stand_is at_ sane good single params fits
  parts_make {_ _ _ _ _ case _ _} good lone params of_ := by
    obtain ⟨c, o, said, head, _, right, at_, stand_is, parted, _⟩ := parts_ case.1
    exact parted.make right words stand_is at_ sane good lone params of_
#print axioms contained_stands
end Branching
end Language.Kernel
