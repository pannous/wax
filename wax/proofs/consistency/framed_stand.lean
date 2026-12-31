/- A block each of whose types is one of another block of MetaLean's at arguments, be it one of its own or one added for a container, stands with its recursors once there is a frame for each: what takes the values of that type apart, whatever the premises are, which says of each value of the block's own types that a case holds what the frame of that value's type does. The premises, which name what all the frames are to show, are then written down once for all, and typed in the order in which the containers are declared. -/
import contained_taken
namespace Language.Kernel
open Metalean
namespace Branching
variable {t : Branching} {ζ ζ' ζ'' : Sigs} {text : t.Text ζ} {η : Realised t ζ} {E : Env ζ} {ℓ ℓ' n m : Nat} {Γ : Ctx ζ ℓ 0 n} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {shown : t.Case → Expr ζ ℓ n} {case : t.Case} {held : Fin (t.size case) → Expr ζ ℓ n}

/-! ### What is shown of a value that a case holds, typed -/

theorem Takes.wkN {k : Nat} {Δ : Ctx ζ ℓ n (n + k)} (takes : Takes E Γ text η levels ps into motive shown) : Takes E (Γ ++ Δ) text η levels (fun p => (ps p).wkN k) into (fun s => (motive s).wkN k) fun case => (shown case).wkN k where
  allowed := takes.allowed
  params := fits_wkN takes.params
  what s := goal_wkN ▸ (takes.what s).wkN (Δ := Δ)
  shows case := asked_wkN ▸ (takes.shows case).wkN (Δ := Δ)
/-- A value of the block's own types that a case holds, given all it is a function of. -/
theorem owned_given (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (fits : Fits E Γ text (kinds η levels) levels ps case held held) (own : Fin (t.holds case)) :
    E[Γ ++ text.arms levels ps (others held) own] ⊢ ok ∧ E[Γ ++ text.arms levels ps (others held) own] ⊢ Fin.append (fun p => (ps p).wkN _) (text.aims levels ps (others held) own) ⊣ (text.all (t.of case own)){levels} ∧
      E[Γ ++ text.arms levels ps (others held) own] ⊢ reached (held (at_own own)) _ : kind η levels (fun p => (ps p).wkN _) (t.of case own) (text.aims levels ps (others held) own) :=
  have ⟨good_, fit⟩ := aims_fit right good params own fun before _ => fits.others before
  ⟨good_, fit, reached_same good_ (fits.owns own)⟩
/-- What is to be shown of it is a type. -/
theorem hoped_typed (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (what : ∀ s, E[Γ] ⊢ motive s : text.claims levels ps into s (kind η levels)) (fits : Fits E Γ text (kinds η levels) levels ps case held held) (own : Fin (t.holds case)) :
    E[Γ] ⊢ text.hoped levels ps motive case held own ≡ text.hoped levels ps motive case held own typ :=
  have ⟨good_, fit, value⟩ := owned_given right good params fits own
  .ofDefEq (pi_same good_ (claims_given (type := fun {_} => kind η levels) kind_subst (goal_wkN ▸ (what (t.of case own)).wkN) fit value)).choose_spec

/-! ### The parts and their frames -/

/-- What one type of the block is: which type of which other block at which arguments, how MetaLean opens that, and where it is declared. -/
structure Part (t : Branching) (ζ : Sigs) (s : Fin t.sorts) where
  contained : Contained t ζ s
  opening : contained.of.Opening
  said : opening.Said contained.words
  head : Head ζ (.inductive opening.sig)
  seats : contained.Seats opening
/-- What takes the values of each type apart, whatever the premises, the same wherever variables are given values, levels are, or the environment grows. -/
structure Frames (parts : ∀ s, Part t ζ s) where
  frameIn {ζ' : Sigs} (within : ζ ≤ ζ') {ℓ n : Nat} (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ' ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ' ℓ n) (premises : t.Case → Expr ζ' ℓ n) (s : Fin t.sorts) : Eliminator ζ' ℓ n (parts s).opening.sig
  frame_given {ζ' : Sigs} {within : ζ ≤ ζ'} {ℓ n m : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ' ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ' ℓ n} {premises : t.Case → Expr ζ' ℓ n} {s : Fin t.sorts} {σ : Subst ζ' ℓ n m} :
    (frameIn within levels ps into motive premises s).subst σ = frameIn within levels (ps.comp σ) into (fun s => (motive s).subst σ) (fun case => (premises case).subst σ) s
  frame_levels {ζ' : Sigs} {within : ζ ≤ ζ'} {ℓ ℓ' n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ' ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ' ℓ n} {premises : t.Case → Expr ζ' ℓ n} {s : Fin t.sorts} (put_ : Param ℓ → Metalean.Level ℓ') :
    (frameIn within levels ps into motive premises s){put_} = frameIn within (fun p => (levels p){put_}) (fun p => (ps p){put_}) (into{put_}) (fun s => (motive s){put_}) (fun case => (premises case){put_}) s
  frame_within {ζ' ζ'' : Sigs} {within : ζ ≤ ζ'} (more : ζ' ≤ ζ'') {ℓ n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ' ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ' ℓ n} {premises : t.Case → Expr ζ' ℓ n} {s : Fin t.sorts} :
    (frameIn within levels ps into motive premises s).map more = frameIn (within.trans more) levels (fun p => (ps p).map more) into (fun s => (motive s).map more) (fun case => (premises case).map more) s
namespace Frames
variable {parts : ∀ s, Part t ζ s} (frames : Frames parts)
/-- The premise at a case, in MetaLean's order: what it is given rests on what is to be shown alone, so it is read off the frames with nothing for premises. -/
noncomputable def premiseIn (within : ζ ≤ ζ') (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ' ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ' ℓ n) (shown : t.Case → Expr ζ' ℓ n) (case : t.Case) : Expr ζ' ℓ n :=
  premise ((parts case.1).said.block.map within) (frames.frameIn within levels ps into motive (fun _ => .prop) case.1) (parts case.1).contained.sort ((parts case.1).contained.case case.2) ((parts case.1).seats.laid case.2) (shown case)
/-- What takes the values apart, with these premises. -/
noncomputable def filledIn (within : ζ ≤ ζ') (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ' ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ' ℓ n) (shown : t.Case → Expr ζ' ℓ n) (s : Fin t.sorts) : Eliminator ζ' ℓ n (parts s).opening.sig :=
  frames.frameIn within levels ps into motive (frames.premiseIn within levels ps into motive shown) s
section
variable {within : ζ ≤ ζ'} {ps : Subst ζ' ℓ t.params n} {motive : Fin t.sorts → Expr ζ' ℓ n} {shown : t.Case → Expr ζ' ℓ n} {s : Fin t.sorts}
theorem filled_given {σ : Subst ζ' ℓ n m} : (frames.filledIn within levels ps into motive shown s).subst σ = frames.filledIn within levels (ps.comp σ) into (fun s => (motive s).subst σ) (fun case => (shown case).subst σ) s := by
  rw [filledIn, frames.frame_given, filledIn]
  exact congrArg (frames.frameIn within levels _ into _ · s) (funext fun _ => by rw [premiseIn, premise_subst, frames.frame_given]; rfl)
theorem filled_levels (put_ : Param ℓ → Metalean.Level ℓ') : (frames.filledIn within levels ps into motive shown s){put_} = frames.filledIn within (fun p => (levels p){put_}) (fun p => (ps p){put_}) (into{put_}) (fun s => (motive s){put_}) (fun case => (shown case){put_}) s := by
  rw [filledIn, frames.frame_levels, filledIn]
  exact congrArg (frames.frameIn within _ _ _ _ · s) (funext fun _ => by rw [premiseIn, premise_instL, frames.frame_levels]; rfl)
theorem filled_within (more : ζ' ≤ ζ'') : (frames.filledIn within levels ps into motive shown s).map more = frames.filledIn (within.trans more) levels (fun p => (ps p).map more) into (fun s => (motive s).map more) (fun case => (shown case).map more) s := by
  rw [filledIn, frames.frame_within, filledIn]
  exact congrArg (frames.frameIn _ levels _ into _ · s) (funext fun _ => by rw [premiseIn, premise_map, frames.frame_within, Inductive.map_map]; rfl)
end
/-- The way to take values of the block's types apart that the frames give. -/
noncomputable def apart : Apart t ζ where
  takenIn within _ _ levels ps into motive shown s is of := (frames.filledIn within levels ps into motive shown s).apply (parts s).contained.sort ((parts s).contained.spots is) of
  taken_given := by intros; rw [Eliminator.apply_subst, frames.filled_given]; rfl
  taken_levels put_ := by rw [Eliminator.apply_instL, frames.filled_levels]; rfl
  taken_within more := by intros; rw [Eliminator.apply_map, frames.filled_within]; rfl
/-- What stands for the block. -/
noncomputable def stand : Realised t ζ := gathered (fun s => (parts s).contained) frames.apart
/-- The frames here. -/
abbrev frame (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ ℓ n) (premises : t.Case → Expr ζ ℓ n) (s : Fin t.sorts) : Eliminator ζ ℓ n (parts s).opening.sig := frames.frameIn le_rfl levels ps into motive premises s
/-- A premise is of the type its frame asks. -/
def Shown (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ ℓ n) (premises : t.Case → Expr ζ ℓ n) (case : t.Case) : Prop :=
  E[Γ] ⊢ premises case : (frames.frame levels ps into motive premises case.1).caseFnType E (parts case.1).contained.sort ((parts case.1).contained.case case.2)
/-- What the frames are to say: each is of its block at the type's arguments, and shows what is to be shown by the premises given, to show the same whatever these are; and of each value of the block's own types it says what the frame of that value's type does. -/
structure Says (E : Env ζ) (text : t.Text ζ) : Prop where
  args {ℓ n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {premises : t.Case → Expr ζ ℓ n} (s : Fin t.sorts) :
    (frames.frame levels ps into motive premises s).args = Branching.args (parts s).head ((parts s).contained.at_levels levels) ((parts s).contained.given levels ps)
  what {ℓ n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {premises : t.Case → Expr ζ ℓ n} (s : Fin t.sorts) :
    (frames.frame levels ps into motive premises s).motive (parts s).contained.sort = motive s
  minor {ℓ n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {premises : t.Case → Expr ζ ℓ n} (case : t.Case) :
    (frames.frame levels ps into motive premises case.1).minor (parts case.1).contained.sort ((parts case.1).contained.case case.2) = premises case
  aim {ℓ n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {premises premises' : t.Case → Expr ζ ℓ n} (s : Fin t.sorts) :
    SameAim (frames.frame levels ps into motive premises s) (frames.frame levels ps into motive premises' s)
  alike {ℓ n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {premises premises' : t.Case → Expr ζ ℓ n} (s : Fin t.sorts) :
    ∀ c j, Alike ((frames.frame levels ps into motive premises s).choices (parts s).contained.sort c j) ((frames.frame levels ps into motive premises' s).choices (parts s).contained.sort c j)
  shows {ℓ n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {premises : t.Case → Expr ζ ℓ n} (s : Fin t.sorts) :
    ∀ c j, Shows ((frames.frame levels ps into motive premises s).choices (parts s).contained.sort c j)
  field {ℓ n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {premises : t.Case → Expr ζ ℓ n} (case : t.Case) (held : Fin (t.size case) → Expr ζ ℓ n) (own : Fin (t.holds case)) : ∃ ranks,
    ((frames.frame levels ps into motive premises case.1).field E (parts case.1).contained.sort ((parts case.1).contained.case case.2) (finSumFinEquiv ((parts case.1).seats.seat case.2 own))).subst (Fin.append Subst.id fun f => (parts case.1).contained.holding held (at_field ((parts case.1).opening.field f))) =
      lifting_after (t.arms case own) (fun place => ((text.arm case own place){levels}).subst ((given ps (others held) (t.ahead_low case own)).liftN place)) ranks
        (.ofEliminator ((frames.frame levels ps into motive premises (t.of case own)).subst (Subst.wkN _)) (parts (t.of case own)).contained.sort ((parts (t.of case own)).contained.spots (text.aims levels ps (others held) own)))
/-- What is asked of the frames: that they say so, and that each is well said once the premises at the types before it are, and whole once all are. -/
structure Right (E : Env ζ) (text : t.Text ζ) (order : Fin t.sorts → Nat) : Prop extends frames.Says E text where
  framed {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {premises : t.Case → Expr ζ ℓ n} : E[Γ] ⊢ ok → text.Opens into → E[Γ] ⊢ ps ⊣ text.params{levels} → (∀ s, E[Γ] ⊢ motive s : text.claims levels ps into s (kind frames.stand levels)) → ∀ s,
    (∀ case : t.Case, order case.1 < order s → frames.Shown E Γ levels ps into motive premises case) → Framed E Γ (frames.frame levels ps into motive premises s)
  whole {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {premises : t.Case → Expr ζ ℓ n} : E[Γ] ⊢ ok → text.Opens into → E[Γ] ⊢ ps ⊣ text.params{levels} → (∀ s, E[Γ] ⊢ motive s : text.claims levels ps into s (kind frames.stand levels)) →
    (∀ case, frames.Shown E Γ levels ps into motive premises case) → ∀ s, Eliminates E Γ (frames.frame levels ps into motive premises s)
namespace Right
variable {frames} {order : Fin t.sorts → Nat} (right : frames.Right E text order) {premises premises' : t.Case → Expr ζ ℓ n}
include right
/-- What a frame says of a value of the block's own types is what is to be shown of it. -/
theorem owes {own : Fin (t.holds case)} : owing E (frames.frame levels ps into motive premises case.1) (parts case.1).contained.sort ((parts case.1).contained.case case.2) (fun f => (parts case.1).contained.holding held (at_field ((parts case.1).opening.field f))) (finSumFinEquiv ((parts case.1).seats.seat case.2 own)) (held (at_own own)) = text.hoped levels ps motive case held own := by
  obtain ⟨ranks, is⟩ := right.field (levels := levels) (ps := ps) (into := into) (motive := motive) (premises := premises) case held own
  rw [owing, is, Expr.inst, show (Subst.id.extend (held (at_own own)) : Subst ζ ℓ (n + 1) n) = _ from rfl, lifting_after_at.1, Text.hoped, arms_are]
  simp only [Subst.liftN_id, Expr.subst_id]
  refine congrArg (Ctx.pi · _) ?_
  simp only [Lifting.ofEliminator, Inductive.motiveResult, Expr.subst, Expr.subst_apps, Expr.wk_subst_extend, Expr.subst_id, Subst.extend_last]
  rw [(parts (t.of case own)).seats.spots_apps, right.what, wkN_out]
/-- And what it shows of it is that taken apart. -/
theorem owns {own : Fin (t.holds case)} : (frames.filledIn le_rfl levels ps into motive shown case.1).iotaIH E (parts case.1).contained.sort ((parts case.1).contained.case case.2) (fun f => (parts case.1).contained.holding held (at_field ((parts case.1).opening.field f))) (fun j => posed (parts case.1).opening ((parts case.1).contained.holding held) ((parts case.1).opening.positive j)) (finSumFinEquiv ((parts case.1).seats.seat case.2 own)) =
    onward text frames.stand levels ps into motive shown held own := by
  obtain ⟨ranks, is⟩ := right.field (levels := levels) (ps := ps) (into := into) (motive := motive) (premises := frames.premiseIn le_rfl levels ps into motive shown) case held own
  have value : posed (parts case.1).opening ((parts case.1).contained.holding held) ((parts case.1).opening.positive (finSumFinEquiv ((parts case.1).seats.seat case.2 own))) = held (at_own own) := by
    rw [Opening.posed_is, show (parts case.1).opening.positive (finSumFinEquiv ((parts case.1).seats.seat case.2 own)) = (parts case.1).seats.seat case.2 own from finSumFinEquiv.symm_apply_apply _]
    exact congrArg held ((parts case.1).seats.seat_is case.2 own)
  rw [Eliminator.iotaIH, value]
  refine (congrArg (fun l : Lifting ζ ℓ n => l.value.inst (held (at_own own))) is).trans ?_
  rw [Expr.inst, lifting_after_at.2, onward, arms_are]
  simp only [Subst.liftN_id, Expr.subst_id]
  refine congrArg (Ctx.lam · _) ?_
  simp only [Lifting.ofEliminator]
  rw [Eliminator.apply_subst, Eliminator.subst_subst, Subst.wk_comp_extend, Eliminator.subst_id]
  have there : (frames.filledIn le_rfl levels ps into motive shown (t.of case own)).subst (Subst.wkN (t.arms case own)) = frames.filledIn le_rfl levels (fun p => (ps p).wkN _) into (fun s => (motive s).wkN _) (fun case => (shown case).wkN _) (t.of case own) :=
    frames.filled_given.trans (by simp only [wkN_out]; exact congrArg (frames.filledIn le_rfl levels · into _ _ _) (funext fun p => wkN_out))
  refine (congrArg₂ (fun F is => Eliminator.apply F _ is _) there (funext fun i => (Expr.wk_subst_extend ..).trans (Expr.subst_id _))).trans ?_
  exact congrArg (Eliminator.apply _ _ _) (Subst.extend_last _ _)
/-- What MetaLean gives a premise, whatever the premises. -/
theorem binders (at_ : ∀ s, (parts s).said.At E (parts s).head) : (frames.frame levels ps into motive premises case.1).caseTele E (parts case.1).contained.sort ((parts case.1).contained.case case.2) = premise_binders ((parts case.1).said.block.map le_rfl) (frames.frame levels ps into motive premises' case.1) (parts case.1).contained.sort ((parts case.1).contained.case case.2) := by
  refine (premise_binders_are (I := (parts case.1).said.block.map le_rfl) ?_ fun j => right.shows case.1 _ j).trans (premise_binders_alike (right.aim case.1) fun j => right.alike case.1 _ j)
  rw [right.args, Inductive.map_refl]; exact (at_ case.1).block
/-- Where each type is the other's and those are declared, the premises are what MetaLean asks for, those at the types first in order before the others. -/
theorem premises_typed (contained_ : ∀ s, (parts s).contained.Right E text frames.stand) (at_ : ∀ s, (parts s).said.At E (parts s).head) (stands : ∀ s, (parts s).contained.stand = itself (parts s).opening (parts s).contained.words (parts s).head) (words : text.Right E) (made_ : frames.stand.Made E text) (sane : E ⊢ ok)
    (good : E[Γ] ⊢ ok) (takes : Takes E Γ text frames.stand levels ps into motive shown) (case : t.Case) : frames.Shown E Γ levels ps into motive (frames.premiseIn le_rfl levels ps into motive shown) case := by
  obtain ⟨s, one⟩ := case
  induction s using (measure order).wf.induction with
  | h s ih =>
    have framed := right.framed good takes.allowed takes.params takes.what s fun case before => ih case.1 before case.2
    have typed := (parts s).seats.premise_typed framed (contained_ s) (at_ s) (stands s) words made_ sane good (right.args s) (right.what s) takes.params takes.what one (takes.shows ⟨s, one⟩) fun good_ params_ what_ fits own => by
      rw [frames.frame_given]
      exact (congrArg (TypeEq E _ · _) (right.owes (case := ⟨s, one⟩))).mpr (hoped_typed words good_ params_ what_ fits own)
    refine (congrArg (fun e : Expr ζ ℓ n => E[Γ] ⊢ e : _) ?_).mp typed
    exact congrArg (Ctx.lam _) (right.binders at_ (case := ⟨s, one⟩))
/-- So what takes the values of each apart is well said. -/
theorem eliminates (contained_ : ∀ s, (parts s).contained.Right E text frames.stand) (at_ : ∀ s, (parts s).said.At E (parts s).head) (stands : ∀ s, (parts s).contained.stand = itself (parts s).opening (parts s).contained.words (parts s).head) (words : text.Right E) (made_ : frames.stand.Made E text) (sane : E ⊢ ok)
    (good : E[Γ] ⊢ ok) (takes : Takes E Γ text frames.stand levels ps into motive shown) (s : Fin t.sorts) : Eliminates E Γ (frames.filledIn le_rfl levels ps into motive shown s) :=
  right.whole good takes.allowed takes.params takes.what (right.premises_typed contained_ at_ stands words made_ sane good takes) s
/-- Where each type of a block is one of another block at arguments, as those the block declares itself are and those added for containers, and there are such frames, all of them stand with the recursors wax gives them. -/
theorem stands (order_ : Fin t.sorts → Nat) (contained_ : ∀ s, (parts s).contained.Right E text frames.stand) (tells : ∀ s, (parts s).contained.Tells E text ∨ (parts s).contained.Named frames.stand fun other => order_ other < order_ s) (at_ : ∀ s, (parts s).said.At E (parts s).head)
    (stands : ∀ s, (parts s).contained.stand = itself (parts s).opening (parts s).contained.words (parts s).head) (parted : ∀ s, (parts s).contained.Parted (parts s).opening frames.stand) (words : text.Right E) (sane : E ⊢ ok) : frames.stand.Stands E text := by
  have made_ := contained_made sane words order_ fun s => ⟨_, contained_ s, tells s⟩
  refine contained_stands sane words made_ fun s => ⟨(parts s).contained, (parts s).opening, (parts s).said, (parts s).head, (parts s).seats, contained_ s, at_ s, stands s, parted s, fun {_ _ _ levels ps into motive shown} good takes => ⟨frames.filledIn le_rfl levels ps into motive shown s, ?_⟩⟩
  have whole := right.eliminates contained_ at_ stands words made_ sane good takes
  have taken_ : ∀ {ℓ k : Nat} {Δ : Ctx ζ ℓ 0 k} {levels ps into motive shown} {s : Fin t.sorts} {is is' of of'}, E[Δ] ⊢ ok → Takes E Δ text frames.stand levels ps into motive shown → E[Δ] ⊢ Fin.append ps is ≡ Fin.append ps is' ⊣ (text.all s){levels} → E[Δ] ⊢ of ≡ of' : kind frames.stand levels ps s is →
      E[Δ] ⊢ taken frames.stand levels ps into motive shown s is of : .app ((motive s).apps is) of := fun {_ _ _ levels ps into motive shown s is _ of _} good takes spots same => by
    have := (right.eliminates contained_ at_ stands words made_ sane good takes s).taken (s := (parts s).contained.sort) (is := (parts s).contained.spots is) (is' := (parts s).contained.spots is) (of := of) (of' := of) (by
      rw [show (frames.filledIn le_rfl levels ps into motive shown s).args = _ from right.args s, show (Branching.args (parts s).head ((parts s).contained.at_levels levels) ((parts s).contained.given levels ps)).head = (parts s).head from rfl, (at_ s).block]
      exact (spots_are (parts s).said).mpr (all_are.mp ((contained_ s).spots_fit words spots.left)).2) (by
      rw [show (frames.filledIn le_rfl levels ps into motive shown s).args = _ from right.args s]
      rw [(contained_ s).kind_is, stands] at same; exact same.left)
    rw [show (frames.filledIn le_rfl levels ps into motive shown s).motive (parts s).contained.sort = _ from right.what s, Inductive.motiveResult, (parts s).seats.spots_apps] at this
    exact this
  exact {
    right := whole s
    given_ := right.args s
    what := right.what s
    premise := fun one => (right.minor ⟨s, one⟩).trans (congrArg (Ctx.lam _) (right.binders at_ (case := ⟨s, one⟩)).symm)
    apart := rfl
    hopes := fun {one held} fits own => by
      refine (congrArg (Defeq E _ · _ _) (right.owns (case := ⟨s, one⟩))).mpr ?_
      obtain ⟨good_, fit, value⟩ := owned_given words good takes.params fits own
      have reach := (TeleWF.of_append good_.teleWF).2
      rw [Tele.nil_append] at reach
      exact Ctx.lam_congr reach (taken_ good_ takes.wkN fit value) }
#print axioms stands
end Right
end Frames
end Branching
end Language.Kernel
