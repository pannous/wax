/- A tree with a list of trees, and that list, stand as one block with their recursors: a frame for each says what takes its values apart, that of a tree by what is chosen for its list of trees, which is the frame of such a list; so each computes as wax's rules of the two do, each asking the other. -/
import contained_example
import framed_stand
namespace Language.Kernel
namespace Grove
open Metalean Branching

variable {ζ ζ' : Sigs} {E : Env ζ} {ℓ ℓ' n m : Nat} {Γ : Ctx ζ ℓ 0 n}
variable (rows : Head ζ (.inductive row_opening.sig)) (trees : Head ζ (.inductive tree_opening.sig))
/-! ### What takes the two apart -/

/-- What takes a list of these apart, where what is shown of one is shown elsewhere. -/
def row_elim (into : Metalean.Level ℓ) (what : Expr ζ ℓ n) (premises : Fin 2 → Expr ζ ℓ n) : BlockElim ζ ℓ n row_opening.sig :=
  ⟨into, fun _ => what, fun _ c => premises c, fun s c j => choosing row_opening (case := ⟨s, c⟩) (fun _ => .input) (row_opening.positive j)⟩
/-- What a tree is taken apart with, by these premises for a tree and for lists of trees. -/
def tree_frame (levels : Fin 0 → Metalean.Level ℓ) (ps : Fin 1 → Expr ζ ℓ n) (into : Metalean.Level ℓ) (what : Fin 2 → Expr ζ ℓ n) (at_tree : Expr ζ ℓ n) (at_rows : Fin 2 → Expr ζ ℓ n) : Eliminator ζ ℓ n tree_opening.sig :=
  ⟨args trees levels ps, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, into, fun _ => what 0, fun _ _ => at_tree, fun s c j => choosing tree_opening (case := ⟨s, c⟩) (fun _ => .nested (row_elim into ((what 1).wkN 1) fun c => (at_rows c).wkN 1) fun _ => .leaf) (tree_opening.positive j)⟩
/-- And a list of trees, by the same. -/
def row_frame (levels : Fin 0 → Metalean.Level ℓ) (ps : Fin 1 → Expr ζ ℓ n) (into : Metalean.Level ℓ) (what : Fin 2 → Expr ζ ℓ n) (at_tree : Expr ζ ℓ n) (at_rows : Fin 2 → Expr ζ ℓ n) : Eliminator ζ ℓ n row_opening.sig :=
  tied (ds := fun _ => .leaf 0) (tree_frame trees levels ps into what at_tree at_rows) rows (fun p : Fin 0 => p.elim0) (fun p : Fin 0 => p.elim0) (fun _ => .leaf fun i : Fin 0 => i.elim0) (row_elim into (what 1) at_rows) fun _ => .leaf
section
variable {rows trees} {levels : Fin 0 → Metalean.Level ℓ} {ps : Fin 1 → Expr ζ ℓ n} {into : Metalean.Level ℓ} {what : Fin 2 → Expr ζ ℓ n} {at_tree : Expr ζ ℓ n} {at_rows : Fin 2 → Expr ζ ℓ n}
theorem none_same {X : Type} {f g : Fin 0 → X} : f = g := funext fun i => i.elim0
/-- Nothing else is said of a list there. -/
theorem tied_any {F : Eliminator ζ ℓ n tree_opening.sig} {us : Fin 0 → Metalean.Level ℓ} {qs : Fin 0 → Expr ζ ℓ n} {of : Fin 1 → PosField ζ ℓ n (.leaf 0 : FieldSig tree_opening.sig.toIndArity)} {b : BlockElim ζ ℓ n row_opening.sig} :
    tied (ds := fun _ => .leaf 0) F rows us qs of b (fun _ => .leaf) = tied (ds := fun _ => .leaf 0) F rows (fun p : Fin 0 => p.elim0) (fun p : Fin 0 => p.elim0) (fun _ => .leaf fun i : Fin 0 => i.elim0) b fun _ => .leaf := by
  obtain rfl : us = fun p => p.elim0 := none_same
  obtain rfl : qs = fun p => p.elim0 := none_same
  obtain rfl : of = fun _ => .leaf fun i : Fin 0 => i.elim0 := funext fun i => by cases of i; congr! 1
  rfl
theorem row_elim_subst {of : Expr ζ ℓ n} {premises : Fin 2 → Expr ζ ℓ n} {σ : Subst ζ ℓ n m} : (row_elim into of premises).subst σ = row_elim into (of.subst σ) fun c => (premises c).subst σ := by
  simp only [row_elim, BlockElim.subst]; congr 1; funext s c j; exact choosing_subst (o := row_opening) (case := ⟨s, c⟩) (row_opening.positive j)
theorem tree_frame_subst {σ : Subst ζ ℓ n m} : (tree_frame trees levels ps into what at_tree at_rows).subst σ = tree_frame trees levels (fun p => (ps p).subst σ) into (fun s => (what s).subst σ) (at_tree.subst σ) fun c => (at_rows c).subst σ := by
  simp only [tree_frame, Eliminator.subst, args_subst]; congr 1
  · exact funext fun i => i.elim0
  · exact funext fun i => i.elim0
  · funext s c j
    refine (choosing_subst (o := tree_opening) (case := ⟨s, c⟩) (tree_opening.positive j)).trans (congrArg (choosing tree_opening · _) (funext fun _ => ?_))
    exact congrArg (fun b => FieldElim.nested b _) (row_elim_subst.trans (by simp only [away]))
theorem row_frame_subst {σ : Subst ζ ℓ n m} : (row_frame rows trees levels ps into what at_tree at_rows).subst σ = row_frame rows trees levels (fun p => (ps p).subst σ) into (fun s => (what s).subst σ) (at_tree.subst σ) fun c => (at_rows c).subst σ := by
  rw [row_frame, tied_subst, tree_frame_subst, row_elim_subst]
  exact tied_any
section
variable (put_ : Param ℓ → Metalean.Level ℓ')
theorem row_elim_instL {of : Expr ζ ℓ n} {premises : Fin 2 → Expr ζ ℓ n} : (row_elim into of premises).instL put_ = row_elim (into{put_}) (of{put_}) fun c => (premises c){put_} := by
  simp only [row_elim, BlockElim.instL]; congr 1; funext s c j; exact choosing_instL put_ (o := row_opening) (case := ⟨s, c⟩) (row_opening.positive j)
theorem tree_frame_instL : (tree_frame trees levels ps into what at_tree at_rows){put_} = tree_frame trees (fun p => (levels p){put_}) (fun p => (ps p){put_}) (into{put_}) (fun s => (what s){put_}) (at_tree{put_}) fun c => (at_rows c){put_} := by
  change Eliminator.instL _ _ = _
  simp only [tree_frame, Eliminator.instL, args_instL]; congr 1
  · exact funext fun i => i.elim0
  · exact funext fun i => i.elim0
  · exact funext fun i => i.elim0
  · funext s c j
    refine (choosing_instL put_ (o := tree_opening) (case := ⟨s, c⟩) (tree_opening.positive j)).trans (congrArg (choosing tree_opening · _) (funext fun _ => ?_))
    exact congrArg (fun b => FieldElim.nested b _) ((row_elim_instL put_).trans (by simp only [Expr.wkN_instL]))
theorem row_frame_instL : (row_frame rows trees levels ps into what at_tree at_rows){put_} = row_frame rows trees (fun p => (levels p){put_}) (fun p => (ps p){put_}) (into{put_}) (fun s => (what s){put_}) (at_tree{put_}) fun c => (at_rows c){put_} := by
  rw [row_frame, tied_instL, tree_frame_instL, row_elim_instL]
  exact tied_any
end
section
variable (within : ζ ≤ ζ')
theorem row_elim_map {of : Expr ζ ℓ n} {premises : Fin 2 → Expr ζ ℓ n} : (row_elim into of premises).map within = row_elim into (of.map within) fun c => (premises c).map within := by
  simp only [row_elim, BlockElim.map]; congr 1; funext s c j; exact choosing_map within (o := row_opening) (case := ⟨s, c⟩) (row_opening.positive j)
theorem tree_frame_map : (tree_frame trees levels ps into what at_tree at_rows).map within = tree_frame (trees.map within) levels (fun p => (ps p).map within) into (fun s => (what s).map within) (at_tree.map within) fun c => (at_rows c).map within := by
  simp only [tree_frame, Eliminator.map, args_map]; congr 1
  · exact funext fun i => i.elim0
  · exact funext fun i => i.elim0
  · funext s c j
    refine (choosing_map within (o := tree_opening) (case := ⟨s, c⟩) (tree_opening.positive j)).trans (congrArg (choosing tree_opening · _) (funext fun _ => ?_))
    exact congrArg (fun b => FieldElim.nested b _) ((row_elim_map within).trans (by simp only [Expr.map_wkN]))
theorem row_frame_map : (row_frame rows trees levels ps into what at_tree at_rows).map within = row_frame (rows.map within) (trees.map within) levels (fun p => (ps p).map within) into (fun s => (what s).map within) (at_tree.map within) fun c => (at_rows c).map within := by
  rw [row_frame, tied_map, tree_frame_map, row_elim_map]
  exact tied_any
end
end
/-! ### The parts and their frames -/

/-- Where in the tree MetaLean declares its list of trees is found, and in a list its first and the others. -/
def tree_seats : (tree_part rows trees).Seats tree_opening where
  index_is i := i.elim0
  seat _ _ := .inl (0 : Fin 1)
  seat_is one own := by
    obtain rfl := Fin.eq_zero one; obtain rfl := Fin.eq_zero own; rfl
def row_seat : (one : Fin 2) → Fin (one.val + one.val) → row_opening.Positive (case := ⟨0, one⟩) 
  | 1, ⟨0, _⟩ => .inl (0 : Fin 1)
  | 1, ⟨1, _⟩ => .inr (0 : Fin 1)
def row_seats : (row_part rows trees).Seats row_opening where
  index_is i := i.elim0
  seat one := row_seat one
  seat_is one own := by
    match one, own with
    | 1, ⟨0, _⟩ => rfl
    | 1, ⟨1, _⟩ => rfl
/-- The two as parts of one block. -/
noncomputable def grove_parts (s : Fin grove.sorts) : Part grove ζ s where
  contained := parts rows trees s
  opening := match s with | 0 => tree_opening | 1 => row_opening
  said := match s with | 0 => tree_said rows (own_tree trees) | 1 => row_said
  head := match s with | 0 => trees | 1 => rows
  seats := match s with | 0 => tree_seats rows trees | 1 => row_seats rows trees
/-- What takes values of the two apart, whatever the premises. -/
noncomputable def grove_frames : Frames (t := grove) (grove_parts rows trees) where
  frameIn within _ _ levels ps into what premises
    | 0 => tree_frame (trees.map within) levels ps into what (premises ⟨0, (0 : Fin 1)⟩) fun c => premises ⟨1, c⟩
    | 1 => row_frame (rows.map within) (trees.map within) levels ps into what (premises ⟨0, (0 : Fin 1)⟩) fun c => premises ⟨1, c⟩
  frame_given {_ _ _ _ _ _ _ _ _ _ s _} := match s with | 0 => tree_frame_subst | 1 => row_frame_subst
  frame_levels {_ _ _ _ _ _ _ _ _ _ s} put_ := match s with | 0 => tree_frame_instL put_ | 1 => row_frame_instL put_
  frame_within {_ _ _} more {_ _ _ _ _ _ _ s} := match s with
    | 0 => (tree_frame_map more).trans (by rw [Head.map_map])
    | 1 => (row_frame_map more).trans (by rw [Head.map_map, Head.map_map])
/-- What stands for the two, and for a value of each taken apart. -/
noncomputable def grove_whole : Realised grove ζ := (grove_frames rows trees).stand
/-! ### That it stands -/

section
variable {rows trees} (sane : E ⊢ ok) (row_at : (E.get rows).block = (row_said (ζ := ζ)).block) (tree_at : (tree_said rows (own_tree trees)).At E trees) {levels : Fin 0 → Metalean.Level ℓ} {ps : Fin 1 → Expr ζ ℓ n} {into : Metalean.Level ℓ} {what : Fin 2 → Expr ζ ℓ n} {at_tree : Expr ζ ℓ n} {at_rows : Fin 2 → Expr ζ ℓ n}
/-- Each choice shows something of each value. -/
theorem tree_shows (s c j) : Shows ((tree_frame trees levels ps into what at_tree at_rows).choices s c j) := choosing_shows (o := tree_opening) (case := ⟨s, c⟩) (fun _ => .nested fun _ => .leaf) (tree_opening.positive j)
theorem row_shows (s c j) : Shows ((row_frame rows trees levels ps into what at_tree at_rows).choices s c j) := choosing_shows (o := row_opening) (case := ⟨s, c⟩) (fun _ => .input) (row_opening.positive j)
/-- What a list of trees is taken apart with is what MetaLean makes of what is chosen for that field of a tree. -/
theorem row_frame_is {us : Fin 0 → Metalean.Level ℓ} {qs : Fin 0 → Expr ζ ℓ n} {of : Fin 1 → PosField ζ ℓ n (.leaf 0 : FieldSig tree_opening.sig.toIndArity)} :
    added (ds := fun _ => .leaf 0) E (tree_frame trees levels ps into what at_tree at_rows) rows us qs of (row_elim into (what 1) at_rows) (fun _ => .leaf) = row_frame rows trees levels ps into what at_tree at_rows :=
  (tied_is fun _ => .leaf).trans tied_any
include row_at in
/-- And that is well said, once what is shown at each case of a list is. -/
theorem rows_chosen (what_rows : E[Γ] ⊢ what 1 : (row_frame rows trees levels ps into what at_tree at_rows).motiveType 0 E) (premises : ∀ c, E[Γ] ⊢ at_rows c : (row_frame rows trees levels ps into what at_tree at_rows).caseFnType E 0 c) {us : Fin 0 → Metalean.Level ℓ} {qs is : Fin 0 → Expr ζ ℓ n} {of : Fin 1 → PosField ζ ℓ n (.leaf 0 : FieldSig tree_opening.sig.toIndArity)} :
    ChoiceEq E Γ (tree_frame trees levels ps into what at_tree at_rows) (tree_frame trees levels ps into what at_tree at_rows) (.nested (t := 0) (ds := fun _ => .leaf 0) rows us qs of is) (.nested (t := 0) (ds := fun _ => .leaf 0) rows us qs of is) (.nested (row_elim into (what 1) at_rows) fun _ => .leaf) (.nested (row_elim into (what 1) at_rows) fun _ => .leaf) := by
  have leaf : ∀ {k : Nat} {Δ : Ctx ζ ℓ 0 k} {F : Eliminator ζ ℓ k tree_opening.sig} (field : PosField ζ ℓ k (.leaf 0 : FieldSig tree_opening.sig.toIndArity)), E[Δ] ⊢ [F; field] .leaf ≡ [F; field] .leaf := fun field => by cases field; exact .leaf
  refine .nested (fun _ => leaf _) (.inl (by rw [row_at]; exact ⟨by change (!false && (decide (Metalean.Level.one ≤ Metalean.Level.one) || _ || _ || _)) = true; simp, .inr le_rfl⟩)) (fun s => ?_) (fun s c => ?_) (fun s c j => ?_)
  · obtain rfl := Fin.eq_zero s
    exact (congrArg (fun G => Defeq E Γ _ _ (Eliminator.motiveType G 0 E)) row_frame_is).mpr what_rows
  · obtain rfl := Fin.eq_zero s
    exact (congrArg (fun G => Defeq E Γ _ _ (Eliminator.caseFnType E G 0 c)) row_frame_is).mpr (premises c)
  · change E[_] ⊢ [_; PosField.subst _ (PosField.instL _ (((E.get rows).block.ctors s c).positive j))] _ ≡ [_; PosField.subst _ (PosField.instL _ (((E.get rows).block.ctors s c).positive j))] _
    rw [row_at]
    exact choosing_same (o := row_opening) (case := ⟨s, c⟩) row_said (fun _ => .input) (row_opening.positive j)
variable {apart : Apart grove ζ} {shown : grove.Case → Expr ζ ℓ n}
theorem claims_tree : (grove_text (ζ := ζ)).claims levels ps into (0 : Fin 2) (kind (groves rows trees apart) levels) = .forallE (trees_of trees (ps 0)) (.sort into) := congrArg (Expr.forallE · _) (tree_kind (ps := ps))
theorem claims_rows : (grove_text (ζ := ζ)).claims levels ps into (1 : Fin 2) (kind (groves rows trees apart) levels) = .forallE (rows_of rows (trees_of trees (ps 0))) (.sort into) := congrArg (Expr.forallE · _) (row_kind (ps := ps))
include tree_at in
theorem tree_motive {s} : (tree_frame trees levels ps into what at_tree at_rows).motiveType s E = .forallE (trees_of trees (ps 0)) (.sort into) := by
  obtain rfl := Fin.eq_zero s
  rw [Eliminator.motiveType, show (tree_frame trees levels ps into what at_tree at_rows).args.head = trees from rfl, tree_at.block]
  refine congrArg (Expr.forallE · (.sort into)) ?_
  change IndArgs.ind ((args trees levels ps).subst (Subst.wkN 0)) 0 _ = _
  rw [show (Subst.wkN 0 : Subst ζ ℓ n n) = Subst.id from rfl, IndArgs.subst_id]; exact trees_any trees
theorem row_frame_args : (row_frame rows trees levels ps into what at_tree at_rows).args = args rows (fun p : Fin 0 => p.elim0) fun _ : Fin 1 => trees_of trees (ps 0) := by
  change (⟨rows, _, _, fun i => _⟩ : IndArgs ζ ℓ n row_opening.sig) = ⟨rows, _, _, _⟩
  congr 1
  · exact none_same
  · funext i
    change IndArgs.ind ((args trees levels ps).subst (Subst.wkN 0)) 0 _ = _
    rw [show (Subst.wkN 0 : Subst ζ ℓ n n) = Subst.id from rfl, IndArgs.subst_id]; exact trees_any trees
include row_at in
theorem row_motive {s} : (row_frame rows trees levels ps into what at_tree at_rows).motiveType s E = .forallE (rows_of rows (trees_of trees (ps 0))) (.sort into) := by
  obtain rfl := Fin.eq_zero s
  rw [Eliminator.motiveType, row_frame_args, show (args rows (fun p : Fin 0 => p.elim0) fun _ : Fin 1 => trees_of trees (ps 0) : IndArgs ζ ℓ n row_opening.sig).head = rows from rfl, row_at]
  refine congrArg (Expr.forallE · (.sort into)) ?_
  change IndArgs.ind ((args rows _ _).subst (Subst.wkN 0)) 0 _ = _
  rw [show (Subst.wkN 0 : Subst ζ ℓ n n) = Subst.id from rfl, IndArgs.subst_id]; exact rows_any rows
include tree_at in
theorem tree_field_is {fs : Fin 1 → Expr ζ ℓ n} (j) : ((tree_frame trees levels ps into what at_tree at_rows).field E 0 0 j).subst (Fin.append Subst.id fs) = .ofEliminator (row_frame rows trees levels ps into what at_tree at_rows) 0 fun i : Fin 0 => i.elim0 := by
  have first : (tree_frame trees levels ps into what at_tree at_rows).field E 0 0 j = .ofEliminator ((row_frame rows trees levels ps into what at_tree at_rows).subst (Subst.wkN 1)) 0 fun i : Fin 0 => i.elim0 := by
    rw [Eliminator.field, IndArgs.posField, show (tree_frame trees levels ps into what at_tree at_rows).args.head = trees from rfl, tree_at.block]
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [tree_frame_subst, row_frame_subst]
    simp only [wkN_out]
    change PosField.interpret E _ (.nested rows _ _ _ _) (.nested (row_elim into ((what 1).wkN 1) fun c => (at_rows c).wkN 1) fun _ => .leaf) = _
    rw [PosField.interpret]
    exact congrArg₂ (fun F is => Lifting.ofEliminator F (0 : Fin 1) is) row_frame_is none_same
  rw [first, Lifting.ofEliminator_subst, Eliminator.subst_subst, show (Subst.wkN 1).comp (Fin.append Subst.id fs) = (Subst.id : Subst ζ ℓ n n) from funext fun v => Fin.append_left _ _ v, Eliminator.subst_id]
  exact congrArg _ none_same
include row_at in
theorem row_field_is {c : Fin 2} {fs : Fin 0 → Expr ζ ℓ n} (one : row_opening.Positive (case := ⟨0, c⟩)) : ((row_frame rows trees levels ps into what at_tree at_rows).field E 0 c (finSumFinEquiv one)).subst (Fin.append Subst.id fs) = match one with
    | .inl _ => .ofEliminator (tree_frame trees levels ps into what at_tree at_rows) 0 fun i : Fin 0 => i.elim0
    | .inr _ => .ofEliminator (row_frame rows trees levels ps into what at_tree at_rows) 0 fun i : Fin 0 => i.elim0 := by
  have none_given : ∀ {k : Nat} {xs : Fin 0 → Expr ζ ℓ k}, (Fin.append Subst.id xs : Subst ζ ℓ (k + 0) k) = Subst.id := funext fun v => Fin.append_left Subst.id _ v
  rw [none_given, Lifting.subst_id, Eliminator.field, IndArgs.posField, show (row_frame rows trees levels ps into what at_tree at_rows).args.head = rows from rfl, row_at]
  rw [show (Subst.wkN 0 : Subst ζ ℓ n n) = Subst.id from rfl, Eliminator.subst_id]
  have each : ∀ (σ : Subst ζ ℓ (0 + 0) n) (own : Fin 0 → Metalean.Level ℓ) (one : row_opening.Positive (case := ⟨0, c⟩)), PosField.interpret (ι := row_opening.sig) (d := row_opening.shape one) E (row_frame rows trees levels ps into what at_tree at_rows) (((row_said.positive one).instL own).subst σ) (choosing row_opening (fun _ => .input) one) = match one with
      | .inl _ => .ofEliminator (tree_frame trees levels ps into what at_tree at_rows) 0 fun i : Fin 0 => i.elim0
      | .inr _ => .ofEliminator (row_frame rows trees levels ps into what at_tree at_rows) 0 fun i : Fin 0 => i.elim0 := fun σ own one => by
    cases one with
    | inl =>
      change PosField.interpret (ι := row_opening.sig) E _ (.input _) .input = _
      rw [PosField.interpret, none_given, Lifting.subst_id]
      change shown (Eliminator.subst (Subst.wkN 0) (tree_frame trees levels ps into what at_tree at_rows)) (.leaf _) .leaf = _
      rw [show (Subst.wkN 0 : Subst ζ ℓ n n) = Subst.id from rfl, Eliminator.subst_id]
      exact congrArg (Lifting.ofEliminator (tree_frame trees levels ps into what at_tree at_rows) (0 : Fin 1)) none_same
    | inr own =>
      change PosField.interpret (ι := row_opening.sig) E _ (.leaf _) .leaf = _
      rw [PosField.interpret]
      exact congrArg (Lifting.ofEliminator (row_frame rows trees levels ps into what at_tree at_rows) (0 : Fin 1)) none_same
  exact (each _ _ (row_opening.positive (finSumFinEquiv one))).trans (by rw [show row_opening.positive (case := ⟨0, c⟩) (finSumFinEquiv one) = one from finSumFinEquiv.symm_apply_apply one])
/-- What the two are taken apart with is well said, but for the premises. -/
structure Says (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (rows : Head ζ (.inductive row_opening.sig)) (trees : Head ζ (.inductive tree_opening.sig)) (ps : Fin 1 → Expr ζ ℓ n) (into : Metalean.Level ℓ) (what : Fin 2 → Expr ζ ℓ n) : Prop where
  param : E[Γ] ⊢ ps 0 : .sort .one
  of_tree : E[Γ] ⊢ what 0 : .forallE (trees_of trees (ps 0)) (.sort into)
  of_rows : E[Γ] ⊢ what 1 : .forallE (rows_of rows (trees_of trees (ps 0))) (.sort into)
theorem row_input {i} : inputLifting (row_frame rows trees levels ps into what at_tree at_rows) i = .ofEliminator (tree_frame trees levels ps into what at_tree at_rows) 0 fun i : Fin 0 => i.elim0 := by
  change shown (Eliminator.subst (Subst.wkN 0) (tree_frame trees levels ps into what at_tree at_rows)) (.leaf _) .leaf = _
  rw [show (Subst.wkN 0 : Subst ζ ℓ n n) = Subst.id from rfl, Eliminator.subst_id]
  exact congrArg (Lifting.ofEliminator (tree_frame trees levels ps into what at_tree at_rows) (0 : Fin 1)) none_same
include row_at tree_at in
theorem row_framed (good : E[Γ] ⊢ ok) (of_ : Says E Γ rows trees ps into what) : Framed E Γ (row_frame rows trees levels ps into what at_tree at_rows) where
  params p := p.elim0
  inputs i := by
    rw [show (row_frame rows trees levels ps into what at_tree at_rows).args.head = rows from rfl, row_at, row_input]
    have type : (Lifting.ofEliminator (tree_frame trees levels ps into what at_tree at_rows) 0 fun i : Fin 0 => i.elim0).type = trees_of trees (ps 0) := trees_any trees
    have lies := trees_typed tree_at of_.param
    refine ⟨?_, rfl, ?_⟩
    · rw [type]; change E[Γ] ⊢ _ : .sort (Metalean.Level.one{_}); simpa using lies
    · rw [type]
      have := (of_.of_tree.wk (trees_of trees (ps 0))).app (CtxWF.varLast (good.snoc ⟨_, lies⟩))
      exact this
  motive s := by rw [row_motive row_at]; exact of_.of_rows
  choices s c j := by
    rw [IndArgs.posField, show (row_frame rows trees levels ps into what at_tree at_rows).args.head = rows from rfl, row_at]
    exact choosing_same (o := row_opening) (case := ⟨s, c⟩) row_said (fun _ => .input) (row_opening.positive j)
include row_at tree_at in
theorem tree_framed (of_ : Says E Γ rows trees ps into what) (premises : ∀ c, E[Γ] ⊢ at_rows c : (row_frame rows trees levels ps into what at_tree at_rows).caseFnType E 0 c) : Framed E Γ (tree_frame trees levels ps into what at_tree at_rows) where
  params := (args_same (η := trees) (tree_said rows (own_tree trees)) tree_at (one_fits (σ := ps) of_.param)).params
  inputs i := i.elim0
  motive s := by rw [tree_motive tree_at]; exact of_.of_tree
  choices s c_ j := by
    rw [IndArgs.posField, show (tree_frame trees levels ps into what at_tree at_rows).args.head = trees from rfl, tree_at.block, tree_frame_subst]
    simp only [wkN_out]
    refine choosing_same (o := tree_opening) (case := ⟨s, c_⟩) (tree_said rows (own_tree trees)) (fun _ => rows_chosen row_at (levels := levels) (what := fun s => (what s).wkN 1) ?_ fun c => ?_) (tree_opening.positive j)
    · have := ((congrArg (Defeq E Γ _ _) (row_motive (s := 0) (what := what) (at_tree := at_tree) (at_rows := at_rows) (levels := levels) row_at)).mpr of_.of_rows).wkN (Δ := ((tree_said rows (own_tree trees)).block.ctors s c_).ordinaryFieldTele levels fun p => ps (tree_opening.param p))
      rw [Eliminator.motiveType_wkN, row_frame_subst] at this
      simp only [wkN_out] at this
      exact this
    · have := (premises c).wkN (Δ := ((tree_said rows (own_tree trees)).block.ctors s c_).ordinaryFieldTele levels fun p => ps (tree_opening.param p))
      rw [Eliminator.caseFnType_wkN, row_frame_subst] at this
      simp only [wkN_out] at this
      exact this
theorem row_given : (row_part rows trees).given levels ps = fun _ => trees_of trees (ps 0) := funext fun _ => by
  change Expr.subst ps (InstLevel.inst levels (own_tree trees)) = _
  rw [own_tree, trees_of, own_kind_instL, own_kind_subst]; exact trees_any trees
theorem row_aims {at_tree' : Expr ζ ℓ n} {at_rows' : Fin 2 → Expr ζ ℓ n} : SameAim (row_frame rows trees levels ps into what at_tree at_rows) (row_frame rows trees levels ps into what at_tree' at_rows') :=
  ⟨row_frame_args.trans row_frame_args.symm, funext fun i => by
    have one := congrArg Lifting.predicate (row_input (rows := rows) (trees := trees) (levels := levels) (ps := ps) (into := into) (what := what) (at_tree := at_tree) (at_rows := at_rows) (i := i))
    have other := congrArg Lifting.predicate (row_input (rows := rows) (trees := trees) (levels := levels) (ps := ps) (into := into) (what := what) (at_tree := at_tree') (at_rows := at_rows') (i := i))
    exact one.trans other.symm, rfl⟩
theorem says_so {apart : Apart grove ζ} (params : E[Γ] ⊢ ps ⊣ (grove_text (ζ := ζ)).params{levels}) (what_ : ∀ s, E[Γ] ⊢ what s : grove_text.claims levels ps into s (kind (groves rows trees apart) levels)) : Says E Γ rows trees ps into what :=
  ⟨one_same.mp params, claims_tree (apart := apart) ▸ what_ (0 : Fin 2), claims_rows (apart := apart) ▸ what_ (1 : Fin 2)⟩
variable {premises : grove.Case → Expr ζ ℓ n}
theorem tree_frame_here : (grove_frames rows trees).frame levels ps into what premises (0 : Fin 2) = tree_frame trees levels ps into what (premises ⟨0, (0 : Fin 1)⟩) fun c => premises ⟨1, c⟩ := by
  change tree_frame (trees.map le_rfl) levels ps into what _ _ = _; rw [Head.map_refl]
theorem row_frame_here : (grove_frames rows trees).frame levels ps into what premises (1 : Fin 2) = row_frame rows trees levels ps into what (premises ⟨0, (0 : Fin 1)⟩) fun c => premises ⟨1, c⟩ := by
  change row_frame (rows.map le_rfl) (trees.map le_rfl) levels ps into what (premises ⟨0, (0 : Fin 1)⟩) (fun c => premises ⟨1, c⟩) = _; rw [Head.map_refl, Head.map_refl]
/-- A premise at a list of trees is what MetaLean asks for where it is as the frame says. -/
theorem rows_shown (is : ∀ c : Fin 2, (grove_frames rows trees).Shown E Γ levels ps into what premises ⟨1, c⟩) (c : Fin 2) : E[Γ] ⊢ premises ⟨1, c⟩ : (row_frame rows trees levels ps into what (premises ⟨0, (0 : Fin 1)⟩) fun c => premises ⟨1, c⟩).caseFnType E 0 c :=
  (congrArg (fun F : Eliminator ζ ℓ n row_opening.sig => E[Γ] ⊢ premises ⟨1, c⟩ : F.caseFnType E 0 c) row_frame_here).mp (is c)
include row_at tree_at in
/-- What a frame says of a tree or a list of trees that a case holds is what the frame of that says. -/
theorem frames_field : ∀ (case : grove.Case) (held : Fin (grove.size case) → Expr ζ ℓ n) (own : Fin (grove.holds case)),
    (((grove_frames rows trees).frame levels ps into what premises case.1).field E (grove_parts rows trees case.1).contained.sort ((grove_parts rows trees case.1).contained.case case.2) (finSumFinEquiv ((grove_parts rows trees case.1).seats.seat case.2 own))).subst (Fin.append Subst.id fun f => (grove_parts rows trees case.1).contained.holding held (at_field ((grove_parts rows trees case.1).opening.field f))) =
      lifting_after (grove.arms case own) (fun place => ((grove_text.arm case own place){levels}).subst ((given ps (others held) (grove.ahead_low case own)).liftN place)) (fun _ => .zero)
        (.ofEliminator (((grove_frames rows trees).frame levels ps into what premises (grove.of case own)).subst (Subst.wkN _)) (grove_parts rows trees (grove.of case own)).contained.sort ((grove_parts rows trees (grove.of case own)).contained.spots (grove_text.aims levels ps (others held) own)))
  | ⟨(0 : Fin 2), one⟩, held, own => by
    obtain rfl := Fin.eq_zero one
    refine ((congrArg (fun F : Eliminator ζ ℓ n tree_opening.sig => (F.field E (0 : Fin 1) (0 : Fin 1) _).subst _) tree_frame_here).trans (tree_field_is tree_at _)).trans ?_
    exact Eq.symm ((congrArg (fun F : Eliminator ζ ℓ n row_opening.sig => Lifting.ofEliminator F (0 : Fin 1) _) ((Eliminator.subst_id _).trans row_frame_here)).trans (congrArg _ none_same))
  | ⟨(1 : Fin 2), (1 : Fin 2)⟩, held, ⟨0, _⟩ => by
    refine ((congrArg (fun F : Eliminator ζ ℓ n row_opening.sig => (F.field E (0 : Fin 1) (1 : Fin 2) _).subst _) row_frame_here).trans (row_field_is row_at _)).trans ?_
    exact Eq.symm ((congrArg (fun F : Eliminator ζ ℓ n tree_opening.sig => Lifting.ofEliminator F (0 : Fin 1) _) ((Eliminator.subst_id _).trans tree_frame_here)).trans (congrArg _ none_same))
  | ⟨(1 : Fin 2), (1 : Fin 2)⟩, held, ⟨1, _⟩ => by
    refine ((congrArg (fun F : Eliminator ζ ℓ n row_opening.sig => (F.field E (0 : Fin 1) (1 : Fin 2) _).subst _) row_frame_here).trans (row_field_is row_at _)).trans ?_
    exact Eq.symm ((congrArg (fun F : Eliminator ζ ℓ n row_opening.sig => Lifting.ofEliminator F (0 : Fin 1) _) ((Eliminator.subst_id _).trans row_frame_here)).trans (congrArg _ none_same))
include sane row_at tree_at in
/-- Both frames are as asked: that of a tree once the premises at lists of trees are. -/
theorem frames_right : (grove_frames rows trees).Right E grove_text fun s : Fin 2 => 1 - s.val where
  args {_ _ _ _ _ _ _} s := match s with
    | 0 => (congrArg Eliminator.args tree_frame_here).trans (congrArg₂ (args trees) none_same (funext fun p => by obtain rfl := Fin.eq_zero p; rfl))
    | 1 => (congrArg Eliminator.args row_frame_here).trans (row_frame_args.trans (congrArg₂ (args rows) none_same row_given.symm))
  what s := match s with | 0 => rfl | 1 => rfl
  minor case := match case with | ⟨0, one⟩ => by obtain rfl := Fin.eq_zero one; rfl | ⟨1, _⟩ => rfl
  aim {_ _ _ _ _ _ _ _} s := match s with
    | 0 => by rw [tree_frame_here, tree_frame_here]; exact ⟨rfl, funext fun i => i.elim0, rfl⟩
    | 1 => by rw [row_frame_here, row_frame_here]; exact row_aims
  alike {_ _ _ _ _ _ _ _} s := match s with
    | 0 => fun c j => choosing_alike (o := tree_opening) (case := ⟨0, c⟩) (fun _ => .nested fun _ => .leaf) (tree_opening.positive j)
    | 1 => fun c j => by rw [row_frame_here, row_frame_here]; exact .itself (ι := row_opening.sig) _
  shows {_ _ _ _ _ _ _} s := match s with
    | 0 => tree_shows 0
    | 1 => fun c j => by rw [row_frame_here]; exact row_shows 0 c j
  field case held own := ⟨fun _ => .zero, frames_field row_at tree_at case held own⟩
  framed {_ _ _ _ _ _ _ _} good _ params what_ s before := match s with
    | 0 => tree_frame_here ▸ tree_framed row_at tree_at (says_so params what_) (rows_shown fun c => before ⟨1, c⟩ (by change 1 - 1 < 1 - 0; omega))
    | 1 => row_frame_here ▸ row_framed row_at tree_at good (says_so params what_)
  whole {_ _ Γ levels ps into what premises} good _ params what_ shown := by
    have both := says_so params what_
    have at_rows := rows_shown fun c => shown ⟨1, c⟩
    have one : Eliminates E Γ (tree_frame trees levels ps into what (premises ⟨0, (0 : Fin 1)⟩) fun c => premises ⟨1, c⟩) := {
      toFramed := tree_framed row_at tree_at both at_rows
      values := fun i => i.elim0
      allowed := .inl (by
        change (E.get trees).block.LargeElim E
        rw [tree_at.block]; exact ⟨by change (!false && (decide (Metalean.Level.one ≤ Metalean.Level.one) || _ || _ || _)) = true; simp, .inr le_rfl⟩)
      minor := fun s c => by
        obtain rfl := Fin.eq_zero s; obtain rfl := Fin.eq_zero c
        exact (congrArg (fun F : Eliminator ζ _ _ tree_opening.sig => E[Γ] ⊢ premises ⟨0, (0 : Fin 1)⟩ : F.caseFnType E 0 0) tree_frame_here).mp (shown ⟨0, (0 : Fin 1)⟩) }
    intro s
    match s with
    | 0 => exact tree_frame_here ▸ one
    | 1 =>
      have := one.added (Δ := (.snoc .nil (.sort .one) : Ctx ζ 0 0 1)) (ps' := fun p : Fin 1 => .var p) (σ := ps) (us := fun p : Fin 0 => p.elim0) (qs := fun p : Fin 0 => p.elim0) (args' := fun _ => .leaf fun i : Fin 0 => i.elim0) (is' := fun i : Fin 0 => i.elim0) (η := rows) (t := 0) (ds := fun _ => .leaf 0) (b := row_elim into (what 1) fun c => premises ⟨1, c⟩) (es := fun _ => .leaf) sane good grove_params (funext fun p => by obtain rfl := Fin.eq_zero p; rfl) params
        (by
          change PosFieldWF E (E.get trees).block _ _ _
          exact .nested (fun p : Fin 0 => p.elim0) (fun _ => .leaf fun i : Fin 0 => i.elim0) (fun _ => by rw [row_at, tree_at.block]; rfl) fun i : Fin 0 => i.elim0) (by
          change ChoiceEq E Γ _ _ (.nested rows _ _ _ _) (.nested rows _ _ _ _) _ _
          exact rows_chosen row_at (row_motive row_at ▸ both.of_rows) at_rows)
      exact row_frame_here ▸ (congrArg (Eliminates E Γ) row_frame_is).mp this
include sane row_at tree_at in
/-- A tree with a list of trees, and that list, stand together with the recursors wax gives the two. -/
theorem grove_stands : (grove_whole rows trees).Stands E grove_text :=
  (frames_right sane row_at tree_at).stands (fun s : Fin 2 => s.val) (right sane row_at tree_at)
    grove_tells
    (fun | 0 => tree_at | 1 => .flat rfl row_at) (fun | 0 => rfl | 1 => rfl)
    (fun
      | 0 => ⟨fun _ _ => rfl, fun _ => show tree.single 0 = true by decide, fun is => absurd is (show ¬ grove.lone = true by decide)⟩
      | 1 => ⟨fun _ _ => rfl, fun is => absurd is (show ¬ grove.single 1 = true by decide), fun is => absurd is (show ¬ grove.lone = true by decide)⟩) grove_right sane
end
/-- After any others that a list is among, a tree is declared so that the two stand together. -/
theorem groves_declared (sane : E ⊢ ok) (at_ : (E.get rows).block = (row_said (ζ := ζ)).block) : ∃ pre : Env.Prefix E (E.snoc (.inductive (tree_said rows .prop).block)), (E.snoc (.inductive (tree_said rows .prop).block)) ⊢ ok ∧ (grove_whole (rows.map pre.sigs) .here).Stands (E.snoc (.inductive (tree_said rows .prop).block)) grove_text :=
  have ⟨pre, sane, row_at, tree_at⟩ := declared rows sane at_
  ⟨pre, sane, grove_stands sane row_at tree_at⟩
#print axioms groves_declared
end Grove
end Language.Kernel
