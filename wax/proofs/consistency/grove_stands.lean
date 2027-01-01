/- A tree with a list of trees, and that list, stand as one block with their recursors: what takes a tree apart is given the premises of both types, and shows of the list of trees in it what takes that apart; so each computes as wax's rules of the two do, each asking the other. -/
import contained_example
import contained_taken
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
/-! ### Their premises -/

/-- The types as MetaLean declares them. -/
noncomputable abbrev row_declared : Inductive ζ row_opening.sig := row_said.block
noncomputable abbrev tree_declared (rows : Head ζ (.inductive row_opening.sig)) : Inductive ζ tree_opening.sig := (tree_said rows .prop).block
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
/-- Where a premise in wax's order finds what a tree and what a list holds. -/
noncomputable def tree_laid : Laid (tree_opening.sig.ctors 0 0) 2 1 := (tree_seats rows trees).laid (0 : Fin 1)
noncomputable def row_laid (c : Fin 2) : Laid (row_opening.sig.ctors 0 c) (c.val + c.val) (c.val + c.val) := (row_seats rows trees).laid c
section
variable (levels : Fin 0 → Metalean.Level ℓ) (ps : Fin 1 → Expr ζ ℓ n) (into : Metalean.Level ℓ) (what : Fin 2 → Expr ζ ℓ n) (shown : grove.Case → Expr ζ ℓ n)
/-- What shows it at a tree, and at a list of trees, in MetaLean's order. -/
noncomputable def tree_premise : Expr ζ ℓ n := premise (tree_declared rows) (tree_frame trees levels ps into what .prop fun _ => .prop) 0 0 (tree_laid rows trees) (shown ⟨0, (0 : Fin 1)⟩)
noncomputable def row_premise (c : Fin 2) : Expr ζ ℓ n := premise row_declared (row_frame rows trees levels ps into what .prop fun _ => .prop) 0 c (row_laid rows trees c) (shown ⟨1, c⟩)
/-- What takes the two apart. -/
noncomputable def tree_taken : Eliminator ζ ℓ n tree_opening.sig := tree_frame trees levels ps into what (tree_premise rows trees levels ps into what shown) (row_premise rows trees levels ps into what shown)
noncomputable def row_taken : Eliminator ζ ℓ n row_opening.sig := row_frame rows trees levels ps into what (tree_premise rows trees levels ps into what shown) (row_premise rows trees levels ps into what shown)
noncomputable def grove_taken : (s : Fin 2) → Expr ζ ℓ n → Expr ζ ℓ n
  | 0, of => (tree_taken rows trees levels ps into what shown).apply 0 (fun i : Fin 0 => i.elim0) of
  | 1, of => (row_taken rows trees levels ps into what shown).apply 0 (fun i : Fin 0 => i.elim0) of
variable {rows trees levels ps into what shown}
theorem grove_taken_subst {σ : Subst ζ ℓ n m} {s : Fin 2} {of : Expr ζ ℓ n} : (grove_taken rows trees levels ps into what shown s of).subst σ = grove_taken rows trees levels (fun p => (ps p).subst σ) into (fun s => (what s).subst σ) (fun case => (shown case).subst σ) s (of.subst σ) := by
  have one : (tree_premise rows trees levels ps into what shown).subst σ = tree_premise rows trees levels (fun p => (ps p).subst σ) into (fun s => (what s).subst σ) fun case => (shown case).subst σ := by
    rw [tree_premise, premise_subst, tree_frame_subst]; rfl
  have other : ∀ c, (row_premise rows trees levels ps into what shown c).subst σ = row_premise rows trees levels (fun p => (ps p).subst σ) into (fun s => (what s).subst σ) (fun case => (shown case).subst σ) c := fun c => by
    rw [row_premise, premise_subst, row_frame_subst]; rfl
  match s with
  | 0 => rw [grove_taken, Eliminator.apply_subst, tree_taken, tree_frame_subst, one, funext other]; exact congrArg (Eliminator.apply _ _ · _) none_same
  | 1 => rw [grove_taken, Eliminator.apply_subst, row_taken, row_frame_subst, one, funext other]; exact congrArg (Eliminator.apply _ _ · _) none_same
theorem grove_taken_instL (put_ : Param ℓ → Metalean.Level ℓ') {s : Fin 2} {of : Expr ζ ℓ n} : (grove_taken rows trees levels ps into what shown s of){put_} = grove_taken rows trees (fun p => (levels p){put_}) (fun p => (ps p){put_}) (into{put_}) (fun s => (what s){put_}) (fun case => (shown case){put_}) s (of{put_}) := by
  have one : (tree_premise rows trees levels ps into what shown){put_} = tree_premise rows trees (fun p => (levels p){put_}) (fun p => (ps p){put_}) (into{put_}) (fun s => (what s){put_}) fun case => (shown case){put_} := by
    rw [tree_premise, premise_instL, tree_frame_instL]; rfl
  have other : ∀ c, (row_premise rows trees levels ps into what shown c){put_} = row_premise rows trees (fun p => (levels p){put_}) (fun p => (ps p){put_}) (into{put_}) (fun s => (what s){put_}) (fun case => (shown case){put_}) c := fun c => by
    rw [row_premise, premise_instL, row_frame_instL]; rfl
  match s with
  | 0 => rw [grove_taken, Eliminator.apply_instL, tree_taken, tree_frame_instL, one, funext other]; exact congrArg (Eliminator.apply _ _ · _) none_same
  | 1 => rw [grove_taken, Eliminator.apply_instL, row_taken, row_frame_instL, one, funext other]; exact congrArg (Eliminator.apply _ _ · _) none_same
theorem grove_taken_map (within : ζ ≤ ζ') {s : Fin 2} {of : Expr ζ ℓ n} : (grove_taken rows trees levels ps into what shown s of).map within = grove_taken (rows.map within) (trees.map within) levels (fun p => (ps p).map within) into (fun s => (what s).map within) (fun case => (shown case).map within) s (of.map within) := by
  have one : (tree_premise rows trees levels ps into what shown).map within = tree_premise (rows.map within) (trees.map within) levels (fun p => (ps p).map within) into (fun s => (what s).map within) fun case => (shown case).map within := by
    rw [tree_premise, premise_map, tree_frame_map, tree_block]; rfl
  have other : ∀ c, (row_premise rows trees levels ps into what shown c).map within = row_premise (rows.map within) (trees.map within) levels (fun p => (ps p).map within) into (fun s => (what s).map within) (fun case => (shown case).map within) c := fun c => by
    rw [row_premise, premise_map, row_frame_map, row_block]; rfl
  match s with
  | 0 => rw [grove_taken, Eliminator.apply_map, tree_taken, tree_frame_map, one, funext other]; exact congrArg (Eliminator.apply _ _ · _) none_same
  | 1 => rw [grove_taken, Eliminator.apply_map, row_taken, row_frame_map, one, funext other]; exact congrArg (Eliminator.apply _ _ · _) none_same
end
/-- A way to take values of the two apart, in every larger environment. -/
noncomputable def grove_apart : Apart grove ζ where
  takenIn within _ _ levels ps into what shown s _ of := grove_taken (rows.map within) (trees.map within) levels ps into what shown s of
  taken_given := grove_taken_subst
  taken_levels put_ := grove_taken_instL put_
  taken_within more := by intros; rw [grove_taken_map]; simp only [Head.map_map]
/-- What stands for the two, and for a value of each taken apart. -/
noncomputable def grove_whole : Realised grove ζ := groves rows trees (grove_apart rows trees)
/-! ### That it stands -/

section
variable {rows trees} (sane : E ⊢ ok) (row_at : (E.get rows).block = (row_said (ζ := ζ)).block) (tree_at : (tree_said rows (own_tree trees)).At E trees) {levels : Fin 0 → Metalean.Level ℓ} {ps : Fin 1 → Expr ζ ℓ n} {into : Metalean.Level ℓ} {what : Fin 2 → Expr ζ ℓ n} {at_tree : Expr ζ ℓ n} {at_rows : Fin 2 → Expr ζ ℓ n}
include tree_at in
theorem tree_block_is : (E.get trees).block = tree_declared rows := by
  have := tree_block (rows := rows) le_rfl (own := own_tree trees) (own' := .prop)
  rw [Inductive.map_refl, Head.map_refl] at this
  exact tree_at.block.trans this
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
/-- What is shown of what stands at a field: of a list of trees by what takes these apart, and of a tree by what takes trees apart. -/
theorem lifting_owes {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) n} {x : Expr ζ ℓ n} : (Lifting.ofEliminator F s is).predicate.inst x = .app ((F.motive s).apps is) x := by
  simp only [Lifting.ofEliminator, Inductive.motiveResult, Expr.inst, Expr.subst, Expr.subst_apps, Expr.wk_subst_extend, Expr.subst_id, Subst.extend_last]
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
/-- A value of one of the two types is a function of nothing, and lies at no index. -/
theorem grove_hoped {case : grove.Case} {held : Fin (grove.size case) → Expr ζ ℓ n} {own : Fin (grove.holds case)} : (grove_text (ζ := ζ)).hoped levels ps what case held own = .app (what (grove.of case own)) (held (at_own own)) := by
  rfl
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
/-- What is to be shown of each of the block's own values is a proposition or a type. -/
theorem hoped_same {case : grove.Case} {held : Fin (grove.size case) → Expr ζ ℓ n} (param : E[Γ] ⊢ ps ⊣ (grove_text (ζ := ζ)).params{levels}) (what_ : ∀ s, E[Γ] ⊢ what s : grove_text.claims levels ps into s (kind (groves rows trees apart) levels)) (fits : Fits E Γ grove_text (kinds (groves rows trees apart) levels) levels ps case held held) (own : Fin (grove.holds case)) :
    E[Γ] ⊢ .app (what (grove.of case own)) (held (at_own own)) ≡ grove_text.hoped levels ps what case held own typ := by
  rw [grove_hoped]
  exact IsType.typeEq ⟨_, claims_given (type := fun {_} => kind (groves rows trees apart) levels) kind_subst (s := grove.of case own) (is := fun i : Fin 0 => i.elim0) (is' := fun i : Fin 0 => i.elim0) (what_ _) (one_same.mpr (show E[Γ] ⊢ ps 0 : .sort .one from one_same.mp param)) (by have := fits.owns own; rw [grove_branch] at this; exact this)⟩
theorem says_so (takes : Branching.Takes E Γ grove_text (groves rows trees apart) levels ps into what shown) : Says E Γ rows trees ps into what :=
  ⟨one_same.mp takes.params, claims_tree (apart := apart) ▸ takes.what (0 : Fin 2), claims_rows (apart := apart) ▸ takes.what (1 : Fin 2)⟩
theorem row_given : (row_part rows trees).given levels ps = fun _ => trees_of trees (ps 0) := funext fun _ => by
  change Expr.subst ps (InstLevel.inst levels (own_tree trees)) = _
  rw [own_tree, trees_of, own_kind_instL, own_kind_subst]; exact trees_any trees
theorem row_aims {at_tree' : Expr ζ ℓ n} {at_rows' : Fin 2 → Expr ζ ℓ n} : SameAim (row_frame rows trees levels ps into what at_tree at_rows) (row_frame rows trees levels ps into what at_tree' at_rows') :=
  ⟨row_frame_args.trans row_frame_args.symm, funext fun i => by
    have one := congrArg Lifting.predicate (row_input (rows := rows) (trees := trees) (levels := levels) (ps := ps) (into := into) (what := what) (at_tree := at_tree) (at_rows := at_rows) (i := i))
    have other := congrArg Lifting.predicate (row_input (rows := rows) (trees := trees) (levels := levels) (ps := ps) (into := into) (what := what) (at_tree := at_tree') (at_rows := at_rows') (i := i))
    exact one.trans other.symm, rfl⟩
include row_at in
/-- What MetaLean gives a premise of theirs, whatever the premises. -/
theorem row_binders (c : Fin 2) {at_tree' : Expr ζ ℓ n} {at_rows' : Fin 2 → Expr ζ ℓ n} : (row_frame rows trees levels ps into what at_tree at_rows).caseTele E 0 c = premise_binders row_declared (row_frame rows trees levels ps into what at_tree' at_rows') 0 c :=
  have first : (row_frame rows trees levels ps into what at_tree at_rows).caseTele E 0 c = premise_binders row_declared (row_frame rows trees levels ps into what at_tree at_rows) 0 c := premise_binders_are row_at fun j => row_shows 0 c j
  first.trans (premise_binders_alike row_aims fun j => .itself ((row_frame rows trees levels ps into what at_tree at_rows).choices 0 c j))
include sane row_at tree_at in
theorem row_premise_typed (good : E[Γ] ⊢ ok) (takes : Branching.Takes E Γ grove_text (groves rows trees apart) levels ps into what shown) (c : Fin 2) :
    E[Γ] ⊢ row_premise rows trees levels ps into what shown c : (row_frame rows trees levels ps into what at_tree at_rows).caseFnType E 0 c := by
  have typed := (row_seats rows trees).premise_typed (F := row_frame rows trees levels ps into what at_tree at_rows) (said := row_said) (head := rows) (row_framed row_at tree_at good (says_so (apart := apart) takes)) (right sane row_at tree_at 1) (.flat rfl row_at) rfl grove_right (groves_made sane row_at tree_at) sane good
    (row_frame_args.trans (congrArg₂ (args rows) none_same row_given.symm)) rfl takes.params takes.what c (takes.shows ⟨1, c⟩) fun {_ _ σ held} good_ params_ what_ fits own => by
      have same := hoped_same params_ what_ fits own
      refine (congrArg (TypeEq E _ · _) ?_).mpr same
      refine (congrArg (fun F : Eliminator ζ ℓ _ row_opening.sig => owing E F (0 : Fin 1) c (fun f => (row_part rows trees).holding held (at_field (row_opening.field f))) (finSumFinEquiv ((row_seats rows trees).seat c own)) (held (at_own own))) (row_frame_subst (rows := rows) (trees := trees) (levels := levels) (ps := ps) (into := into) (what := what) (at_tree := at_tree) (at_rows := at_rows) (σ := σ))).trans ?_
      refine (congrArg (fun l : Lifting ζ ℓ _ => l.predicate.inst (held (at_own own))) (row_field_is row_at ((row_seats rows trees).seat c own))).trans ?_
      match c, own with
      | 1, ⟨0, _⟩ => exact lifting_owes
      | 1, ⟨1, _⟩ => exact lifting_owes
  refine (congrArg (fun e : Expr ζ ℓ n => E[Γ] ⊢ e : (row_frame rows trees levels ps into what at_tree at_rows).caseFnType E 0 c) ?_).mp typed
  change Ctx.lam _ ((row_frame rows trees levels ps into what at_tree at_rows).caseTele E 0 c) = _
  exact congrArg (Ctx.lam _) (row_binders row_at c)
include tree_at in
theorem tree_binders {at_tree' : Expr ζ ℓ n} {at_rows' : Fin 2 → Expr ζ ℓ n} : (tree_frame trees levels ps into what at_tree at_rows).caseTele E 0 0 = premise_binders (tree_declared rows) (tree_frame trees levels ps into what at_tree' at_rows') 0 0 :=
  have first : (tree_frame trees levels ps into what at_tree at_rows).caseTele E 0 0 = premise_binders (tree_declared rows) (tree_frame trees levels ps into what at_tree at_rows) 0 0 := premise_binders_are (tree_block_is tree_at) fun j => tree_shows 0 0 j
  first.trans (premise_binders_alike ⟨rfl, funext fun i => i.elim0, rfl⟩ fun j => choosing_alike (o := tree_opening) (case := ⟨0, 0⟩) (fun _ => .nested fun _ => .leaf) (tree_opening.positive j))
include sane row_at tree_at in
theorem tree_premise_typed (good : E[Γ] ⊢ ok) (takes : Branching.Takes E Γ grove_text (groves rows trees apart) levels ps into what shown) (premises : ∀ c, E[Γ] ⊢ at_rows c : (row_frame rows trees levels ps into what at_tree at_rows).caseFnType E 0 c) :
    E[Γ] ⊢ tree_premise rows trees levels ps into what shown : (tree_frame trees levels ps into what at_tree at_rows).caseFnType E 0 0 := by
  have typed := (tree_seats rows trees).premise_typed (F := tree_frame trees levels ps into what at_tree at_rows) (said := tree_said rows (own_tree trees)) (head := trees) (tree_framed row_at tree_at (says_so (apart := apart) takes) premises) (right sane row_at tree_at 0) tree_at rfl grove_right (groves_made sane row_at tree_at) sane good
    (congrArg₂ (args trees) none_same (funext fun p => by obtain rfl := Fin.eq_zero p; rfl)) rfl takes.params takes.what (0 : Fin 1) (takes.shows ⟨0, (0 : Fin 1)⟩) fun {_ _ σ held} good_ params_ what_ fits own => by
      have same := hoped_same params_ what_ fits own
      refine (congrArg (TypeEq E _ · _) ?_).mpr same
      refine (congrArg (fun F : Eliminator ζ ℓ _ tree_opening.sig => owing E F (0 : Fin 1) (0 : Fin 1) (fun f => (tree_part rows trees).holding held (at_field (tree_opening.field f))) (finSumFinEquiv ((tree_seats rows trees).seat (0 : Fin 1) own)) (held (at_own own))) (tree_frame_subst (trees := trees) (levels := levels) (ps := ps) (into := into) (what := what) (at_tree := at_tree) (at_rows := at_rows) (σ := σ))).trans ?_
      refine (congrArg (fun l : Lifting ζ ℓ _ => l.predicate.inst (held (at_own own))) (tree_field_is tree_at (finSumFinEquiv ((tree_seats rows trees).seat (0 : Fin 1) own)))).trans ?_
      obtain rfl : own = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact lifting_owes
  refine (congrArg (fun e : Expr ζ ℓ n => E[Γ] ⊢ e : (tree_frame trees levels ps into what at_tree at_rows).caseFnType E 0 0) ?_).mp typed
  exact congrArg (Ctx.lam _) (tree_binders tree_at)
include sane row_at tree_at in
/-- What takes a tree apart is well said. -/
theorem tree_eliminates (good : E[Γ] ⊢ ok) (takes : Branching.Takes E Γ grove_text (groves rows trees apart) levels ps into what shown) : Eliminates E Γ (tree_taken rows trees levels ps into what shown) :=
  have premises := row_premise_typed (at_tree := tree_premise rows trees levels ps into what shown) (at_rows := row_premise rows trees levels ps into what shown) sane row_at tree_at good takes
  { toFramed := tree_framed row_at tree_at (says_so (apart := apart) takes) premises
    values := fun i => i.elim0
    allowed := .inl (by
      change (E.get trees).block.LargeElim E
      rw [tree_at.block]; exact ⟨by change (!false && (decide (Metalean.Level.one ≤ Metalean.Level.one) || _ || _ || _)) = true; simp, .inr le_rfl⟩)
    minor := fun s c => by
      obtain rfl := Fin.eq_zero s; obtain rfl := Fin.eq_zero c
      exact tree_premise_typed sane row_at tree_at good takes premises }
include sane row_at tree_at in
/-- And so is what takes a list of them apart. -/
theorem row_eliminates (good : E[Γ] ⊢ ok) (takes : Branching.Takes E Γ grove_text (groves rows trees apart) levels ps into what shown) : Eliminates E Γ (row_taken rows trees levels ps into what shown) := by
  have premises := row_premise_typed (at_tree := tree_premise rows trees levels ps into what shown) (at_rows := row_premise rows trees levels ps into what shown) sane row_at tree_at good takes
  have one := tree_eliminates sane row_at tree_at good takes
  have := one.added (Δ := (.snoc .nil (.sort .one) : Ctx ζ 0 0 1)) (ps' := fun p : Fin 1 => .var p) (σ := ps) (us := fun p : Fin 0 => p.elim0) (qs := fun p : Fin 0 => p.elim0) (args' := fun _ => .leaf fun i : Fin 0 => i.elim0) (is' := fun i : Fin 0 => i.elim0) (η := rows) (t := 0) (ds := fun _ => .leaf 0) (b := row_elim into (what 1) (row_premise rows trees levels ps into what shown)) (es := fun _ => .leaf) sane good grove_params (funext fun p => by obtain rfl := Fin.eq_zero p; rfl) takes.params
    (by
      change PosFieldWF E (E.get trees).block _ _ _
      exact .nested (fun p : Fin 0 => p.elim0) (fun _ => .leaf fun i : Fin 0 => i.elim0) (fun _ => by rw [row_at, tree_at.block]; rfl) fun i : Fin 0 => i.elim0) (by
      change ChoiceEq E Γ _ _ (.nested rows _ _ _ _) (.nested rows _ _ _ _) _ _
      exact rows_chosen row_at (row_motive row_at ▸ (says_so (apart := apart) takes).of_rows) premises)
  exact (congrArg (Eliminates E Γ) row_frame_is).mp this
theorem taken_is {s : Fin 2} {is : Fin 0 → Expr ζ ℓ n} {of : Expr ζ ℓ n} : taken (grove_whole rows trees) levels ps into what shown s is of = grove_taken rows trees levels ps into what shown s of := by
  change grove_taken (rows.map le_rfl) (trees.map le_rfl) levels ps into what shown s of = _
  rw [Head.map_refl, Head.map_refl]
include sane row_at tree_at in
/-- A value of either type taken apart has what is to be shown of it. -/
theorem grove_shown (good : E[Γ] ⊢ ok) (takes : Branching.Takes E Γ grove_text (groves rows trees apart) levels ps into what shown) : ∀ (s : Fin 2) {of : Expr ζ ℓ n}, E[Γ] ⊢ of : kind (groves rows trees apart) levels ps s (fun i : Fin 0 => i.elim0) → E[Γ] ⊢ grove_taken rows trees levels ps into what shown s of : .app (what s) of
  | 0, _, lies => (tree_eliminates sane row_at tree_at good takes).taken (s := (0 : Fin 1)) (is := fun i : Fin 0 => i.elim0) (is' := fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) (by
      rw [tree_kind] at lies
      have : (tree_taken rows trees levels ps into what shown).args.ind (0 : Fin 1) (fun i : Fin 0 => i.elim0) = trees_of trees (ps 0) := trees_any trees
      rw [this]; exact lies)
  | 1, _, lies => (row_eliminates sane row_at tree_at good takes).taken (s := (0 : Fin 1)) (is := fun i : Fin 0 => i.elim0) (is' := fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) (by
      rw [row_kind] at lies
      have : (row_taken rows trees levels ps into what shown).args.ind (0 : Fin 1) (fun i : Fin 0 => i.elim0) = rows_of rows (trees_of trees (ps 0)) := (congrArg (fun a : IndArgs ζ ℓ n row_opening.sig => a.ind (0 : Fin 1) fun i : Fin 0 => i.elim0) (row_frame_args (levels := levels) (into := into) (what := what))).trans (rows_any rows)
      rw [this]; exact lies)
include sane row_at tree_at in
/-- What is shown of each value of the two that a case holds is that value taken apart. -/
theorem grove_onward (good : E[Γ] ⊢ ok) (takes : Branching.Takes E Γ grove_text (grove_whole rows trees) levels ps into what shown) {case : grove.Case} {held : Fin (grove.size case) → Expr ζ ℓ n} (fits : Fits E Γ grove_text (kinds (grove_whole rows trees) levels) levels ps case held held) (own : Fin (grove.holds case)) :
    E[Γ] ⊢ grove_taken rows trees levels ps into what shown (grove.of case own) (held (at_own own)) ≡ onward grove_text (grove_whole rows trees) levels ps into what shown held own : grove_text.hoped levels ps what case held own := by
  have is : onward grove_text (grove_whole rows trees) levels ps into what shown held own = grove_taken rows trees levels ps into what shown (grove.of case own) (held (at_own own)) := taken_is
  rw [is, grove_hoped]
  exact grove_shown sane row_at tree_at good takes _ (by have := fits.owns own; rw [grove_branch] at this; exact this)
include sane row_at tree_at in
/-- A tree with a list of trees, and that list, stand together with the recursors wax gives the two. -/
theorem grove_stands : (grove_whole rows trees).Stands E grove_text := by
  refine contained_stands sane grove_right (groves_made sane row_at tree_at) fun s => ?_
  match s with
  | 0 => 
    refine ⟨tree_part rows trees, tree_opening, tree_said rows (own_tree trees), trees, tree_seats rows trees, right sane row_at tree_at 0, tree_at, rfl, ⟨fun _ _ => rfl, fun _ => show tree.single 0 = true by decide, fun is => absurd is (show ¬ grove.lone = true by decide)⟩, fun {_ _ _ levels ps into what shown} good takes => ⟨tree_taken rows trees levels ps into what shown, ?_⟩⟩
    exact {
      right := tree_eliminates sane row_at tree_at good takes
      given_ := congrArg₂ (args trees) none_same (funext fun p => by obtain rfl := Fin.eq_zero p; rfl)
      what := rfl
      premise := fun one => by obtain rfl := Fin.eq_zero one; exact congrArg (Ctx.lam _) (tree_binders tree_at).symm
      apart := fun {_ _} => taken_is.trans (congrArg (Eliminator.apply _ _ · _) none_same)
      hopes := fun {one held} fits own => by
        obtain rfl := Fin.eq_zero one
        obtain rfl : own = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        refine (congrArg (Defeq E _ · _ _) ?_).mpr (grove_onward sane row_at tree_at good takes fits (0 : Fin 1))
        exact (congrArg (fun l : Lifting ζ _ _ => l.value.inst (held (1 : Fin 2))) (tree_field_is tree_at _)).trans shown_taken }
  | 1 =>
    refine ⟨row_part rows trees, row_opening, row_said, rows, row_seats rows trees, right sane row_at tree_at 1, .flat rfl row_at, rfl, ⟨fun _ _ => rfl, fun is => absurd is (show ¬ grove.single 1 = true by decide), fun is => absurd is (show ¬ grove.lone = true by decide)⟩, fun {_ _ _ levels ps into what shown} good takes => ⟨row_taken rows trees levels ps into what shown, ?_⟩⟩
    exact {
      right := row_eliminates sane row_at tree_at good takes
      given_ := row_frame_args.trans (congrArg₂ (args rows) none_same row_given.symm)
      what := rfl
      premise := fun c => congrArg (Ctx.lam _) (row_binders row_at c).symm
      apart := fun {_ _} => taken_is.trans (congrArg (Eliminator.apply _ _ · _) none_same)
      hopes := fun {c held} fits own => by
        refine (congrArg (Defeq E _ · _ _) ?_).mpr (grove_onward sane row_at tree_at good takes fits own)
        refine (congrArg (fun l : Lifting ζ _ _ => l.value.inst _) (row_field_is row_at ((row_seats rows trees).seat c own))).trans ?_
        match c, own with
        | 1, ⟨0, _⟩ => exact shown_taken
        | 1, ⟨1, _⟩ => exact shown_taken }
end
/-- After any others that a list is among, a tree is declared so that the two stand together. -/
theorem groves_declared (sane : E ⊢ ok) (at_ : (E.get rows).block = (row_said (ζ := ζ)).block) : ∃ pre : Env.Prefix E (E.snoc (.inductive (tree_said rows .prop).block)), (E.snoc (.inductive (tree_said rows .prop).block)) ⊢ ok ∧ (grove_whole (rows.map pre.sigs) .here).Stands (E.snoc (.inductive (tree_said rows .prop).block)) grove_text :=
  have ⟨pre, sane, row_at, tree_at⟩ := declared rows sane at_
  ⟨pre, sane, grove_stands sane row_at tree_at⟩
#print axioms groves_declared
end Grove
end Language.Kernel
