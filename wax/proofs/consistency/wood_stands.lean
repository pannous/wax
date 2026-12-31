/- A tree whose one case holds a list of lists of trees, with both kinds of list beside it: two containers added to one own type, the second of which is of the first. What the outer list's parameter is given is a field that holds a container itself, so what takes such a list apart asks what takes the inner lists apart, and that what takes the trees apart. -/
import contained_example
import nests_typed
namespace Language.Kernel
namespace Wood
open Metalean Branching
open Grove (row row_opening row_text row_said row_right rows_of rows_any rows_ind rows_subst rows_typed row_block large one_fits)

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
theorem none_same {X : Type} {f g : Fin 0 → X} : f = g := funext fun i => i.elim0
/-- What names no variable is the same whatever is given for them. -/
theorem closed_same {a b c d k : Nat} {e : Expr ζ ℓ 0} (σ : Subst ζ ℓ 0 k) (τ : Subst ζ ℓ k d) (σ₁ : Subst ζ ℓ 0 a) (σ₂ : Subst ζ ℓ a b) (σ₃ : Subst ζ ℓ b c) (σ₄ : Subst ζ ℓ c d) : (e.subst σ).subst τ = (((e.subst σ₁).subst σ₂).subst σ₃).subst σ₄ := by
  simp only [Expr.subst_subst]; exact congrArg (Expr.subst · e) none_same
/-! ### The tree, over any type that stands for it -/

@[reducible] def tree : Branching where
  levels := 0
  params := 0
  sorts := 1
  indices _ := 0
  cases _ := 1
  fields _ := 1
  holds _ := 0
  size _ := 1
  turn _ := (Equiv.sumEmpty _ _).symm
  early _ _ _ less := less
  of _ own := own.elim0
  arms _ own := own.elim0
  ahead _ own := own.elim0
  ahead_low _ own := own.elim0
  behind _ own := own.elim0
  level := .one
  above := false
  total := 1
  flat := Equiv.uniqueSigma fun _ => Fin 1
variable (rows : Head ζ (.inductive row_opening.sig))
def tree_text (own : Expr ζ 0 0) : tree.Text ζ where
  params := .nil
  indices _ := .nil
  field _ place := rows_of rows (rows_of rows (own.wkN place))
  rank _ _ := .one
  arm _ own := own.elim0
  arm_rank _ own := own.elim0
  aim _ own := own.elim0
  target _ i := i.elim0
@[reducible] def tree_opening : tree.Opening where
  kept := 0
  opened := 0
  params := (finSumFinEquiv (m := 0) (n := 0)).symm
  keeps _ := 0
  gives _ := 1
  fields _ := (Equiv.emptySum _ _).symm
  early _ one := one.elim0
  deep := true
  shapes _ _ := .nested row_opening.sig.toIndArity row_opening.sig.fields 0 fun _ => .nested row_opening.sig.toIndArity row_opening.sig.fields 0 fun _ => .leaf 0
  apart is := by cases is
  low i := i.elim0
noncomputable def tree_said (own : Expr ζ 0 0) : tree_opening.Said (tree_text rows own) where
  params := .nil
  param_is p := p.elim0
  free_is i := i.elim0
  indices _ i := i.elim0
  field _ f := f.elim0
  itself _ := own
  given _ _ := .nested rows (fun p => p.elim0) (fun p => p.elim0) (fun _ => .nested rows (fun p => p.elim0) (fun p => p.elim0) (fun _ => .leaf fun i => i.elim0) fun i => i.elim0) fun i => i.elim0
  value _ j := by
    obtain rfl := Fin.eq_zero j
    refine (rows_subst rows).trans ((congrArg (rows_of rows) (rows_subst rows)).trans ?_)
    refine Eq.trans ?_ ((rows_ind rows).trans (congrArg (rows_of rows) (rows_ind rows))).symm
    refine congrArg (fun of => rows_of rows (rows_of rows of)) ?_
    exact (congrArg (Expr.subst _) (Expr.wkN_eq_subst _ _)).trans (closed_same _ _ _ _ _ _)
  arm _ own := own.elim0
  aim _ own := own.elim0
  target _ i := i.elim0
section
variable {rows} {own : Expr ζ 0 0}
theorem tree_right (sane : E ⊢ ok) (at_ : (E.get rows).block = (row_said (ζ := ζ)).block) (typed : E[.nil] ⊢ own : .sort .one) : (tree_text rows own).Right E where
  params := .nil
  indices _ := .nil
  field _ place := by obtain rfl := Fin.eq_zero place; exact rows_typed rows sane at_ (rows_typed rows sane at_ typed)
  arms _ own := own.elim0
  aims _ own := own.elim0
  targets _ := fun v => v.elim0
  below _ _ := .inl le_rfl
  arms_below _ own := own.elim0
  above is := by cases is
theorem tree_allowed (at_ : (E.get rows).block = (row_said (ζ := ζ)).block) : (tree_said rows own).Allowed E where
  right _ _ := .nested (fun p => p.elim0) (fun _ => .nested (fun p => p.elim0) (fun _ => .leaf fun i => i.elim0) (fun _ => by rw [at_]; rfl) fun i => i.elim0) (fun _ => by change (E.get rows).block.level{_} = _; rw [at_]; rfl) fun i => i.elim0
  below _ _ := .inl (by
    change ((E.get rows).block.level{_}) ≤ Metalean.Level.one
    rw [at_]; change Metalean.Level.one{_} ≤ _; simp)
end
/-- The tree MetaLean declares, whatever it is written as within itself. -/
def tree_of (trees : Head ζ (.inductive tree_opening.sig)) : Expr ζ ℓ n := own_kind trees (fun p : Fin 0 => p.elim0) (fun p : Fin 0 => p.elim0) 0 fun i : Fin 0 => i.elim0
theorem tree_any (trees : Head ζ (.inductive tree_opening.sig)) {levels : Fin 0 → Metalean.Level ℓ} {ps : Fin 0 → Expr ζ ℓ n} {s : Fin 1} {is : Fin 0 → Expr ζ ℓ n} : own_kind (t := tree) trees levels ps s is = tree_of trees := by
  obtain rfl := Fin.eq_zero s
  obtain rfl : levels = fun p => p.elim0 := none_same
  obtain rfl : ps = fun p => p.elim0 := none_same
  obtain rfl : is = fun p => p.elim0 := none_same
  rfl

/-! ### The three as one block -/

@[reducible] def wood : Branching where
  levels := 0
  params := 0
  sorts := 3
  indices _ := 0
  cases | 0 => 1 | 1 => 2 | 2 => 2
  fields _ := 0
  holds | ⟨0, _⟩ => 1 | ⟨1, case⟩ => case.val + case.val | ⟨2, case⟩ => case.val + case.val
  size | ⟨0, _⟩ => 1 | ⟨1, case⟩ => case.val + case.val | ⟨2, case⟩ => case.val + case.val
  turn | ⟨0, _⟩ => (Equiv.emptySum _ _).symm | ⟨1, _⟩ => (Equiv.emptySum _ _).symm | ⟨2, _⟩ => (Equiv.emptySum _ _).symm
  early _ one := one.elim0
  of | ⟨0, _⟩, _ => 2 | ⟨1, case⟩, own => if own.val < case.val then 0 else 1 | ⟨2, case⟩, own => if own.val < case.val then 1 else 2
  arms _ _ := 0
  ahead _ _ := 0
  ahead_low _ _ := Nat.zero_le _
  behind _ _ _ low := absurd low (Nat.not_lt_zero _)
  level := .one
  above := false
  total := _
  flat := finSigmaFinEquiv
def wood_text : wood.Text ζ where
  params := .nil
  indices _ := .nil
  field _ place := place.elim0
  rank _ _ := .one
  arm _ _ place := place.elim0
  arm_rank _ _ place := place.elim0
  aim _ _ i := i.elim0
  target _ i := i.elim0
theorem wood_right : (wood_text (ζ := ζ)).Right E where
  params := .nil
  indices _ := .nil
  field _ place := place.elim0
  arms _ _ place := place.elim0
  aims _ _ := fun v => v.elim0
  targets _ := fun v => v.elim0
  below _ place := place.elim0
  arms_below _ _ place := place.elim0
  above is := by cases is
variable (trees : Head ζ (.inductive tree_opening.sig))
/-- Which types the two kinds of list are, and what each is of. -/
@[reducible] def list_sort : Fin 2 → Fin 3 | 0 => 1 | 1 => 2
def list_of : Fin 2 → Expr ζ 0 0 | 0 => tree_of trees | 1 => rows_of rows (tree_of trees)
noncomputable def list_block (b : Fin 2) : Branching.Block wood ζ where
  of := row
  words := row_text
  opening := row_opening
  said := row_said
  head := rows
  levels p := p.elim0
  args _ := list_of rows trees b
  sort _ := list_sort b
  index _ := .refl _
  index_is _ _ := rfl
  case _ := match b with | 0 => .refl _ | 1 => .refl _
  place _ _ := match b with | 0 => .refl _ | 1 => .refl _
  place_is _ _ _ := by match b with | 0 => rfl | 1 => rfl
  seat := match b with
    | 0 => fun | 0, 1, ⟨0, _⟩ => .inl (0 : Fin 1) | 0, 1, ⟨1, _⟩ => .inr (0 : Fin 1)
    | 1 => fun | 0, 1, ⟨0, _⟩ => .inl (0 : Fin 1) | 0, 1, ⟨1, _⟩ => .inr (0 : Fin 1)
  seat_is := match b with
    | 0 => fun | 0, 1, ⟨0, _⟩ => rfl | 0, 1, ⟨1, _⟩ => rfl
    | 1 => fun | 0, 1, ⟨0, _⟩ => rfl | 0, 1, ⟨1, _⟩ => rfl
  names _ _ := .input
/-- A list of what has these names, the names it has itself. -/
noncomputable def list_names (b : Fin 2) {α : IndArity} {d : FieldSig α} (of : Naming wood d) : Naming wood (.nested row_opening.sig.toIndArity row_opening.sig.fields (0 : Fin 1) fun _ => d) :=
  .nested (list_block rows trees b).sort (fun s => ((list_block rows trees b).case s).symm) (list_block rows trees b).inner fun _ => of
noncomputable def own_block : Branching.Block wood ζ where
  of := tree
  words := tree_text rows (tree_of trees)
  opening := tree_opening
  said := tree_said rows (tree_of trees)
  head := trees
  levels p := p.elim0
  args p := p.elim0
  sort _ := (0 : Fin 3)
  index _ := .refl _
  index_is _ _ := rfl
  case _ := .refl _
  place _ _ := .refl _
  place_is _ _ _ := rfl
  seat _ _ _ := .inl (0 : Fin 1)
  seat_is
    | 0, 0, own => by obtain rfl : own = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _; rfl
  names _ _ := list_names rows trees 1 (list_names rows trees 0 .leaf)
noncomputable def wood_nest : Nest wood ζ where
  base := own_block rows trees
  count := 2
  added := list_block rows trees
  shapes
    | 0, _ => .leaf (0 : Fin 1)
    | 1, _ => .nested row_opening.sig.toIndArity row_opening.sig.fields 0 fun _ => .leaf (0 : Fin 1)
  fields
    | 0, _ => .leaf fun i => i.elim0
    | 1, _ => .nested rows (fun p => p.elim0) (fun p => p.elim0) (fun _ => .leaf fun i => i.elim0) fun i => i.elim0
  arguments
    | 0, _ => .leaf
    | 1, _ => list_names rows trees 0 .leaf
noncomputable def wood_places : ∀ s : Fin 3, (wood_nest rows trees).Place s
  | 0 => .own (nest := wood_nest rows trees) (0 : Fin 1)
  | 1 => .added (nest := wood_nest rows trees) (0 : Fin 2) (0 : Fin 1)
  | 2 => .added (nest := wood_nest rows trees) (1 : Fin 2) (0 : Fin 1)
/-- What stands for the three, and for a value of each taken apart. -/
noncomputable def wood_whole : Realised wood ζ := ((wood_nest rows trees).frames (wood_places rows trees)).stand
section
variable {rows trees}
theorem one_level {k : Nat} {put_ : Param k → Metalean.Level ℓ} : (Metalean.Level.one : Metalean.Level k){put_} = .one := by simp
/-- However they are written, a tree is one field of a tree, a list of trees one, and a list of lists of trees one. -/
theorem leaf_same {f g : PosField ζ ℓ n (.leaf (0 : Fin 1) : FieldSig tree_opening.arity)} : f = g := by cases f; cases g; exact congrArg PosField.leaf none_same
theorem row_same {us us' : Fin 0 → Metalean.Level ℓ} {qs qs' is is' : Fin 0 → Expr ζ ℓ n} {of of' : Fin 1 → PosField ζ ℓ n (.leaf (0 : Fin 1) : FieldSig tree_opening.arity)} :
    (.nested (fields := row_opening.sig.fields) (t := (0 : Fin 1)) rows us qs of is : PosField ζ ℓ n (.nested row_opening.sig.toIndArity row_opening.sig.fields (0 : Fin 1) fun _ => .leaf (0 : Fin 1) : FieldSig tree_opening.arity)) = .nested rows us' qs' of' is' := by
  obtain rfl : us = us' := none_same
  obtain rfl : qs = qs' := none_same
  obtain rfl : is = is' := none_same
  obtain rfl : of = of' := funext fun _ => leaf_same
  rfl
theorem rows_same {us us' vs vs' : Fin 0 → Metalean.Level ℓ} {qs qs' is is' : Fin 0 → Expr ζ ℓ n} {ts ts' js js' : Fin 1 → Fin 0 → Expr ζ ℓ n} {of of' : Fin 1 → Fin 1 → PosField ζ ℓ n (.leaf (0 : Fin 1) : FieldSig tree_opening.arity)} :
    (.nested (fields := row_opening.sig.fields) (t := (0 : Fin 1)) rows us qs (fun i => .nested (fields := row_opening.sig.fields) (t := (0 : Fin 1)) rows vs (ts i) (of i) (js i)) is : PosField ζ ℓ n (.nested row_opening.sig.toIndArity row_opening.sig.fields (0 : Fin 1) fun _ => .nested row_opening.sig.toIndArity row_opening.sig.fields (0 : Fin 1) fun _ => .leaf (0 : Fin 1) : FieldSig tree_opening.arity)) =
      .nested rows us' qs' (fun i => .nested rows vs' (ts' i) (of' i) (js' i)) is' := by
  obtain rfl : us = us' := none_same
  obtain rfl : qs = qs' := none_same
  obtain rfl : is = is' := none_same
  exact congrArg (PosField.nested rows us qs · is) (funext fun _ => row_same)
theorem wood_holds (levels : Fin 0 → Metalean.Level ℓ) (ps : Fin 0 → Expr ζ ℓ n) : ∀ (case : wood.Case) (held : Fin (wood.size case) → Expr ζ ℓ n) (own : Fin (wood.holds case)),
    (wood_places rows trees case.1).seen levels ps case.2 held own = ((wood_places rows trees (wood.of case own)).whole levels (fun p => (ps p).wkN _) (wood_text.aims levels ps (others held) own)).after (wood.arms case own) (fun place => ((wood_text.arm case own place){levels}).subst ((Branching.given ps (others held) (wood.ahead_low case own)).liftN place)) fun _ => .zero
  | ⟨(0 : Fin 3), one⟩, _, _ => by obtain rfl := Fin.eq_zero one; exact congrArg (fun field => (⟨field, list_names rows trees 1 (list_names rows trees 0 .leaf)⟩ : Branching.Held wood tree_opening.arity ζ ℓ n)) rows_same
  | ⟨(1 : Fin 3), (1 : Fin 2)⟩, _, ⟨0, _⟩ => congrArg (fun field => (⟨field, .leaf⟩ : Branching.Held wood tree_opening.arity ζ ℓ n)) leaf_same
  | ⟨(1 : Fin 3), (1 : Fin 2)⟩, _, ⟨1, _⟩ => congrArg (fun field => (⟨field, list_names rows trees 0 .leaf⟩ : Branching.Held wood tree_opening.arity ζ ℓ n)) row_same
  | ⟨(2 : Fin 3), (1 : Fin 2)⟩, _, ⟨0, _⟩ => congrArg (fun field => (⟨field, list_names rows trees 0 .leaf⟩ : Branching.Held wood tree_opening.arity ζ ℓ n)) row_same
  | ⟨(2 : Fin 3), (1 : Fin 2)⟩, _, ⟨1, _⟩ => congrArg (fun field => (⟨field, list_names rows trees 1 (list_names rows trees 0 .leaf)⟩ : Branching.Held wood tree_opening.arity ζ ℓ n)) rows_same
variable (sane : E ⊢ ok) (row_at : (E.get rows).block = (row_said (ζ := ζ)).block) (tree_at : (tree_said rows (tree_of trees)).At E trees)
include sane tree_at in
theorem tree_typed : E[Γ] ⊢ tree_of trees : .sort .one := by
  have := (itself_made (tree_said rows (tree_of trees)) tree_at sane).kind_same (Γ := Γ) (levels := fun p => p.elim0) (ps := fun p => p.elim0) (ps' := fun p => p.elim0) (s := (0 : Fin 1)) (is := fun i => i.elim0) (is' := fun i => i.elim0) (fun v => v.elim0)
  have level : (tree.level : Metalean.Level 0){fun p : Fin 0 => (p.elim0 : Metalean.Level ℓ)} = .one := by change Metalean.Level.one{_} = _; simp
  rw [level] at this; exact this
include sane row_at tree_at
theorem list_typed : ∀ b : Fin 2, E[.nil] ⊢ list_of rows trees b : .sort .one
  | 0 => tree_typed sane tree_at
  | 1 => rows_typed rows sane row_at (tree_typed sane tree_at)
omit sane row_at tree_at in
theorem given_of {levels : Fin 0 → Metalean.Level ℓ} {ps : Fin 0 → Expr ζ ℓ n} : ∀ (b : Fin 2) (i : Fin 1), (wood_nest rows trees).Of (fun b : Fin 2 => b.val) levels b.val ps ⟨(wood_nest rows trees).given b le_rfl levels ps i, (wood_nest rows trees).arguments b i⟩
  | 0, _ => .leaf _
  | 1, _ => .added (nest := wood_nest rows trees) (0 : Fin 2) (0 : Fin 1) (fun i : Fin 0 => i.elim0) Nat.zero_lt_one (fun _ => .leaf _) (congrArg (fun field => (⟨field, list_names rows trees 0 .leaf⟩ : Branching.Held wood tree_opening.arity ζ ℓ n)) row_same)
theorem list_written (b : Fin 2) : ((wood_nest rows trees).added b |>.part (0 : Fin 1)).Written E wood_text where
  right := row_right
  level := by change Metalean.Level.one{_} = Metalean.Level.one; simp
  args := one_fits (list_typed sane row_at tree_at b)
  spots := by match b with
    | 0 => exact one_fits (list_typed sane row_at tree_at 0)
    | 1 => exact one_fits (list_typed sane row_at tree_at 1)
  spots_back := fun v => v.elim0
  field _ field := field.elim0
  target _ _ _ _ _ _ := none_same
theorem wood_typed : (wood_nest rows trees).Typed (wood_places rows trees) (fun b : Fin 2 => b.val) 2 E wood_text where
  base_at := tree_at
  added_at _ := .flat rfl row_at
  opens
    | (0 : Fin 2), _ => tree_any trees
    | (1 : Fin 2), _ => (rows_ind rows).trans (congrArg (rows_of rows) (tree_any trees))
  holds levels ps case held own := ⟨fun _ => .zero, wood_holds levels ps case held own⟩
  only at_ := by cases at_ with
    | own s => obtain rfl := Fin.eq_zero s; rfl
    | added b s => obtain rfl := Fin.eq_zero s; match b with | (0 : Fin 2) => rfl | (1 : Fin 2) => rfl
  written
    | (0 : Fin 3) => {
      right := tree_right sane row_at (tree_typed sane tree_at)
      level := by change Metalean.Level.one{_} = Metalean.Level.one; simp
      args := fun v => v.elim0
      spots := fun v => v.elim0
      spots_back := fun v => v.elim0
      field := fun _ field => field.elim0
      target := fun _ _ _ _ _ _ => none_same }
    | (1 : Fin 3) => list_written sane row_at tree_at 0
    | (2 : Fin 3) => list_written sane row_at tree_at 1
  words := wood_right
  base_params := .nil
  base_args := fun v => v.elim0
  below_top b := b.isLt
  base_of levels ps case value fs := .added (nest := wood_nest rows trees) (1 : Fin 2) (0 : Fin 1) (fun i : Fin 0 => i.elim0) Nat.one_lt_two (fun i => (given_of 1 i).less (Nat.le_succ 1)) (congrArg (fun field => (⟨field, list_names rows trees 1 (list_names rows trees 0 .leaf)⟩ : Branching.Held wood tree_opening.arity ζ _ _)) rows_same)
  added_of
    | (0 : Fin 2), _, _, _, _, _ => .leaf _
    | (1 : Fin 2), _, _, _, _, _ => .added (nest := wood_nest rows trees) (0 : Fin 2) (0 : Fin 1) (fun i : Fin 0 => i.elim0) Nat.zero_lt_one (fun _ => .leaf _) (congrArg (fun field => (⟨field, list_names rows trees 0 .leaf⟩ : Branching.Held wood tree_opening.arity ζ _ _)) row_same)
  given_of b _ _ i := given_of b i
  given_right
    | (0 : Fin 2) => ⟨fun p => p.elim0, fun p => p.elim0, fun p => p.elim0, fun p => p.elim0, fun p => p.elim0, fun _ => .leaf fun i => i.elim0, fun _ => by
      change Metalean.Level.one{_} = Metalean.Level.one{_}; simp⟩
    | (1 : Fin 2) => ⟨fun p => p.elim0, fun p => p.elim0, fun p => p.elim0, fun p => p.elim0, fun p => p.elim0, fun _ => .nested (fun p => p.elim0) (fun _ => .leaf fun i => i.elim0) (fun _ => by rw [row_at]; rfl) fun i => i.elim0, fun _ => by
      change (E.get rows).block.level{_} = Metalean.Level.one{_}; rw [row_at]; exact one_level.trans one_level.symm⟩
  base_allowed _ := .inl (large rfl (by change (!false && (decide (Metalean.Level.one ≤ Metalean.Level.one) || _ || _ || _)) = true; simp))
  added_allowed _ _ _ _ := .inl (large rfl (by change (!false && (decide (Metalean.Level.one ≤ Metalean.Level.one) || _ || _ || _)) = true; simp))
/-- The tree and both kinds of list stand together with the recursors wax gives the three. -/
theorem wood_stands : (wood_whole rows trees).Stands E wood_text :=
  (wood_typed sane row_at tree_at).stands sane (fun _ => 0) (fun _ => .inl fun _ _ _ => ⟨none_same, fun v => v.elim0⟩)
    (fun
      | (0 : Fin 3) => ⟨fun _ _ => rfl, fun _ => show tree.single 0 = true by decide, fun is => absurd is (show ¬ wood.lone = true by decide)⟩
      | (1 : Fin 3) => ⟨fun _ _ => rfl, fun is => absurd is (show ¬ wood.single 1 = true by decide), fun is => absurd is (show ¬ wood.lone = true by decide)⟩
      | (2 : Fin 3) => ⟨fun _ _ => rfl, fun is => absurd is (show ¬ wood.single 2 = true by decide), fun is => absurd is (show ¬ wood.lone = true by decide)⟩)
end
/-- What the type says of itself changes nothing of what MetaLean declares, and it is declared alike in a larger environment. -/
theorem tree_block {ζ' : Sigs} (within : ζ ≤ ζ') {own : Expr ζ 0 0} {own' : Expr ζ' 0 0} : (tree_said rows own).block.map within = (tree_said (rows.map within) own').block := by
  rw [Opening.Said.block_map]
  simp only [Opening.Said.block]
  congr 1
  funext s c
  congr 1
  · exact funext fun f => f.elim0
  · funext j
    obtain rfl := Fin.eq_zero j
    exact rows_same (rows := rows.map within)
  · exact none_same
/-- After any others that a list is among, such a tree is declared so that it and both kinds of list stand together, each recursor asking the others. -/
theorem wood_declared (sane : E ⊢ ok) (at_ : (E.get rows).block = (row_said (ζ := ζ)).block) : ∃ pre : Env.Prefix E (E.snoc (.inductive (tree_said rows .prop).block)), (E.snoc (.inductive (tree_said rows .prop).block)) ⊢ ok ∧ (wood_whole (rows.map pre.sigs) .here).Stands (E.snoc (.inductive (tree_said rows .prop).block)) wood_text := by
  let pre : Env.Prefix E (E.snoc (.inductive (tree_said rows .prop).block)) := .step .refl
  have whole : (E.snoc (.inductive (tree_said rows .prop).block)) ⊢ ok := .snoc sane (.inductive ((tree_said rows .prop).block_right sane (tree_right sane at_ .sortDF) (tree_allowed at_)))
  refine ⟨pre, whole, wood_stands whole ?_ ⟨(congrArg Entry.block (Env.get_here E (.inductive (tree_said rows .prop).block))).trans (tree_block rows pre.sigs), .inr fun s => ?_⟩⟩
  · rw [Env.get_map pre, Entry.block_map, at_]; exact row_block pre.sigs
  · exact (tree_any _).symm
#print axioms wood_declared
end Wood
end Language.Kernel
