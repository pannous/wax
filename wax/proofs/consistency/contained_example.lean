/- A list, and a tree that holds a value of a type and a list of such trees, as MetaLean declares the two one after the other; and both as one block, the list's own type at the tree its second. -/
import own_types
import Mathlib.Algebra.BigOperators.Fin
namespace Language.Kernel
namespace Grove
open Metalean Branching

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
/-! ### A list -/

/-- A list: none, or a value of its parameter before a list. -/
@[reducible] def row : Branching where
  levels := 0
  params := 1
  sorts := 1
  indices _ := 0
  cases _ := 2
  fields case := case.2.val
  holds case := case.2.val
  size case := case.2.val + case.2.val
  turn _ := finSumFinEquiv.symm
  early _ _ _ less := less
  of _ _ := 0
  arms _ _ := 0
  ahead _ _ := 0
  ahead_low _ _ := Nat.zero_le _
  behind _ _ _ low := absurd low (Nat.not_lt_zero _)
  level := .one
  above := false
  total := 2
  flat := Equiv.uniqueSigma fun _ => Fin 2
def row_text : row.Text ζ where
  params := .snoc .nil (.sort .one)
  indices _ := .nil
  field _ place := .var ((0 : Fin 1).castAdd place)
  rank _ _ := .one
  arm _ _ place := place.elim0
  arm_rank _ _ place := place.elim0
  aim _ _ i := i.elim0
  target _ i := i.elim0
@[reducible] def row_opening : row.Opening where
  kept := 0
  opened := 1
  params := (finSumFinEquiv (m := 0) (n := 1)).symm
  keeps _ := 0
  gives case := case.2.val
  fields _ := (Equiv.emptySum _ _).symm
  early _ one := one.elim0
  shapes _ _ := .input 0
  apart _ _ _ := .input
  low _ := .one
noncomputable def row_said : row_opening.Said (row_text (ζ := ζ)) where
  params := .nil
  param_is p := p.elim0
  free_is i := by obtain rfl := Fin.eq_zero i; rfl
  indices _ i := i.elim0
  field _ f := f.elim0
  given _ _ := .input fun j => j.elim0
  value case j := by
    have one : (Branching.given (fun p : Fin 1 => (.var (p.castAdd case.2.val) : Expr ζ 0 (1 + case.2.val))) (fun f => .var (f.natAdd 1)) (row_opening.value (case := case) j).isLt.le (Fin.castAdd _ (0 : Fin 1))) = .var ((0 : Fin 1).castAdd _) := Fin.append_left _ _ _
    exact one.trans (Fin.append_left (Subst.id : Subst ζ 0 (1 + case.2.val) _) _ ((0 : Fin 1).castAdd _)).symm
  arm _ _ place := place.elim0
  aim _ _ i := i.elim0
  target _ i := i.elim0
theorem row_params : E[(row_text (ζ := ζ)).params] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
theorem row_field (case : row.Case) (place : Fin (row.fields case)) : E[(row_text (ζ := ζ)).params ++ (row_text (ζ := ζ)).fields case place (Nat.le_of_lt place.isLt)] ⊢ (row_text (ζ := ζ)).field case place : .sort .one := by
  obtain ⟨s, case⟩ := case
  match case, place with
  | 1, ⟨0, _⟩ => exact CtxWF.var (0 : Fin 1) row_params
theorem row_right : (row_text (ζ := ζ)).Right E where
  params := row_params
  indices _ := .nil
  field := row_field
  arms _ _ place := place.elim0
  aims case own := by
    have good := Text.fields_right (text := row_text (ζ := ζ)) row_params (row_field (E := E) case) 0 (Nat.zero_le _)
    exact (congrArg (fun σ : Subst ζ row.levels _ _ => E[_] ⊢ σ ⊣ (row_text (ζ := ζ)).params) (funext fun v => (Fin.append_left _ _ v).symm)).mp (Text.lead_fits (n := 0) (Δ := .nil) good)
  targets case := by
    have good := Text.fields_right (text := row_text (ζ := ζ)) row_params (row_field (E := E) case) _ (Nat.le_refl _)
    exact (congrArg (fun σ : Subst ζ row.levels _ _ => E[_] ⊢ σ ⊣ (row_text (ζ := ζ)).params) (funext fun v => (Fin.append_left _ _ v).symm)).mp (Text.lead_fits good)
  below _ _ := .inl le_rfl
  arms_below _ _ place := place.elim0
  above is := by cases is
theorem row_placed : (row_said (ζ := ζ)).Placed E where
  flat := rfl
  right _ _ := .input fun j => j.elim0
  below _ _ := .inl (show Metalean.Level.one{Metalean.Level.param} ≤ Metalean.Level.one by simp)

/-! ### A tree, over any type that stands for it -/

@[reducible] def tree : Branching where
  levels := 0
  params := 1
  sorts := 1
  indices _ := 0
  cases _ := 1
  fields _ := 2
  holds _ := 0
  size _ := 2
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
/-- A list of values of this type. -/
def rows_of (of : Expr ζ ℓ n) : Expr ζ ℓ n := own_kind rows (fun p : Fin 0 => p.elim0) (fun _ : Fin 1 => of) 0 fun i : Fin 0 => i.elim0
theorem rows_any {levels : Fin 0 → Metalean.Level ℓ} {ps : Fin 1 → Expr ζ ℓ n} {s : Fin 1} {is : Fin 0 → Expr ζ ℓ n} : own_kind (t := row) rows levels ps s is = rows_of rows (ps 0) := by
  obtain rfl := Fin.eq_zero s
  obtain rfl : levels = fun p => p.elim0 := funext fun p => p.elim0
  obtain rfl : is = fun p => p.elim0 := funext fun p => p.elim0
  obtain ⟨of, rfl⟩ : ∃ of, ps = fun _ => of := ⟨ps 0, funext fun p => congrArg ps (Fin.eq_zero p)⟩
  rfl
/-- However MetaLean writes it. -/
theorem rows_ind {levels : Fin 0 → Metalean.Level ℓ} {none_ is : Fin 0 → Expr ζ ℓ n} {of : Fin 1 → Expr ζ ℓ n} : (.ind rows (0 : Fin 1) levels none_ of is : Expr ζ ℓ n) = rows_of rows (of 0) := by
  obtain ⟨one, rfl⟩ : ∃ one, of = fun _ => one := ⟨of 0, funext fun p => congrArg of (Fin.eq_zero p)⟩
  obtain rfl : none_ = fun _ => one := funext fun p => p.elim0
  exact rows_any rows (levels := levels) (ps := fun _ => one) (s := 0) (is := is)
theorem rows_subst {m : Nat} {of : Expr ζ ℓ n} {σ : Subst ζ ℓ n m} : (rows_of rows of).subst σ = rows_of rows (of.subst σ) := own_kind_subst.trans (rows_any rows)
def tree_text (own : Expr ζ 0 1) : tree.Text ζ where
  params := .snoc .nil (.sort .one)
  indices _ := .nil
  field _ place := if place.val = 0 then .var ((0 : Fin 1).castAdd place) else rows_of rows (own.wkN place)
  rank _ _ := .one
  arm _ own := own.elim0
  arm_rank _ own := own.elim0
  aim _ own := own.elim0
  target _ i := i.elim0
@[reducible] def tree_opening : tree.Opening where
  kept := 1
  opened := 0
  params := (finSumFinEquiv (m := 1) (n := 0)).symm
  keeps _ := 1
  gives _ := 1
  fields _ := (finSumFinEquiv (m := 1) (n := 1)).symm
  early _ _ _ less := less
  deep := true
  shapes _ _ := .nested row_opening.sig.toIndArity row_opening.sig.fields 0 fun _ => .leaf 0
  apart is := by cases is
  low i := i.elim0
noncomputable def tree_said (own : Expr ζ 0 1) : tree_opening.Said (tree_text rows own) where
  params := .snoc .nil (.sort .one)
  param_is p := by obtain rfl := Fin.eq_zero p; rfl
  free_is i := i.elim0
  indices _ i := i.elim0
  field _ f := by
    obtain rfl := Fin.eq_zero f
    exact Only.of (abreast_apart tree_opening.param_apart fun v => v.elim0) (e := .var ((0 : Fin 1).castAdd 0))
  itself _ := own
  given _ _ := .nested rows (fun p => p.elim0) (fun p => p.elim0) (fun _ => .leaf fun i => i.elim0) fun i => i.elim0
  value _ j := by
    obtain rfl := Fin.eq_zero j
    refine (rows_subst rows).trans ?_
    refine Eq.trans ?_ (rows_ind rows).symm
    refine congrArg (rows_of rows) (wkN_append.trans ?_)
    change _ = Expr.subst _ (Expr.subst _ (Expr.subst _ own))
    rw [Expr.subst_subst, Expr.subst_subst]
    refine congrArg (Expr.subst · own) (funext fun v => ?_)
    obtain rfl := Fin.eq_zero v
    rfl
  arm _ own := own.elim0
  aim _ own := own.elim0
  target _ i := i.elim0
/-- It is well said where a list is declared and what stands for the tree is a type over the parameter. -/
theorem rows_typed (sane : E ⊢ ok) (at_ : (E.get rows).block = (row_said (ζ := ζ)).block) {of of' : Expr ζ ℓ n} (typed : E[Γ] ⊢ of ≡ of' : .sort .one) : E[Γ] ⊢ rows_of rows of ≡ rows_of rows of' : .sort .one := by
  have := (itself_made row_said (.flat rfl at_) sane).kind_same (Γ := Γ) (levels := fun p => p.elim0) (ps := fun _ => of) (ps' := fun _ => of') (s := 0) (is := fun i => i.elim0) (is' := fun i => i.elim0) (fun p => by
    obtain rfl := Fin.eq_zero p; exact typed)
  have level : (row.level : Metalean.Level 0){fun p : Fin 0 => (p.elim0 : Metalean.Level ℓ)} = .one := by change Metalean.Level.one{_} = _; simp
  rw [level] at this; exact this
section
variable {rows} {own : Expr ζ 0 1}
theorem tree_params : E[(tree_text rows own).params] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
theorem tree_field (sane : E ⊢ ok) (at_ : (E.get rows).block = (row_said (ζ := ζ)).block) (typed : E[(tree_text rows own).params] ⊢ own : .sort .one) (case : tree.Case) (place : Fin (tree.fields case)) : E[(tree_text rows own).params ++ (tree_text rows own).fields case place (Nat.le_of_lt place.isLt)] ⊢ (tree_text rows own).field case place : .sort .one := by
  match place with
  | ⟨0, _⟩ => exact CtxWF.var (0 : Fin 1) (tree_params (rows := rows) (own := own))
  | ⟨1, _⟩ => exact rows_typed rows sane at_ typed.wkN
theorem tree_right (sane : E ⊢ ok) (at_ : (E.get rows).block = (row_said (ζ := ζ)).block) (typed : E[(tree_text rows own).params] ⊢ own : .sort .one) : (tree_text rows own).Right E where
  params := tree_params
  indices _ := .nil
  field := tree_field sane at_ typed
  arms _ own := own.elim0
  aims _ own := own.elim0
  targets case := by
    have good := Text.fields_right (text := tree_text rows own) tree_params (tree_field (E := E) sane at_ typed case) _ (Nat.le_refl _)
    exact (congrArg (fun σ : Subst ζ tree.levels _ _ => E[_] ⊢ σ ⊣ (tree_text rows own).params) (funext fun v => (Fin.append_left _ _ v).symm)).mp (Text.lead_fits good)
  below _ _ := .inl le_rfl
  arms_below _ own := own.elim0
  above is := by cases is
theorem tree_allowed (at_ : (E.get rows).block = (row_said (ζ := ζ)).block) : (tree_said rows own).Allowed E where
  right _ _ := .nested (fun p => p.elim0) (fun _ => .leaf fun i => i.elim0) (fun _ => by rw [at_]; rfl) fun i => i.elim0
  below _ _ := .inl (by
    change ((E.get rows).block.level{_}) ≤ Metalean.Level.one
    rw [at_]; change Metalean.Level.one{_} ≤ _; simp)
end
/-- A type above propositions is taken apart into every level. -/
theorem large {ι : IndSig} {I : Inductive ζ ι} (level : I.level = .one) (flag : ι.hasLargeElim = true) : I.LargeElim E := ⟨flag, .inr (by rw [level])⟩
theorem row_block {ζ' : Sigs} (within : ζ ≤ ζ') : (row_said (ζ := ζ)).block.map within = (row_said (ζ := ζ')).block := by
  rw [Opening.Said.block_map]
  simp only [Opening.Said.block]
  congr 1
  funext s c
  congr 1
  · funext j
    change ((row_said (ζ := ζ)).map within).positive (row_opening.positive (case := ⟨s, c⟩) j) = (row_said (ζ := ζ')).positive (row_opening.positive (case := ⟨s, c⟩) j)
    generalize row_opening.positive (case := ⟨s, c⟩) j = one
    cases one with
    | inl => exact congrArg PosField.input (funext fun i => i.elim0)
    | inr => exact congrArg PosField.leaf (funext fun i => i.elim0)
  · exact funext fun i => i.elim0
/-- What the type says of itself changes nothing of what MetaLean declares, and it is declared alike in a larger environment. -/
theorem tree_block {ζ' : Sigs} (within : ζ ≤ ζ') {own : Expr ζ 0 1} {own' : Expr ζ' 0 1} : (tree_said rows own).block.map within = (tree_said (rows.map within) own').block := by
  rw [Opening.Said.block_map]
  simp only [Opening.Said.block]
  congr 1
  funext s c
  congr 1
  · funext f; obtain rfl := Fin.eq_zero f; rfl
  · funext j
    obtain rfl := Fin.eq_zero j
    change PosField.map within (PosField.nested rows _ _ _ _) = PosField.nested _ _ _ _ _
    simp only [PosField.map]
    congr 1
    · exact funext fun p => p.elim0
    · exact funext fun _ => congrArg PosField.leaf (funext fun i => i.elim0)
    · exact funext fun i => i.elim0
  · exact funext fun i => i.elim0
/-- A tree of values of this type. -/
def trees_of (trees : Head ζ (.inductive tree_opening.sig)) (of : Expr ζ ℓ n) : Expr ζ ℓ n := own_kind trees (fun p : Fin 0 => p.elim0) (fun _ : Fin 1 => of) 0 fun i : Fin 0 => i.elim0
theorem trees_any (trees : Head ζ (.inductive tree_opening.sig)) {levels : Fin 0 → Metalean.Level ℓ} {ps : Fin 1 → Expr ζ ℓ n} {s : Fin 1} {is : Fin 0 → Expr ζ ℓ n} : own_kind (t := tree) trees levels ps s is = trees_of trees (ps 0) := by
  obtain rfl := Fin.eq_zero s
  obtain rfl : levels = fun p => p.elim0 := funext fun p => p.elim0
  obtain rfl : is = fun p => p.elim0 := funext fun p => p.elim0
  obtain ⟨of, rfl⟩ : ∃ of, ps = fun _ => of := ⟨ps 0, funext fun p => congrArg ps (Fin.eq_zero p)⟩
  rfl
/-- What a field of a tree names: the tree at its own parameter. -/
abbrev own_tree (trees : Head ζ (.inductive tree_opening.sig)) : Expr ζ 0 1 := trees_of trees (.var 0)
/-- After any others that a list is among a tree is declared, whose field names it in a list. -/
theorem declared (sane : E ⊢ ok) (at_ : (E.get rows).block = (row_said (ζ := ζ)).block) : ∃ pre : Env.Prefix E (E.snoc (.inductive (tree_said rows .prop).block)), (E.snoc (.inductive (tree_said rows .prop).block)) ⊢ ok ∧
    ((E.snoc (.inductive (tree_said rows .prop).block)).get (rows.map pre.sigs)).block = row_said.block ∧ (tree_said (rows.map pre.sigs) (own_tree .here)).At (E.snoc (.inductive (tree_said rows .prop).block)) .here := by
  let pre : Env.Prefix E (E.snoc (.inductive (tree_said rows .prop).block)) := .step .refl
  have typed : E[(tree_text rows .prop).params] ⊢ .prop : .sort .one := by
    exact Defeq.sortDF
  refine ⟨pre, .snoc sane (.inductive ((tree_said rows .prop).block_right sane (tree_right sane at_ typed) (tree_allowed at_))), ?_, ⟨(congrArg Entry.block (Env.get_here E (.inductive (tree_said rows .prop).block))).trans (tree_block rows pre.sigs), .inr fun s => ?_⟩⟩
  · rw [Env.get_map pre, Entry.block_map, at_]; exact row_block pre.sigs
  · obtain rfl := Fin.eq_zero s
    exact (trees_any _).symm

/-! ### The two as one block -/

@[reducible] def grove : Branching where
  levels := 0
  params := 1
  sorts := 2
  indices _ := 0
  cases | 0 => 1 | 1 => 2
  fields | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
  holds | ⟨0, _⟩ => 1 | ⟨1, case⟩ => case.val + case.val
  size | ⟨0, _⟩ => 2 | ⟨1, case⟩ => case.val + case.val
  turn | ⟨0, _⟩ => (finSumFinEquiv (m := 1) (n := 1)).symm | ⟨1, _⟩ => (Equiv.emptySum _ _).symm
  early | ⟨0, _⟩, _, _, less => less | ⟨1, _⟩, one, _, _ => one.elim0
  of | ⟨0, _⟩, _ => 1 | ⟨1, case⟩, own => if own.val < case.val then 0 else 1
  arms _ _ := 0
  ahead _ _ := 0
  ahead_low _ _ := Nat.zero_le _
  behind _ _ _ low := absurd low (Nat.not_lt_zero _)
  level := .one
  above := false
  total := _
  flat := finSigmaFinEquiv
def grove_text : grove.Text ζ where
  params := .snoc .nil (.sort .one)
  indices _ := .nil
  field
    | ⟨0, _⟩, place => .var ((0 : Fin 1).castAdd place)
    | ⟨1, _⟩, place => place.elim0
  rank _ _ := .one
  arm _ _ place := place.elim0
  arm_rank _ _ place := place.elim0
  aim _ _ i := i.elim0
  target _ i := i.elim0
variable (trees : Head ζ (.inductive tree_opening.sig))
section
variable {rows trees} (tree_at : (tree_said rows (own_tree trees)).At E trees)
theorem grove_params : E[(grove_text (ζ := ζ)).params] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
theorem grove_field (case : grove.Case) (place : Fin (grove.fields case)) : E[(grove_text (ζ := ζ)).params ++ (grove_text (ζ := ζ)).fields case place (Nat.le_of_lt place.isLt)] ⊢ (grove_text (ζ := ζ)).field case place : .sort .one := by
  match case, place with
  | ⟨0, _⟩, ⟨0, _⟩ => exact CtxWF.var (0 : Fin 1) grove_params
  | ⟨1, _⟩, place => exact place.elim0
theorem grove_right : (grove_text (ζ := ζ)).Right E where
  params := grove_params
  indices _ := .nil
  field := grove_field
  arms _ _ place := place.elim0
  aims case own := by
    have good := Text.fields_right (text := grove_text (ζ := ζ)) grove_params (grove_field (E := E) case) 0 (Nat.zero_le _)
    exact (congrArg (fun σ : Subst ζ grove.levels _ _ => E[_] ⊢ σ ⊣ (grove_text (ζ := ζ)).params) (funext fun v => (Fin.append_left _ _ v).symm)).mp (Text.lead_fits (n := 0) (Δ := .nil) good)
  targets case := by
    have good := Text.fields_right (text := grove_text (ζ := ζ)) grove_params (grove_field (E := E) case) _ (Nat.le_refl _)
    exact (congrArg (fun σ : Subst ζ grove.levels _ _ => E[_] ⊢ σ ⊣ (grove_text (ζ := ζ)).params) (funext fun v => (Fin.append_left _ _ v).symm)).mp (Text.lead_fits good)
  below _ _ := .inl le_rfl
  arms_below _ _ place := place.elim0
  above is := by cases is
include tree_at in
/-- A tree of values of a type is a type. -/
theorem trees_typed {of of' : Expr ζ ℓ n} (typed : E[Γ] ⊢ of ≡ of' : .sort .one) : E[Γ] ⊢ trees_of trees of ≡ trees_of trees of' : .sort .one := by
  have := kind_same (levels := fun p => p.elim0) (ps := fun _ => of) (ps' := fun _ => of') (s := 0) (is := fun i => i.elim0) (is' := fun i => i.elim0) (tree_said rows (own_tree trees)) tree_at (Γ := Γ) (fun p => by
    obtain rfl := Fin.eq_zero p; exact typed)
  have level : (tree.level : Metalean.Level 0){fun p : Fin 0 => (p.elim0 : Metalean.Level ℓ)} = .one := by change Metalean.Level.one{_} = _; simp
  rw [level] at this; exact this
/-- What a type over one type takes is a type. -/
theorem one_here {k : Nat} {Δ : Ctx ζ ℓ 0 k} {σ : Subst ζ ℓ 1 k} (typed : E[Δ] ⊢ σ 0 : .sort .one) : E[Δ] ⊢ σ ⊣ (.snoc .nil (.sort .one) : Ctx ζ ℓ 0 1) := fun v => by
  obtain rfl := Fin.eq_zero v; exact typed
theorem one_same {k : Nat} {Δ : Ctx ζ ℓ 0 k} {σ τ : Subst ζ ℓ 1 k} {levels : Fin 0 → Metalean.Level ℓ} : E[Δ] ⊢ σ ≡ τ ⊣ (.snoc .nil (.sort .one) : Ctx ζ 0 0 1){levels} ↔ E[Δ] ⊢ σ 0 ≡ τ 0 : .sort .one := by
  have : (.snoc .nil (.sort .one) : Ctx ζ 0 0 1){levels} = .snoc .nil (.sort .one) := by change Tele.snoc _ (Expr.sort (Metalean.Level.one{levels})) = _; simp
  rw [this]; exact ⟨fun same => same 0, fun same v => by obtain rfl := Fin.eq_zero v; exact same⟩
theorem one_fits {k : Nat} {Δ : Ctx ζ ℓ 0 k} {σ : Subst ζ ℓ 1 k} {levels : Fin 0 → Metalean.Level ℓ} (typed : E[Δ] ⊢ σ 0 : .sort .one) : E[Δ] ⊢ σ ⊣ (.snoc .nil (.sort .one) : Ctx ζ 0 0 1){levels} := one_same.mpr typed
theorem lies_param {t : Branching} {text : t.Text ζ} {case : t.Case} {field : Fin (t.fields case)} {p : Fin t.params} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {xs : Subst ζ ℓ (t.fields case) n} (is : text.field case field = .var (p.castAdd field)) : text.lies levels ps xs field = ps p := by
  rw [Text.lies, is]; change Branching.given ps xs field.isLt.le (p.castAdd field) = ps p; exact Fin.append_left _ _ p
include tree_at in
theorem own_typed : E[(tree_text rows (own_tree trees)).params] ⊢ own_tree trees : .sort .one := trees_typed tree_at (CtxWF.var (0 : Fin 1) tree_params)
end
end Grove
end Language.Kernel
