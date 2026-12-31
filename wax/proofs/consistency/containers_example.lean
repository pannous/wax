/- A container whose one case holds, for each value of a type, a list of lists of what the container is of: its parameter is opened though no field is of it, as a function gives it within one list within another. -/
import own_types
import nested_example
namespace Language.Kernel
namespace Shelves
open Metalean Branching
open Forest (row_sig)

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (rows : Head ζ (.inductive row_sig))
/-- A list of values of this type. -/
def rows_of (of : Expr ζ ℓ n) : Expr ζ ℓ n := .ind rows 0 (fun p => p.elim0) (fun p => p.elim0) (fun _ => of) fun i => i.elim0
/-- However it is written. -/
theorem rows_any {s : Fin 1} {ls : Fin 0 → Metalean.Level ℓ} {ps is : Fin 0 → Expr ζ ℓ n} {of : Fin 1 → Expr ζ ℓ n} : (.ind rows s ls ps of is : Expr ζ ℓ n) = rows_of rows (of 0) := by
  obtain rfl := Fin.eq_zero s
  unfold rows_of; congr! 1
  exact funext fun i => congrArg of (Fin.eq_zero i)
theorem rows_subst {m : Nat} {of : Expr ζ ℓ n} {σ : Subst ζ ℓ n m} : (rows_of rows of).subst σ = rows_of rows (of.subst σ) := rows_any rows
/-- One type over the type of its shelves and that of what stands on them, of one case with one field. -/
def shape : Branching where
  levels := 0
  params := 2
  sorts := 1
  indices _ := 0
  cases _ := 1
  fields _ := 1
  holds _ := 0
  size _ := 1
  turn _ := (Equiv.sumEmpty _ _).symm
  early _ one other less := absurd less (by omega)
  of _ own := own.elim0
  arms _ own := own.elim0
  ahead _ own := own.elim0
  ahead_low _ own := own.elim0
  behind _ own := own.elim0
  level := .one
  above := false
  total := 1
  flat := Equiv.uniqueSigma fun _ => Fin 1
/-- For each shelf a list of lists. -/
def text : shape.Text ζ where
  params := .snoc (.snoc .nil (.sort .one)) (.sort .one)
  indices _ := .nil
  field _ place := .forallE (.var ((0 : Fin 2).castAdd place)) (rows_of rows (rows_of rows (.var ((1 : Fin 2).castAdd place).castSucc)))
  rank _ _ := .one
  arm _ own := own.elim0
  arm_rank _ own := own.elim0
  aim _ own := own.elim0
  target _ i := i.elim0
/-- What stands on the shelves is opened, the type of the shelves is not. -/
def opening : shape.Opening where
  kept := 1
  opened := 1
  params := (finSumFinEquiv (m := 1) (n := 1)).symm
  keeps _ := 0
  gives _ := 1
  fields _ := (Equiv.emptySum _ _).symm
  early _ one := one.elim0
  shapes _ _ := .pi (.nested row_sig.toIndArity row_sig.fields 0 fun _ => .nested row_sig.toIndArity row_sig.fields 0 fun _ => .input 0)
  apart _ _ _ := .pi (.nested fun _ => .nested fun _ => .input)
  low _ := .one
noncomputable def said : opening.Said (text rows) where
  params := .snoc .nil (.sort .one)
  param_is p := by obtain rfl := Fin.eq_zero p; rfl
  free_is i := by obtain rfl := Fin.eq_zero i; rfl
  indices _ i := i.elim0
  field _ f := f.elim0
  given _ _ := .pi (.var ((0 : Fin 1).castAdd 0)) .one (.nested rows (fun p => p.elim0) (fun p => p.elim0) (fun _ => .nested rows (fun p => p.elim0) (fun p => p.elim0) (fun _ => .input fun j => j.elim0) fun i => i.elim0) fun i => i.elim0)
  value _ j := by
    obtain rfl := Fin.eq_zero j
    change Expr.forallE _ (Expr.subst _ (rows_of rows (rows_of rows _))) = Expr.forallE _ (.ind rows 0 _ _ (fun _ => .ind rows 0 _ _ (fun _ => Expr.subst _ (Expr.subst _ (Expr.subst _ (Expr.subst _ _)))) _) _)
    rw [rows_any, rows_any, rows_subst, rows_subst]
    refine congrArg₂ (fun one other => Expr.forallE one (rows_of rows (rows_of rows other))) ?_ ?_
    · rfl
    · rfl
  arm _ own := own.elim0
  aim _ own := own.elim0
  target _ i := i.elim0
variable {rows}
theorem rows_typed (at_ : (E.get rows).block = Forest.row) {of : Expr ζ ℓ n} (typed : E[Γ] ⊢ of : .sort .one) : E[Γ] ⊢ rows_of rows of : .sort .one := by
  have := Defeq.indDF (E := E) (Γ := Γ) (a₁ := ⟨rows, fun p => p.elim0, fun p => p.elim0, fun _ => of⟩) (a₂ := ⟨rows, fun p => p.elim0, fun p => p.elim0, fun _ => of⟩) (s := 0) (is₁ := fun i => i.elim0) (is₂ := fun i => i.elim0) rfl rfl (fun p => p.elim0) (fun i => by simp only [at_]; exact typed) fun i => i.elim0
  simp only [at_, IndArgs.ind, rows_any] at this
  simpa [Forest.row] using this
theorem same_level : Metalean.Level.imax .one .one = (.one : Metalean.Level ℓ) := le_antisymm (fun ν => by simp [Metalean.Level.one]) fun ν => by simp [Metalean.Level.one]
theorem params_right : E[(text rows).params] ⊢ ok := by
  have one : E[(.snoc .nil (.sort .one) : Ctx ζ 0 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  exact one.snoc ⟨_, .sortDF⟩
theorem field (at_ : (E.get rows).block = Forest.row) (case : shape.Case) (place : Fin (shape.fields case)) : E[(text rows).params ++ (text rows).fields case place (Nat.le_of_lt place.isLt)] ⊢ (text rows).field case place : .sort ((text rows).rank case place) := by
  obtain rfl := Fin.eq_zero place
  have shelf := CtxWF.var (0 : Fin 2) (params_right (E := E) (rows := rows))
  have whole : E[(text rows).params.snoc (.var (0 : Fin 2))] ⊢ ok := params_right.snoc ⟨_, shelf⟩
  have := Defeq.forallEDF shelf (rows_typed at_ (rows_typed at_ (CtxWF.var (Fin.castSucc (1 : Fin 2)) whole))) (rows_typed at_ (rows_typed at_ (CtxWF.var (Fin.castSucc (1 : Fin 2)) whole)))
  rw [same_level] at this
  exact this
theorem right (at_ : (E.get rows).block = Forest.row) : (text rows).Right E where
  params := params_right
  indices _ := .nil
  field := field at_
  arms _ own := own.elim0
  aims _ own := own.elim0
  targets case := by
    have good := Text.fields_right (text := text rows) params_right (field at_ case) _ (Nat.le_refl _)
    refine (congrArg (fun σ : Subst ζ shape.levels _ _ => E[_] ⊢ σ ⊣ (text rows).params) (funext fun v => (Fin.append_left _ _ v).symm)).mp (Text.lead_fits good)
  below _ _ := .inl le_rfl
  arms_below _ own := own.elim0
  above is := by cases is
theorem placed (at_ : (E.get rows).block = Forest.row) : (said rows).Placed E where
  flat := rfl
  right _ _ := by
    have one : E[(.snoc .nil (.sort .one) : Ctx ζ 0 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
    refine .pi (CtxWF.var (0 : Fin 1) one) (.nested (fun p => p.elim0) (fun _ => .nested (fun p => p.elim0) (fun _ => .input fun j => j.elim0) (fun _ => ?_) fun i => i.elim0) (fun _ => ?_) fun i => i.elim0)
    · rw [at_]; rfl
    · change (E.get rows).block.level{_} = _; rw [at_]; rfl
  below _ _ := .inl (by
    change Metalean.Level.imax .one ((E.get rows).block.level{_}) ≤ Metalean.Level.one
    rw [at_]; exact same_level.le)
/-- After any others that a list is among it is declared, and what is declared stands for it there and in each larger environment: it is taken apart, a case at a time and field by field, as wax takes it. -/
theorem stands (at_ : (E.get rows).block = Forest.row) (sane : E ⊢ ok) : ∃ pre : Env.Prefix E (E.snoc (.inductive (said rows).block)), (E.snoc (.inductive (said rows).block)) ⊢ ok ∧ (itself opening ((text rows).map pre.sigs) .here).Stays (E.snoc (.inductive (said rows).block)) ((text rows).map pre.sigs) :=
  let pre : Env.Prefix E (E.snoc (.inductive (said rows).block)) := .step .refl
  ⟨pre, .snoc sane (.inductive ((said rows).block_right sane (right at_) (placed at_).toAllowed)), itself_stays ((said rows).map pre.sigs) ((placed at_).map pre) (.flat rfl ((congrArg Entry.block (Env.get_here E (.inductive (said rows).block))).trans ((said rows).block_map _))) ((right at_).map pre)⟩
#print axioms stands
end Shelves
end Language.Kernel
