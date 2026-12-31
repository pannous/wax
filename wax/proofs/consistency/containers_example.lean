/- A container whose one case holds, for each value of a type, a list of lists of what the container is of: its parameter is opened though no field is of it, as a function gives it within one list within another. -/
import contained_example
namespace Language.Kernel
namespace Shelves
open Metalean Branching
open Grove (row_opening row_said rows_of rows_ind rows_subst rows_typed)

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (rows : Head ζ (.inductive row_opening.sig))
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
  shapes _ _ := .pi (.nested row_opening.sig.toIndArity row_opening.sig.fields 0 fun _ => .nested row_opening.sig.toIndArity row_opening.sig.fields 0 fun _ => .input 0)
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
    rw [rows_ind, rows_ind, rows_subst, rows_subst]
    refine congrArg₂ (fun one other => Expr.forallE one (rows_of rows (rows_of rows other))) ?_ ?_
    · rfl
    · rfl
  arm _ own := own.elim0
  aim _ own := own.elim0
  target _ i := i.elim0
variable {rows}
theorem same_level : Metalean.Level.imax .one .one = (.one : Metalean.Level ℓ) := le_antisymm (fun ν => by simp [Metalean.Level.one]) fun ν => by simp [Metalean.Level.one]
theorem params_right : E[(text rows).params] ⊢ ok := by
  have one : E[(.snoc .nil (.sort .one) : Ctx ζ 0 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  exact one.snoc ⟨_, .sortDF⟩
theorem field (sane : E ⊢ ok) (at_ : (E.get rows).block = (row_said (ζ := ζ)).block) (case : shape.Case) (place : Fin (shape.fields case)) : E[(text rows).params ++ (text rows).fields case place (Nat.le_of_lt place.isLt)] ⊢ (text rows).field case place : .sort ((text rows).rank case place) := by
  obtain rfl := Fin.eq_zero place
  have shelf := CtxWF.var (0 : Fin 2) (params_right (E := E) (rows := rows))
  have whole : E[(text rows).params.snoc (.var (0 : Fin 2))] ⊢ ok := params_right.snoc ⟨_, shelf⟩
  have := Defeq.forallEDF shelf (rows_typed rows sane at_ (rows_typed rows sane at_ (CtxWF.var (Fin.castSucc (1 : Fin 2)) whole))) (rows_typed rows sane at_ (rows_typed rows sane at_ (CtxWF.var (Fin.castSucc (1 : Fin 2)) whole)))
  rw [same_level] at this
  exact this
theorem right (sane : E ⊢ ok) (at_ : (E.get rows).block = (row_said (ζ := ζ)).block) : (text rows).Right E where
  params := params_right
  indices _ := .nil
  field := field sane at_
  arms _ own := own.elim0
  aims _ own := own.elim0
  targets case := by
    have good := Text.fields_right (text := text rows) params_right (field sane at_ case) _ (Nat.le_refl _)
    refine (congrArg (fun σ : Subst ζ shape.levels _ _ => E[_] ⊢ σ ⊣ (text rows).params) (funext fun v => (Fin.append_left _ _ v).symm)).mp (Text.lead_fits good)
  below _ _ := .inl le_rfl
  arms_below _ own := own.elim0
  above is := by cases is
theorem placed (at_ : (E.get rows).block = (row_said (ζ := ζ)).block) : (said rows).Placed E where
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
theorem stands (at_ : (E.get rows).block = (row_said (ζ := ζ)).block) (sane : E ⊢ ok) : ∃ pre : Env.Prefix E (E.snoc (.inductive (said rows).block)), (E.snoc (.inductive (said rows).block)) ⊢ ok ∧ (itself opening ((text rows).map pre.sigs) .here).Stays (E.snoc (.inductive (said rows).block)) ((text rows).map pre.sigs) :=
  let pre : Env.Prefix E (E.snoc (.inductive (said rows).block)) := .step .refl
  ⟨pre, .snoc sane (.inductive ((said rows).block_right sane (right sane at_) (placed at_).toAllowed)), itself_stays ((said rows).map pre.sigs) ((placed at_).map pre) (.flat rfl ((congrArg Entry.block (Env.get_here E (.inductive (said rows).block))).trans ((said rows).block_map _))) ((right sane at_).map pre)⟩
#print axioms stands
end Shelves
end Language.Kernel
