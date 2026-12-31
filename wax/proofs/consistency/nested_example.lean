/- A tree whose one case holds a list of trees, in MetaLean: the list's elements are an opened parameter, so the tree may name itself in a list. What takes a tree apart and what takes a list of trees apart compute at each case to what wax's recursors of the two do, each asking the other. -/
import nested_recursors
namespace Language.Kernel
namespace Forest
open Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
/-! ### The two types -/

/-- A list: none, or a value of its parameter before a list. -/
@[reducible] def row_sig : IndSig where
  nlevels := 0
  nparams := 0
  nnestables := 1
  arity _ := 0
  nsorts := 1
  nindices _ := 0
  nctors _ := 2
  ctors _ case := ⟨0, 2 * case⟩
  isImpredicative := false
  isK := false
  hasProjections := #v[false]
  hasEta := #v[false]
  hasLargeElim := true
  fields
    | _, 0 => nofun
    | _, 1 => ![.input 0, .leaf 0]
def row : Inductive ζ row_sig where
  params := .nil
  inputs _ := .nil
  inputLevels _ := .one
  indices _ := .nil
  level := .one
  ctors
    | _, 0 => ⟨nofun, nofun, nofun⟩
    | _, 1 => ⟨nofun, fun | ⟨0, _⟩ => .input nofun | ⟨1, _⟩ => .leaf nofun, nofun⟩
/-- A tree, whose one case holds a list of trees. -/
@[reducible] def tree_sig : IndSig where
  nlevels := 0
  nparams := 0
  nnestables := 0
  arity := nofun
  nsorts := 1
  nindices _ := 0
  nctors _ := 1
  ctors _ _ := ⟨0, 1⟩
  isImpredicative := false
  isK := false
  hasProjections := #v[false]
  hasEta := #v[false]
  hasLargeElim := true
  fields _ _ _ := .nested row_sig.toIndArity row_sig.fields 0 fun _ => .leaf 0
def tree (rows : Head ζ (.inductive row_sig)) : Inductive ζ tree_sig where
  params := .nil
  inputs := nofun
  inputLevels := nofun
  indices _ := .nil
  level := .one
  ctors _ _ := ⟨nofun, fun _ => .nested rows nofun nofun (fun _ => .leaf nofun) nofun, nofun⟩
theorem row_map {ζ' : Sigs} (within : ζ ≤ ζ') : (row : Inductive ζ row_sig).map within = row := by
  simp only [Inductive.map, row]; congr! 1
  funext s c
  match c with
  | 0 => exact congr (congrArg₂ Ctor.mk (funext fun i : Fin 0 => i.elim0) (funext fun i : Fin 0 => i.elim0)) (funext fun i : Fin 0 => i.elim0)
  | 1 => exact congr (congrArg₂ Ctor.mk (funext fun i : Fin 0 => i.elim0) (funext fun | ⟨0, _⟩ => congrArg PosField.input (Subsingleton.elim _ _) | ⟨1, _⟩ => congrArg PosField.leaf (Subsingleton.elim _ _))) (funext fun i : Fin 0 => i.elim0)
theorem row_right : InductiveWF E row where
  flags := by simp [IndSig.flagsWF_iff, row]
  params := .nil
  inputs _ := .nil
  indices _ := .nil
  ctors
    | _, 0 => ⟨nofun, nofun, nofun, nofun⟩
    | _, 1 => ⟨nofun, fun | ⟨0, _⟩ => .input nofun | ⟨1, _⟩ => .leaf nofun, fun | ⟨0, _⟩ | ⟨1, _⟩ => .inr (show Metalean.Level.one{Metalean.Level.param} ≤ Metalean.Level.one by simp), nofun⟩
theorem tree_right {rows : Head ζ (.inductive row_sig)} (at_ : (E.get rows).block = row) : InductiveWF E (tree rows) where
  flags := by simp [IndSig.flagsWF_iff, tree]
  params := .nil
  inputs := nofun
  indices _ := .nil
  ctors _ _ := ⟨nofun, fun _ => .nested nofun (fun _ => .leaf nofun) (fun _ => by simp [PosField.level, tree, at_, row]) nofun, fun _ => .inr (by simp [PosField.level, tree, at_, row]), nofun⟩

/-! ### What takes them apart -/

/-- What is chosen for what a list holds: for a value of its parameter what is shown of that, for a list what is shown of a list. -/
def row_choices : (s : Fin row_sig.nsorts) → (c : Fin (row_sig.nctors s)) → (j : Fin (row_sig.ctors s c).nposFields) → FieldElim ζ ℓ (n + (row_sig.ctors s c).nfields) (row_sig.fields s c j)
  | _, 0 => nofun
  | _, 1 => fun | ⟨0, _⟩ => .input | ⟨1, _⟩ => .leaf
variable (rows : Head ζ (.inductive row_sig)) (trees : Head ζ (.inductive tree_sig)) (into : Metalean.Level ℓ) (of_tree of_row at_node at_none at_more : Expr ζ ℓ n)
/-- A tree taken apart: what is to be shown of trees and of lists of them, and what shows it at a node, at no trees and at a tree before others. -/
def tree_taken : Eliminator ζ ℓ n tree_sig where
  args := ⟨trees, nofun, nofun, nofun⟩
  predLevels := nofun
  predicates := nofun
  sections := nofun
  level := into
  motive _ := of_tree
  minor _ _ := at_node
  choices _ _ _ := .nested ⟨into, fun _ => of_row, fun _ => ![at_none, at_more], row_choices⟩ fun _ => .leaf
/-- And a list of trees, by the same. -/
def row_taken (E : Env ζ) : Eliminator ζ ℓ n row_sig :=
  added (ds := fun _ => .leaf 0) E (tree_taken trees into of_tree of_row at_node at_none at_more) rows nofun nofun (fun _ => .leaf nofun) ⟨into, fun _ => of_row, fun _ => ![at_none, at_more], row_choices⟩ fun _ => .leaf
abbrev a_tree : Expr ζ ℓ n := (⟨trees, nofun, nofun, nofun⟩ : IndArgs ζ ℓ n tree_sig).ind 0 nofun
abbrev trees_ : Expr ζ ℓ n := (⟨rows, nofun, nofun, fun _ => a_tree trees⟩ : IndArgs ζ ℓ n row_sig).ind 0 nofun
abbrev node (those : Expr ζ ℓ n) : Expr ζ ℓ n := (⟨trees, nofun, nofun, nofun⟩ : IndArgs ζ ℓ n tree_sig).ctor 0 0 nofun fun _ => those
abbrev no_trees : Expr ζ ℓ n := (⟨rows, nofun, nofun, fun _ => a_tree trees⟩ : IndArgs ζ ℓ n row_sig).ctor 0 0 nofun nofun
abbrev more_trees (one those : Expr ζ ℓ n) : Expr ζ ℓ n := (⟨rows, nofun, nofun, fun _ => a_tree trees⟩ : IndArgs ζ ℓ n row_sig).ctor 0 1 nofun ![one, those]
/-- What is asked of these: of trees and of their lists something is to be shown; at a node, for each list of which it is shown, it is shown of the node; it is shown of no trees; and for each tree and list of which it is shown, of the two together. -/
structure Asked (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) : Prop where
  of_tree_ : E[Γ] ⊢ of_tree : .forallE (a_tree trees) (.sort into)
  of_row_ : E[Γ] ⊢ of_row : .forallE (trees_ rows trees) (.sort into)
  at_node_ : E[Γ] ⊢ at_node : .forallE (trees_ rows trees) (.forallE (.app of_row.wk (.var (Fin.last _))) (.app of_tree.wk.wk (node trees (.var (Fin.last _).castSucc))))
  at_none_ : E[Γ] ⊢ at_none : .app of_row (no_trees rows trees)
  at_more_ : E[Γ] ⊢ at_more : .forallE (a_tree trees) (.forallE (.app of_tree.wk (.var (Fin.last _))) (.forallE (trees_ rows trees) (.forallE (.app of_row.wk.wk.wk (.var (Fin.last _))) (.app of_row.wk.wk.wk.wk (more_trees rows trees (.var (Fin.last _).castSucc.castSucc.castSucc) (.var (Fin.last _).castSucc))))))
variable {rows trees into of_tree of_row at_node at_none at_more}
theorem any_tree {f : Fin 0 → Metalean.Level ℓ} {g k : Fin 0 → Expr ζ ℓ n} {h : (i : Fin tree_sig.nnestables) → Expr ζ ℓ (n + tree_sig.arity i)} {s : Fin 1} : (⟨trees, f, g, h⟩ : IndArgs ζ ℓ n tree_sig).ind s k = a_tree trees := by
  obtain rfl := Fin.eq_zero s; unfold a_tree; congr! 1; congr! 1
theorem any_row {f : Fin 0 → Metalean.Level ℓ} {g k : Fin 0 → Expr ζ ℓ n} {h : Fin 1 → Expr ζ ℓ n} {s : Fin 1} (is : h 0 = a_tree trees) : (⟨rows, f, g, h⟩ : IndArgs ζ ℓ n row_sig).ind s k = trees_ rows trees := by
  obtain rfl := Fin.eq_zero s; obtain rfl : h = fun _ => a_tree trees := funext fun i => by obtain rfl := Fin.eq_zero i; exact is
  unfold trees_; congr! 1; congr! 1
theorem any_node {f : Fin 0 → Metalean.Level ℓ} {g k : Fin 0 → Expr ζ ℓ n} {h : (i : Fin tree_sig.nnestables) → Expr ζ ℓ (n + tree_sig.arity i)} {s c : Fin 1} {held : Fin 1 → Expr ζ ℓ n} {those : Expr ζ ℓ n} (is : held 0 = those) : (⟨trees, f, g, h⟩ : IndArgs ζ ℓ n tree_sig).ctor s c k held = node trees those := by
  obtain rfl := Fin.eq_zero s; obtain rfl := Fin.eq_zero c; obtain rfl : held = fun _ => those := funext fun i => by obtain rfl := Fin.eq_zero i; exact is
  unfold node; congr! 1; congr! 1
theorem any_none {f : Fin 0 → Metalean.Level ℓ} {g k held : Fin 0 → Expr ζ ℓ n} {h : Fin 1 → Expr ζ ℓ n} {s : Fin 1} (is : h 0 = a_tree trees) : (⟨rows, f, g, h⟩ : IndArgs ζ ℓ n row_sig).ctor s 0 k held = no_trees rows trees := by
  obtain rfl := Fin.eq_zero s; obtain rfl : h = fun _ => a_tree trees := funext fun i => by obtain rfl := Fin.eq_zero i; exact is
  unfold no_trees; congr! 1; congr! 1
theorem any_more {f : Fin 0 → Metalean.Level ℓ} {g k : Fin 0 → Expr ζ ℓ n} {h : Fin 1 → Expr ζ ℓ n} {s : Fin 1} {held : Fin 2 → Expr ζ ℓ n} {one those : Expr ζ ℓ n} (is : h 0 = a_tree trees) (first : held 0 = one) (next : held 1 = those) : (⟨rows, f, g, h⟩ : IndArgs ζ ℓ n row_sig).ctor s 1 k held = more_trees rows trees one those := by
  obtain rfl := Fin.eq_zero s; obtain rfl : h = fun _ => a_tree trees := funext fun i => by obtain rfl := Fin.eq_zero i; exact is
  obtain rfl : held = ![one, those] := funext fun | 0 => first | 1 => next
  unfold more_trees; congr! 1; congr! 1
/-- What is chosen for a node's list is what takes lists of trees apart. -/
theorem row_taken_is {f : Fin 0 → Metalean.Level ℓ} {g : Fin 0 → Expr ζ ℓ n} {arg : Fin 1 → PosField ζ ℓ n (.leaf 0 : FieldSig tree_sig.toIndArity)} :
    added (ds := fun _ => .leaf 0) E (tree_taken trees into of_tree of_row at_node at_none at_more) rows f g arg ⟨into, fun _ => of_row, fun _ => ![at_none, at_more], row_choices⟩ (fun _ => .leaf) = row_taken rows trees into of_tree of_row at_node at_none at_more E := by
  obtain rfl : f = nofun := Subsingleton.elim _ _
  obtain rfl : g = nofun := Subsingleton.elim _ _
  obtain rfl : arg = fun _ => .leaf nofun := funext fun i => by cases arg i; congr! 1
  rfl
theorem tree_field (tree_at : (E.get trees).block = tree rows) {s c j} : (tree_taken trees into of_tree of_row at_node at_none at_more).field E s c j = .ofEliminator (row_taken rows trees into of_tree of_row at_node at_none at_more E) 0 nofun := by
  rw [Eliminator.field, IndArgs.posField, show (tree_taken trees into of_tree of_row at_node at_none at_more).args.head = trees from rfl, tree_at]
  change PosField.interpret E (Eliminator.subst (Subst.wkN 0) _) (.nested rows _ _ (fun _ => .leaf _) _) (.nested _ _) = _
  rw [show (Subst.wkN 0 : Subst ζ ℓ n n) = Subst.id from rfl, Eliminator.subst_id, PosField.interpret]
  refine congrArg₂ (fun F is => Lifting.ofEliminator F 0 is) row_taken_is (Subsingleton.elim _ _)
theorem tree_subst {m : Nat} {σ : Subst ζ ℓ n m} : (a_tree trees).subst σ = a_tree trees := any_tree
theorem row_subst {m : Nat} {σ : Subst ζ ℓ n m} : (trees_ rows trees).subst σ = trees_ rows trees := any_row any_tree
theorem row_type : (Lifting.ofEliminator (row_taken rows trees into of_tree of_row at_node at_none at_more E) 0 nofun).type = trees_ rows trees := any_row any_tree
theorem tree_type : (Lifting.ofEliminator (tree_taken trees into of_tree of_row at_node at_none at_more) 0 nofun).type = a_tree trees := any_tree
/-- What a list holds is shown so: a tree by what takes trees apart, a list of them by what takes these. -/
theorem row_fields (row_at : (E.get rows).block = row) {s} {j : Fin 2} : (row_taken rows trees into of_tree of_row at_node at_none at_more E).field E s 1 j = ![.ofEliminator (tree_taken trees into of_tree of_row at_node at_none at_more) 0 nofun, .ofEliminator (row_taken rows trees into of_tree of_row at_node at_none at_more E) 0 nofun] j := by
  obtain rfl := Fin.eq_zero s
  rw [Eliminator.field, IndArgs.posField, show (row_taken rows trees into of_tree of_row at_node at_none at_more E).args.head = rows from rfl, row_at]
  match j with
  | 0 =>
    change PosField.interpret E (Eliminator.subst (Subst.wkN 0) _) (.input _) .input = _
    rw [show (Subst.wkN 0 : Subst ζ ℓ n n) = Subst.id from rfl, Eliminator.subst_id, PosField.interpret]
    change (Lifting.subst _ (PosField.interpret E (Eliminator.subst (Subst.wkN 0) _) (.leaf _) .leaf)) = _
    rw [show (Subst.wkN 0 : Subst ζ ℓ n n) = Subst.id from rfl, Eliminator.subst_id, PosField.interpret]
    refine (congrArg (Lifting.subst · _) (funext fun v => Fin.append_left Subst.id _ v)).trans ((Lifting.subst_id _).trans ?_)
    exact congrArg (Lifting.ofEliminator _ 0) (Subsingleton.elim _ _)
  | 1 =>
    change PosField.interpret E (Eliminator.subst (Subst.wkN 0) _) (.leaf _) .leaf = _
    rw [show (Subst.wkN 0 : Subst ζ ℓ n n) = Subst.id from rfl, Eliminator.subst_id, PosField.interpret]
    exact congrArg (Lifting.ofEliminator _ 0) (Subsingleton.elim _ _)
theorem tree_motive (tree_at : (E.get trees).block = tree rows) {s} : (tree_taken trees into of_tree of_row at_node at_none at_more).motiveType s E = .forallE (a_tree trees) (.sort into) := by
  rw [Eliminator.motiveType, show (tree_taken trees into of_tree of_row at_node at_none at_more).args.head = trees from rfl, tree_at]
  exact congrArg (Expr.forallE · _) any_tree
theorem row_motive (row_at : (E.get rows).block = row) {s} : (row_taken rows trees into of_tree of_row at_node at_none at_more E).motiveType s E = .forallE (trees_ rows trees) (.sort into) := by
  rw [Eliminator.motiveType, show (row_taken rows trees into of_tree of_row at_node at_none at_more E).args.head = rows from rfl, row_at]
  refine congrArg (Expr.forallE · _) (any_row ?_)
  exact (congrArg (Expr.subst _) any_tree).trans tree_subst
theorem tree_minor (tree_at : (E.get trees).block = tree rows) {s c} : (tree_taken trees into of_tree of_row at_node at_none at_more).caseFnType E s c = .forallE (trees_ rows trees) (.forallE (.app of_row.wk (.var (Fin.last _))) (.app of_tree.wk.wk (node trees (.var (Fin.last _).castSucc)))) := by
  rw [Eliminator.caseFnType, Eliminator.caseTele, show (tree_taken trees into of_tree of_row at_node at_none at_more).field E s c = _ from funext fun _ => tree_field tree_at, Eliminator.caseType, Eliminator.iotaType, Eliminator.targetIndices]
  simp only [show (tree_taken trees into of_tree of_row at_node at_none at_more).args.head = trees from rfl, tree_at]
  change Expr.forallE (Expr.subst (Subst.wkN 0) _) (.forallE (Expr.subst (Subst.lift (Subst.wkN 0)) (.app of_row.wk (.var (Fin.last _)))) _) = _
  rw [show (Subst.wkN 0 : Subst ζ ℓ n n) = Subst.id from rfl, Subst.lift_id, Expr.subst_id, Expr.subst_id, row_type]
  refine congrArg (Expr.forallE _) (congrArg (Expr.forallE _) (congrArg₂ Expr.app ?_ ?_))
  · change of_tree.subst (Subst.comp (Subst.wkN 0) (Subst.wkN 2)) = _
    rw [← Expr.subst_subst, show (Subst.wkN 0 : Subst ζ ℓ n n) = Subst.id from rfl, Expr.subst_id]; exact (Expr.wkN_eq_subst _ _).symm
  · exact any_node rfl
/-- What is asked at a list of no trees and of one before others. -/
theorem row_minor (row_at : (E.get rows).block = row) {s} : (row_taken rows trees into of_tree of_row at_node at_none at_more E).caseFnType E s 0 = .app of_row (no_trees rows trees) ∧ (row_taken rows trees into of_tree of_row at_node at_none at_more E).caseFnType E s 1 = .forallE (a_tree trees) (.forallE (.app of_tree.wk (.var (Fin.last _))) (.forallE (trees_ rows trees) (.forallE (.app of_row.wk.wk.wk (.var (Fin.last _))) (.app of_row.wk.wk.wk.wk (more_trees rows trees (.var (Fin.last _).castSucc.castSucc.castSucc) (.var (Fin.last _).castSucc)))))) := by
  constructor
  · rw [Eliminator.caseFnType, Eliminator.caseTele, Eliminator.caseType, Eliminator.iotaType, Eliminator.targetIndices]
    change Expr.app (of_row.subst (Subst.comp (Subst.wkN 0) (Subst.wkN 0))) _ = _
    rw [show Subst.comp (Subst.wkN 0) (Subst.wkN 0) = (Subst.id : Subst ζ ℓ n n) from rfl, Expr.subst_id]
    exact congrArg (Expr.app _) (any_none ((congrArg (Expr.subst _) any_tree).trans tree_subst))
  · rw [Eliminator.caseFnType, Eliminator.caseTele, show (row_taken rows trees into of_tree of_row at_node at_none at_more E).field E s 1 = _ from funext fun _ => row_fields row_at, Eliminator.caseType, Eliminator.iotaType, Eliminator.targetIndices]
    change Expr.forallE (Expr.subst (Subst.wkN 0) _) (.forallE (Expr.subst (Subst.lift (Subst.wkN 0)) (.app of_tree.wk (.var (Fin.last _)))) (.forallE (Expr.subst (Subst.wkN 2) _) (.forallE (Expr.subst (Subst.lift (Subst.wkN 2)) (.app of_row.wk (.var (Fin.last _)))) _))) = _
    rw [show (Subst.wkN 0 : Subst ζ ℓ n n) = Subst.id from rfl, Subst.lift_id, Expr.subst_id, Expr.subst_id]
    refine congrArg₂ Expr.forallE tree_type (congrArg (Expr.forallE _) (congrArg₂ Expr.forallE ((congrArg (Expr.subst _) row_type).trans row_subst) (congrArg₂ Expr.forallE ?_ (congrArg₂ Expr.app ?_ ?_))))
    · refine congrArg₂ Expr.app ?_ (Subst.lift_last _)
      rw [Expr.wk_subst_lift]; exact congrArg Expr.wk (Expr.wkN_eq_subst _ _).symm
    · change of_row.subst (Subst.comp (Subst.wkN 0) (Subst.wkN 4)) = _
      rw [← Expr.subst_subst, show (Subst.wkN 0 : Subst ζ ℓ n n) = Subst.id from rfl, Expr.subst_id]; exact (Expr.wkN_eq_subst _ _).symm
    · exact any_more ((congrArg (Expr.subst _) any_tree).trans tree_subst) rfl rfl
/-- What is chosen for a node's list is as MetaLean asks. -/
theorem chosen_right (row_at : (E.get rows).block = row) (asked : Asked rows trees into of_tree of_row at_node at_none at_more E Γ) {f : Fin 0 → Metalean.Level ℓ} {g is : Fin 0 → Expr ζ ℓ n} {arg : Fin 1 → PosField ζ ℓ n (.leaf 0 : FieldSig tree_sig.toIndArity)} :
    ChoiceEq E Γ (tree_taken trees into of_tree of_row at_node at_none at_more) (tree_taken trees into of_tree of_row at_node at_none at_more) (.nested (t := 0) (ds := fun _ => .leaf 0) rows f g arg is) (.nested (t := 0) (ds := fun _ => .leaf 0) rows f g arg is) (.nested ⟨into, fun _ => of_row, fun _ => ![at_none, at_more], row_choices⟩ fun _ => .leaf) (.nested ⟨into, fun _ => of_row, fun _ => ![at_none, at_more], row_choices⟩ fun _ => .leaf) := by
  have leaf : ∀ {k : Nat} {Δ : Ctx ζ ℓ 0 k} {F : Eliminator ζ ℓ k tree_sig} (field : PosField ζ ℓ k (.leaf 0 : FieldSig tree_sig.toIndArity)), E[Δ] ⊢ [F; field] .leaf ≡ [F; field] .leaf := fun field => by cases field; exact .leaf
  refine .nested (fun _ => leaf _) (.inl (by rw [row_at]; exact ⟨rfl, .inr (by simp [row])⟩)) (fun s => ?_) (fun s c => ?_) (fun s c j => ?_)
  · exact (congrArg (fun G => Defeq E Γ _ _ (Eliminator.motiveType G s E)) row_taken_is).mpr (row_motive row_at ▸ asked.of_row_)
  · refine (congrArg (fun G => Defeq E Γ _ _ (Eliminator.caseFnType E G s c)) row_taken_is).mpr ?_
    match c with
    | 0 => exact (row_minor row_at).1 ▸ asked.at_none_
    | 1 => exact (row_minor row_at).2 ▸ asked.at_more_
  · obtain rfl := Fin.eq_zero s
    change E[_] ⊢ [_; PosField.subst _ (PosField.instL _ (((E.get rows).block.ctors 0 c).positive j))] row_choices 0 c j ≡ [_; PosField.subst _ (PosField.instL _ (((E.get rows).block.ctors 0 c).positive j))] row_choices 0 c j
    rw [row_at]
    match c, j with
    | 1, ⟨0, _⟩ => exact .input
    | 1, ⟨1, _⟩ => exact .leaf
/-- Then a tree is taken apart so. -/
theorem tree_eliminates (row_at : (E.get rows).block = row) (tree_at : (E.get trees).block = tree rows) (asked : Asked rows trees into of_tree of_row at_node at_none at_more E Γ) : Eliminates E Γ (tree_taken trees into of_tree of_row at_node at_none at_more) where
  params := nofun
  inputs := nofun
  values := nofun
  allowed := .inl (by change (E.get trees).block.LargeElim E; rw [tree_at]; exact ⟨rfl, .inr (by simp [tree])⟩)
  motive _ := tree_motive tree_at ▸ asked.of_tree_
  minor s c := tree_minor tree_at ▸ asked.at_node_
  choices _ _ _ := by
    rw [IndArgs.posField, show (tree_taken trees into of_tree of_row at_node at_none at_more).args.head = trees from rfl, tree_at]
    change E[Γ] ⊢ [Eliminator.subst (Subst.wkN 0) _; PosField.nested rows _ _ _ _] _ ≡ [Eliminator.subst (Subst.wkN 0) _; PosField.nested rows _ _ _ _] _
    rw [show (Subst.wkN 0 : Subst ζ ℓ n n) = Subst.id from rfl, Eliminator.subst_id]
    exact chosen_right row_at asked

/-! ### What they compute to -/

variable (row_at : (E.get rows).block = row) (tree_at : (E.get trees).block = tree rows) (asked : Asked rows trees into of_tree of_row at_node at_none at_more E Γ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok)
include row_at tree_at asked sane good
/-- So is a list of trees, by what is chosen for a node's list. -/
theorem row_eliminates : Eliminates E Γ (row_taken rows trees into of_tree of_row at_node at_none at_more E) := by
  have := (tree_eliminates row_at tree_at asked).added (Δ := .nil) (ps' := fun p : Fin 0 => p.elim0) (σ := fun v : Fin 0 => v.elim0) (us := fun p : Fin 0 => p.elim0) (qs := fun p : Fin 0 => p.elim0) (args' := fun _ => .leaf fun i : Fin 0 => i.elim0) (is' := fun i : Fin 0 => i.elim0) (η := rows) (t := 0) (ds := fun _ => .leaf 0) (b := ⟨into, fun _ => of_row, fun _ => ![at_none, at_more], row_choices⟩) (es := fun _ => .leaf) sane good .nil (Subsingleton.elim _ _) (fun v : Fin 0 => v.elim0)
    (by rw [show (tree_taken trees into of_tree of_row at_node at_none at_more).args.head = trees from rfl, tree_at]; exact .nested (fun p : Fin 0 => p.elim0) (fun _ => .leaf fun i : Fin 0 => i.elim0) (fun _ => by rw [row_at]; rfl) fun i : Fin 0 => i.elim0) (by change ChoiceEq E Γ _ _ (.nested rows _ _ _ _) (.nested rows _ _ _ _) _ _; exact chosen_right row_at asked)
  rwa [show Kernel.added .. = _ from row_taken_is] at this
omit row_at tree_at asked sane good in
theorem nothing_given {k : Nat} {fs : Fin 0 → Expr ζ ℓ k} : (Fin.append Subst.id fs : Subst ζ ℓ (k + 0) k) = Subst.id := funext fun v => Fin.append_left Subst.id fs v
/-- At a node a tree computes to what shows it there, given the list and what is shown of the list. -/
theorem tree_computes {those : Expr ζ ℓ n} (held : E[Γ] ⊢ those : trees_ rows trees) :
    E[Γ] ⊢ (tree_taken trees into of_tree of_row at_node at_none at_more).apply 0 nofun (node trees those) ≡ .app (.app at_node those) ((row_taken rows trees into of_tree of_row at_node at_none at_more E).apply 0 nofun those) : .app of_tree (node trees those) := by
  have := (tree_eliminates row_at tree_at asked).computes sane good (s := 0) (c := 0) (fs := nofun) (xs := fun _ => those) nofun (fun _ => by
    rw [show (tree_taken trees into of_tree of_row at_node at_none at_more).args.head = trees from rfl, tree_at]
    exact (congrArg (Defeq E Γ _ _) (any_row any_tree)).mpr held)
  refine (congrArg₂ (fun one other => Defeq E Γ one other _) ?_ ?_).mp this
  · exact congrArg (fun is => Eliminator.apply _ 0 is _) (Subsingleton.elim _ _)
  · change Expr.app (.app at_node those) ((tree_taken trees into of_tree of_row at_node at_none at_more).iotaIH E 0 0 nofun (fun _ => those) 0) = _
    rw [Eliminator.iotaIH, tree_field tree_at, nothing_given, Lifting.subst_id, shown_taken]; rfl
/-- A list of trees computes at none to what shows it there. -/
theorem row_computes_none : E[Γ] ⊢ (row_taken rows trees into of_tree of_row at_node at_none at_more E).apply 0 nofun (no_trees rows trees) ≡ at_none : .app of_row (no_trees rows trees) := by
  have none_ : (row_taken rows trees into of_tree of_row at_node at_none at_more E).args.ctor 0 0 nofun nofun = no_trees rows trees := any_none any_tree
  have := (row_eliminates row_at tree_at asked sane good).computes sane good (s := 0) (c := 0) (fs := nofun) (xs := nofun) nofun nofun
  rw [Eliminator.iotaLhs, Eliminator.iotaType, none_] at this
  refine (congrArg (fun one => Defeq E Γ one _ _) ?_).mp this
  exact congrArg (fun is => Eliminator.apply _ 0 is _) (Subsingleton.elim _ _)
/-- And at a tree before others to what shows it there, given the tree and what is shown of it, and the others and what is shown of them. -/
theorem row_computes_more {one those : Expr ζ ℓ n} (first : E[Γ] ⊢ one : a_tree trees) (next : E[Γ] ⊢ those : trees_ rows trees) :
    E[Γ] ⊢ (row_taken rows trees into of_tree of_row at_node at_none at_more E).apply 0 nofun (more_trees rows trees one those) ≡
      .app (.app (.app (.app at_more one) ((tree_taken trees into of_tree of_row at_node at_none at_more).apply 0 nofun one)) those) ((row_taken rows trees into of_tree of_row at_node at_none at_more E).apply 0 nofun those) : .app of_row (more_trees rows trees one those) := by
  have more_ : (row_taken rows trees into of_tree of_row at_node at_none at_more E).args.ctor 0 1 nofun ![one, those] = more_trees rows trees one those := any_more any_tree rfl rfl
  have := (row_eliminates row_at tree_at asked sane good).computes sane good (s := 0) (c := 1) (fs := nofun) (xs := ![one, those]) nofun (fun j => by
    rw [show (row_taken rows trees into of_tree of_row at_node at_none at_more E).args.head = rows from rfl, row_at]
    match j with
    | 0 => exact (congrArg (Defeq E Γ _ _) ((congrArg (Expr.subst _) any_tree).trans tree_subst)).mpr first
    | 1 => exact (congrArg (Defeq E Γ _ _) (any_row any_tree)).mpr next)
  rw [Eliminator.iotaLhs, Eliminator.iotaType, more_] at this
  refine (congrArg₂ (fun one other => Defeq E Γ one other _) ?_ ?_).mp this
  · exact congrArg (fun is => Eliminator.apply _ 0 is _) (Subsingleton.elim _ _)
  · change Expr.app (.app (.app (.app at_more one) (Eliminator.iotaIH E _ 0 1 _ _ 0)) those) (Eliminator.iotaIH E _ 0 1 _ _ 1) = _
    rw [Eliminator.iotaIH, Eliminator.iotaIH, row_fields row_at, row_fields row_at, nothing_given, Lifting.subst_id, Lifting.subst_id]
    exact congrArg₂ (fun a b => Expr.app (.app (.app (.app at_more one) a) those) b) shown_taken shown_taken
omit row_at tree_at asked sane good in
/-- Both types are declared after any others. -/
theorem declared (sane : E ⊢ ok) : ((E.snoc (.inductive row)).snoc (.inductive (tree .here))) ⊢ ok :=
  .snoc (.snoc sane (.inductive row_right)) (.inductive (tree_right (by rw [Env.get_here]; exact row_map _)))
#print axioms tree_computes
#print axioms row_computes_more
#print axioms declared
end Forest
end Language.Kernel
