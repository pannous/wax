/- A tree with a list of trees, and that list, stand as one block with their recursors: the tree is the block's own type, the list the one container added to it, whose parameter is given as a value of the tree. So each recursor takes what a case holds in wax's order and computes there as wax's rules of the two do, each asking the other. -/
import contained_example
import nests_typed
namespace Language.Kernel
namespace Grove
open Metalean Branching

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
variable (rows : Head ζ (.inductive row_opening.sig)) (trees : Head ζ (.inductive tree_opening.sig))
theorem none_same {X : Type} {f g : Fin 0 → X} : f = g := funext fun i => i.elim0
/-- The list, whose cases hold a tree and a list where they hold a value of its parameter and a list. -/
noncomputable def list_block : Branching.Block grove ζ where
  of := row
  words := row_text
  opening := row_opening
  said := row_said
  head := rows
  levels p := p.elim0
  args _ := own_tree trees
  sort _ := (1 : Fin 2)
  index _ := .refl _
  index_is _ _ := rfl
  case _ := .refl _
  place _ _ := .refl _
  place_is _ _ _ := rfl
  seat
    | 0, 1, ⟨0, _⟩ => .inl (0 : Fin 1)
    | 0, 1, ⟨1, _⟩ => .inr (0 : Fin 1)
  seat_is
    | 0, 1, ⟨0, _⟩ => rfl
    | 0, 1, ⟨1, _⟩ => rfl
  names _ _ := .input
/-- The tree, whose field is such a list. -/
noncomputable def own_block : Branching.Block grove ζ where
  of := tree
  words := tree_text rows (own_tree trees)
  opening := tree_opening
  said := tree_said rows (own_tree trees)
  head := trees
  levels p := p.elim0
  args p := .var p
  sort _ := (0 : Fin 2)
  index _ := .refl _
  index_is _ _ := rfl
  case _ := .refl _
  place _ _ := .refl _
  place_is _ _ _ := rfl
  seat _ _ _ := .inl (0 : Fin 1)
  seat_is
    | 0, 0, own => by obtain rfl : own = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _; rfl
  names _ _ := .nested (list_block rows trees).sort (fun s => ((list_block rows trees).case s).symm) (list_block rows trees).inner fun _ => .leaf
noncomputable def grove_nest : Nest grove ζ where
  base := own_block rows trees
  count := 1
  added _ := list_block rows trees
  shapes _ _ := .leaf (0 : Fin 1)
  fields _ _ := .leaf fun i => i.elim0
  arguments _ _ := .leaf
noncomputable def grove_places : ∀ s : Fin 2, (grove_nest rows trees).Place s
  | 0 => .own (nest := grove_nest rows trees) (0 : Fin 1)
  | 1 => .added (nest := grove_nest rows trees) (0 : Fin 1) (0 : Fin 1)
/-- What stands for the two, and for a value of each taken apart. -/
noncomputable def grove_whole : Realised grove ζ := ((grove_nest rows trees).frames (grove_places rows trees)).stand
section
variable {rows trees}
theorem tree_kind {levels : Fin 0 → Metalean.Level ℓ} {ps : Fin 1 → Expr ζ ℓ n} {is : Fin 0 → Expr ζ ℓ n} : kind (grove_whole rows trees) levels ps (0 : Fin 2) is = trees_of trees (ps 0) := gathered_kind.trans (trees_any trees)
/-- A list of trees, as a field of a tree. -/
theorem list_is {levels : Fin 0 → Metalean.Level ℓ} {ps : Fin 1 → Expr ζ ℓ n} {us : Fin 0 → Metalean.Level ℓ} {qs is : Fin 0 → Expr ζ ℓ n} {of : Fin 1 → PosField ζ ℓ n (.leaf (0 : Fin 1) : FieldSig tree_opening.arity)} {is' : Fin 0 → Expr ζ ℓ n} :
    (⟨.nested (fields := row_opening.sig.fields) (t := (0 : Fin 1)) rows us qs of is, .nested (list_block rows trees).sort (fun s => ((list_block rows trees).case s).symm) (list_block rows trees).inner fun _ => .leaf⟩ : Branching.Held grove tree_opening.arity ζ ℓ n) =
      Nest.Place.whole (nest := grove_nest rows trees) (.added (0 : Fin 1) (0 : Fin 1)) levels ps is' := by
  obtain rfl : us = (list_block rows trees).at_levels levels := none_same
  obtain rfl : qs = (list_block rows trees).kept le_rfl levels ps := none_same
  obtain rfl : is = fun i => is' ((list_block rows trees).index (0 : Fin 1) i) := none_same
  obtain rfl : of = (grove_nest rows trees).given (0 : Fin 1) le_rfl levels ps := funext fun i => by
    cases of i; exact congrArg PosField.leaf none_same
  rfl
/-- What a tree and a list of trees hold is, as a field of a tree, a tree or such a list. -/
theorem grove_holds (levels : Fin 0 → Metalean.Level ℓ) (ps : Fin 1 → Expr ζ ℓ n) : ∀ (case : grove.Case) (held : Fin (grove.size case) → Expr ζ ℓ n) (own : Fin (grove.holds case)),
    (grove_places rows trees case.1).seen levels ps case.2 held own = ((grove_places rows trees (grove.of case own)).whole levels (fun p => (ps p).wkN _) (grove_text.aims levels ps (others held) own)).after (grove.arms case own) (fun place => ((grove_text.arm case own place){levels}).subst ((Branching.given ps (others held) (grove.ahead_low case own)).liftN place)) fun _ => .zero
  | ⟨(0 : Fin 2), one⟩, _, _ => by obtain rfl := Fin.eq_zero one; exact list_is
  | ⟨(1 : Fin 2), (1 : Fin 2)⟩, _, ⟨0, _⟩ => congrArg (fun is => (⟨.leaf is, .leaf⟩ : Branching.Held grove tree_opening.arity ζ ℓ n)) none_same
  | ⟨(1 : Fin 2), (1 : Fin 2)⟩, _, ⟨1, _⟩ => list_is
/-- A type above propositions is taken apart into every level. -/
theorem large {ι : IndSig} {I : Inductive ζ ι} (level : I.level = .one) (flag : ι.hasLargeElim = true) : I.LargeElim E := ⟨flag, .inr (by rw [level])⟩
variable (sane : E ⊢ ok) (row_at : (E.get rows).block = (row_said (ζ := ζ)).block) (tree_at : (tree_said rows (own_tree trees)).At E trees)
include sane row_at tree_at
theorem grove_typed : (grove_nest rows trees).Typed (grove_places rows trees) (fun _ => 0) 1 E grove_text where
  base_at := tree_at
  added_at _ := .flat rfl row_at
  opens _ _ := trees_any trees
  holds levels ps case held own := ⟨fun _ => .zero, grove_holds levels ps case held own⟩
  only at_ := by cases at_ with
    | own s => obtain rfl := Fin.eq_zero s; rfl
    | added b s => obtain rfl := Fin.eq_zero b; obtain rfl := Fin.eq_zero s; rfl
  written
    | (0 : Fin 2) => {
      right := tree_right sane row_at (own_typed tree_at)
      level := by change Metalean.Level.one{_} = Metalean.Level.one; simp
      args := one_fits (CtxWF.var (0 : Fin 1) grove_params)
      spots := one_fits (CtxWF.var (0 : Fin 1) grove_params)
      spots_back := one_here (Δ := .snoc .nil (.sort .one)) (CtxWF.var (0 : Fin 1) grove_params)
      field := fun one field => by
        obtain rfl := Fin.eq_zero one; obtain rfl := Fin.eq_zero field
        exact ⟨(0 : Fin 2), rfl, fun _ _ _ => (lies_param (text := grove_text) (case := ⟨0, 0⟩) (p := (0 : Fin 1)) rfl).trans (lies_param (text := tree_text rows (own_tree trees)) (case := ⟨0, 0⟩) (p := (0 : Fin 1)) rfl).symm⟩
      target := fun _ _ _ _ _ _ => none_same }
    | (1 : Fin 2) => {
      right := row_right
      level := by change Metalean.Level.one{_} = Metalean.Level.one; simp
      args := one_fits (own_typed tree_at)
      spots := one_fits (own_typed tree_at)
      spots_back := one_here (Δ := .snoc .nil (.sort .one)) (CtxWF.var (0 : Fin 1) grove_params)
      field := fun _ field => field.elim0
      target := fun _ _ _ _ _ _ => none_same }
  words := grove_right
  base_params := tree_params
  base_args := one_fits (CtxWF.var (0 : Fin 1) grove_params)
  below_top _ := Nat.zero_lt_one
  base_of levels ps case value fs := .added (nest := grove_nest rows trees) (0 : Fin 1) (0 : Fin 1) (fun i : Fin 0 => i.elim0) Nat.zero_lt_one (fun _ => .leaf _) list_is
  added_of b levels ps case value fs := .leaf _
  given_of b levels ps i := .leaf _
  given_right b := ⟨fun p => p.elim0, fun p => p.elim0, fun p => p.elim0, fun p => p.elim0, fun p => p.elim0, fun _ => .leaf fun i => i.elim0, fun _ => by
    change Metalean.Level.one{_} = Metalean.Level.one{_}; simp⟩
  base_allowed _ := .inl (large rfl (by change (!false && (decide (Metalean.Level.one ≤ Metalean.Level.one) || _ || _ || _)) = true; simp))
  added_allowed _ _ _ _ := .inl (large rfl (by change (!false && (decide (Metalean.Level.one ≤ Metalean.Level.one) || _ || _ || _)) = true; simp))
/-- A tree with a list of trees, and that list, stand together with the recursors wax gives the two. -/
theorem grove_stands : (grove_whole rows trees).Stands E grove_text :=
  (grove_typed sane row_at tree_at).stands sane (fun s : Fin 2 => s.val)
    (fun
      | 0 => .inl fun _ _ same => ⟨none_same, one_same.mpr (one_same.mp same)⟩
      | 1 => .inr ⟨(0 : Fin 1), .one, rfl, by
        have := Contained.Names.type (η := grove_whole rows trees) (known := fun other : Fin 2 => other.val < 1) (k := 0) (0 : Fin 2) (by simp) (fun i => i.elim0)
        rwa [tree_kind] at this⟩)
    (fun
      | 0 => ⟨fun _ _ => rfl, fun _ => show tree.single 0 = true by decide, fun is => absurd is (show ¬ grove.lone = true by decide)⟩
      | 1 => ⟨fun _ _ => rfl, fun is => absurd is (show ¬ grove.single 1 = true by decide), fun is => absurd is (show ¬ grove.lone = true by decide)⟩)
end
/-- After any others that a list is among, a tree is declared so that the two stand together. -/
theorem groves_declared (sane : E ⊢ ok) (at_ : (E.get rows).block = (row_said (ζ := ζ)).block) : ∃ pre : Env.Prefix E (E.snoc (.inductive (tree_said rows .prop).block)), (E.snoc (.inductive (tree_said rows .prop).block)) ⊢ ok ∧ (grove_whole (rows.map pre.sigs) .here).Stands (E.snoc (.inductive (tree_said rows .prop).block)) grove_text :=
  have ⟨pre, sane, row_at, tree_at⟩ := declared rows sane at_
  ⟨pre, sane, grove_stands sane row_at tree_at⟩
#print axioms groves_declared
end Grove
end Language.Kernel
