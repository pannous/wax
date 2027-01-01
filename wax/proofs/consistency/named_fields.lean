/- What is chosen for a field that holds values of a block's types within containers, told by names alone: which type of the block each container in the field is, and so on within that container. The choice made of such names is the same wherever variables are given values, levels are, or the environment grows, and a field of a container is read, by what takes the container apart, as the field of the block that it is once the container's arguments are put in. -/
import framed_stand
namespace Language.Kernel
open Metalean
namespace Branching
variable {t : Branching} {ζ ζ' : Sigs} {ℓ ℓ' n m : Nat}

/-! ### What the recursors share -/

/-- What is to be shown of each type of the block and what shows it at each case, at one level. -/
structure Asks (t : Branching) (ζ : Sigs) (ℓ n : Nat) where
  into : Metalean.Level ℓ
  motive : Fin t.sorts → Expr ζ ℓ n
  premises : t.Case → Expr ζ ℓ n
namespace Asks
def subst (σ : Subst ζ ℓ n m) (asks : Asks t ζ ℓ n) : Asks t ζ ℓ m := ⟨asks.into, fun s => (asks.motive s).subst σ, fun case => (asks.premises case).subst σ⟩
def instL (put_ : Param ℓ → Metalean.Level ℓ') (asks : Asks t ζ ℓ n) : Asks t ζ ℓ' n := ⟨asks.into{put_}, fun s => (asks.motive s){put_}, fun case => (asks.premises case){put_}⟩
def map (within : ζ ≤ ζ') (asks : Asks t ζ ℓ n) : Asks t ζ' ℓ n := ⟨asks.into, fun s => (asks.motive s).map within, fun case => (asks.premises case).map within⟩
variable {asks : Asks t ζ ℓ n}
theorem subst_subst {k : Nat} {σ : Subst ζ ℓ n m} {τ : Subst ζ ℓ m k} : (asks.subst σ).subst τ = asks.subst (σ.comp τ) := by simp only [subst, Expr.subst_subst]
theorem subst_id : asks.subst Subst.id = asks := by simp only [subst, Expr.subst_id]
theorem wkN_subst {k : Nat} {σ : Subst ζ ℓ n m} : (asks.subst (Subst.wkN k)).subst (σ.liftN k) = (asks.subst σ).subst (Subst.wkN k) := by rw [subst_subst, subst_subst, Subst.wkN_comp_liftN]
theorem wk_subst {σ : Subst ζ ℓ n m} : (asks.subst Subst.wk).subst σ.lift = (asks.subst σ).subst Subst.wk := by rw [subst_subst, subst_subst, Subst.wk_comp_lift]
theorem wkN_instL {k : Nat} {put_ : Param ℓ → Metalean.Level ℓ'} : (asks.subst (Subst.wkN k)).instL put_ = (asks.instL put_).subst (Subst.wkN k) := by simp only [subst, instL, wkN_out, Expr.wkN_instL]
theorem wk_instL {put_ : Param ℓ → Metalean.Level ℓ'} : (asks.subst Subst.wk).instL put_ = (asks.instL put_).subst Subst.wk := by simp only [subst, instL, Expr.subst_wk, Expr.instL_wk]
theorem wkN_map {k : Nat} {within : ζ ≤ ζ'} : (asks.subst (Subst.wkN k)).map within = (asks.map within).subst (Subst.wkN k) := by simp only [subst, map, wkN_out, Expr.map_wkN]
theorem wk_map {within : ζ ≤ ζ'} : (asks.subst Subst.wk).map within = (asks.map within).subst Subst.wk := by simp only [subst, map, Expr.subst_wk, Expr.map_wk]
end Asks

/-! ### The names of a field -/

/-- Which types of the block the containers in a field are: each type a container declares and each case of it is one of the block's, its fields named in the same way, and so are its arguments. -/
inductive Naming (t : Branching) : {α : IndArity} → FieldSig α → Type
  | const {α : IndArity} : Naming t (.const : FieldSig α)
  | pi {α : IndArity} {d : FieldSig α} (body : Naming t d) : Naming t (.pi d)
  | leaf {α : IndArity} {s : Fin α.nsorts} : Naming t (.leaf s)
  | input {α : IndArity} {i : Fin α.nnestables} : Naming t (.input i)
  | nested {α κ : IndArity} {fields : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → Fin (κ.ctors s c).nposFields → FieldSig κ} {s : Fin κ.nsorts} {args : Fin κ.nnestables → FieldSig α} (sort : Fin κ.nsorts → Fin t.sorts) (case : ∀ s, Fin (κ.nctors s) → Fin (t.cases (sort s)))
      (inner : ∀ s c j, Naming t (fields s c j)) (arguments : ∀ i, Naming t (args i)) : Naming t (.nested κ fields s args)
namespace Naming
/-- What is chosen for a field of these names. -/
def choice : {α : IndArity} → {d : FieldSig α} → Naming t d → {n : Nat} → Asks t ζ ℓ n → FieldElim ζ ℓ n d
  | _, _, .const, _, _ => .skip
  | _, _, .pi body, _, asks => .pi (body.choice (asks.subst Subst.wk))
  | _, _, .leaf, _, _ => .leaf
  | _, _, .input, _, _ => .input
  | _, _, .nested sort case inner arguments, _, asks => .nested ⟨asks.into, fun s => asks.motive (sort s), fun s c => asks.premises ⟨sort s, case s c⟩, fun s c j => (inner s c j).choice (asks.subst (Subst.wkN _))⟩ fun i => (arguments i).choice (asks.subst (Subst.wkN _))
/-- What takes the values of a container apart, all of whose types are types of the block. -/
def block {κ : IndArity} {fields : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → Fin (κ.ctors s c).nposFields → FieldSig κ} (sort : Fin κ.nsorts → Fin t.sorts) (case : ∀ s, Fin (κ.nctors s) → Fin (t.cases (sort s))) (inner : ∀ s c j, Naming t (fields s c j)) (asks : Asks t ζ ℓ n) : BlockElim ζ ℓ n ⟨κ, fields⟩ :=
  ⟨asks.into, fun s => asks.motive (sort s), fun s c => asks.premises ⟨sort s, case s c⟩, fun s c j => (inner s c j).choice (asks.subst (Subst.wkN _))⟩
variable {α : IndArity} {d : FieldSig α} {asks asks' : Asks t ζ ℓ n}
theorem choice_subst {names : Naming t d} {σ : Subst ζ ℓ n m} : (names.choice asks).subst σ = names.choice (asks.subst σ) := by
  induction names generalizing n m with
  | const => rfl
  | pi _ ih => exact congrArg FieldElim.pi (ih.trans (congrArg _ Asks.wk_subst))
  | leaf => rfl
  | input => rfl
  | nested sort case inner arguments ih ih' =>
    simp only [choice, FieldElim.subst, BlockElim.subst, ih, ih', Asks.wkN_subst]; rfl
theorem choice_instL {names : Naming t d} {put_ : Param ℓ → Metalean.Level ℓ'} : (names.choice asks).instL put_ = names.choice (asks.instL put_) := by
  induction names generalizing n with
  | const => rfl
  | pi _ ih => exact congrArg FieldElim.pi (ih.trans (congrArg _ Asks.wk_instL))
  | leaf => rfl
  | input => rfl
  | nested sort case inner arguments ih ih' =>
    simp only [choice, FieldElim.instL, BlockElim.instL, ih, ih', Asks.wkN_instL]; rfl
theorem choice_map {names : Naming t d} {within : ζ ≤ ζ'} : (names.choice asks).map within = names.choice (asks.map within) := by
  induction names generalizing n with
  | const => rfl
  | pi _ ih => exact congrArg FieldElim.pi (ih.trans (congrArg _ Asks.wk_map))
  | leaf => rfl
  | input => rfl
  | nested sort case inner arguments ih ih' =>
    simp only [choice, FieldElim.map, BlockElim.map, ih, ih', Asks.wkN_map]; rfl
section
variable {κ : IndArity} {fields : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → Fin (κ.ctors s c).nposFields → FieldSig κ} {sort : Fin κ.nsorts → Fin t.sorts} {case : ∀ s, Fin (κ.nctors s) → Fin (t.cases (sort s))} {inner : ∀ s c j, Naming t (fields s c j)}
theorem block_subst {σ : Subst ζ ℓ n m} : (block sort case inner asks).subst σ = block sort case inner (asks.subst σ) := by
  simp only [block, BlockElim.subst, choice_subst, Asks.wkN_subst]; rfl
theorem block_instL {put_ : Param ℓ → Metalean.Level ℓ'} : (block sort case inner asks).instL put_ = block sort case inner (asks.instL put_) := by
  simp only [block, BlockElim.instL, choice_instL, Asks.wkN_instL]; rfl
theorem block_map {within : ζ ≤ ζ'} : (block sort case inner asks).map within = block sort case inner (asks.map within) := by
  simp only [block, BlockElim.map, choice_map, Asks.wkN_map]; rfl
end
/-- It shows something of each value. -/
theorem shows (names : Naming t d) (fields : (s : Fin α.nsorts) → (c : Fin (α.nctors s)) → Fin (α.ctors s c).nposFields → FieldSig α) : Shows (ι := ⟨α, fields⟩) (names.choice asks) := by
  induction names generalizing n with
  | const => exact .const
  | pi _ ih => exact .pi (ih fields)
  | leaf => exact .leaf
  | input => exact .input
  | nested _ _ _ _ _ ih => exact .nested fun i => ih i fields
/-- It is to show the same, whatever the premises. -/
theorem alike (names : Naming t d) (fields : (s : Fin α.nsorts) → (c : Fin (α.nctors s)) → Fin (α.ctors s c).nposFields → FieldSig α) (same : asks.motive = asks'.motive) : Alike (ι := ⟨α, fields⟩) (names.choice asks) (names.choice asks') := by
  induction names generalizing n with
  | const => exact .skip
  | pi _ ih => exact .pi (ih fields (by simp only [Asks.subst, same]))
  | leaf => exact .leaf
  | input => exact .input
  | nested sort _ _ _ _ ih =>
    simp only [choice, same]
    exact .nested fun i => ih i fields (by simp only [Asks.subst, same])
/-- Those of a function to what has these. -/
def after : (count : Nat) → {d : FieldSig α} → Naming t d → Naming t (shape_after count d)
  | 0, _, names => names
  | count + 1, _, names => after count (.pi names)
theorem after_choice {count : Nat} {names : Naming t d} {asks : Asks t ζ ℓ n} : (names.after count).choice asks = choice_after count (names.choice (asks.subst (Subst.wkN count))) := by
  induction count generalizing d with
  | zero => exact congrArg names.choice Asks.subst_id.symm
  | succ count ih =>
    refine (ih (names := .pi names)).trans (congrArg (choice_after count) (congrArg FieldElim.pi (congrArg names.choice ?_)))
    rw [Asks.subst_subst]; rfl
end Naming

/-! ### A field of a container, as one of the block -/

section
variable {α κ : IndArity} {fields : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → Fin (κ.ctors s c).nposFields → FieldSig κ} {ds : Fin κ.nnestables → FieldSig α}
/-- The shape of a field of a container once its arguments are of these shapes. -/
def shape_put (fields : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → Fin (κ.ctors s c).nposFields → FieldSig κ) (ds : Fin κ.nnestables → FieldSig α) : FieldSig κ → FieldSig α
  | .const => .const
  | .pi d => .pi (shape_put fields ds d)
  | .leaf s => .nested κ fields s ds
  | .input i => ds i
  | .nested κ' fields' s args => .nested κ' fields' s fun i => shape_put fields ds (args i)
/-- The field itself, once the container is given these. -/
def field_put (η : Head ζ (.inductive ⟨κ, fields⟩)) (levels : Fin κ.nlevels → Metalean.Level ℓ) : {n : Nat} → (qs : Subst ζ ℓ κ.nparams n) → (args : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)) → {d : FieldSig κ} → PosField ζ ℓ n d → PosField ζ ℓ n (shape_put fields ds d)
  | _, _, _, _, .const type level => .const type level
  | _, qs, args, _, .pi type level body => .pi type level (field_put η levels (qs.comp Subst.wk) (fun i => (args i).subst (Subst.wk.liftN _)) body)
  | _, qs, args, _, .leaf is => .nested η levels qs args is
  | _, _, args, _, .input (i := i) spots => (args i).subst (Fin.append Subst.id spots)
  | _, qs, args, _, .nested η' levels' qs' args' is => .nested η' levels' qs' (fun i => field_put η levels (qs.comp (Subst.wkN _)) (fun j => (args j).subst ((Subst.wkN _).liftN _)) (args' i)) is
/-- Its names. -/
def Naming.put (sort : Fin κ.nsorts → Fin t.sorts) (case : ∀ s, Fin (κ.nctors s) → Fin (t.cases (sort s))) (inner : ∀ s c j, Naming t (fields s c j)) (arguments : ∀ i, Naming t (ds i)) : {d : FieldSig κ} → Naming t d → Naming t (shape_put fields ds d)
  | _, .const => .const
  | _, .pi body => .pi (put sort case inner arguments body)
  | _, .leaf => .nested sort case inner arguments
  | _, .input (i := i) => arguments i
  | _, .nested sort' case' inner' arguments' => .nested sort' case' inner' fun i => put sort case inner arguments (arguments' i)
end
/-- What takes the container apart, where its arguments are taken apart by what takes the block's own types apart, reads a field of it as that takes the field it is there. -/
theorem shown_put {ι : IndSig} {κ : IndArity} {fields : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → Fin (κ.ctors s c).nposFields → FieldSig κ} {ds : Fin κ.nnestables → FieldSig ι.toIndArity} {η : Head ζ (.inductive ⟨κ, fields⟩)} {levels : Fin κ.nlevels → Metalean.Level ℓ}
    {sort : Fin κ.nsorts → Fin t.sorts} {case : ∀ s, Fin (κ.nctors s) → Fin (t.cases (sort s))} {inner : ∀ s c j, Naming t (fields s c j)} {arguments : ∀ i, Naming t (ds i)} {d : FieldSig κ} (names : Naming t d) {F : Eliminator ζ ℓ n ι} {qs : Subst ζ ℓ κ.nparams n} {args : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)} {asks : Asks t ζ ℓ n} {field : PosField ζ ℓ n d} :
    shown (tied F η levels qs args (Naming.block sort case inner asks) fun i => (arguments i).choice (asks.subst (Subst.wkN _))) field (names.choice asks) = shown F (field_put η levels qs args field) ((names.put sort case inner arguments).choice asks) := by
  induction names generalizing n F with
  | const => cases field; rfl
  | pi body ih =>
    cases field with
    | pi type level field =>
      simp only [Naming.choice, shown, field_put, Naming.put]
      refine congrArg (Lifting.pi type level) ?_
      rw [tied_subst, Naming.block_subst]
      simp only [Naming.choice_subst, Asks.wkN_subst]
      exact ih
  | leaf => cases field; rfl
  | input =>
    cases field with
    | input spots =>
      rename_i i
      change (inputLifting (tied _ _ _ _ _ _ _) i).subst _ = shown F ((args i).subst (Fin.append Subst.id spots)) ((arguments i).choice asks)
      change (shown (F.subst (Subst.wkN _)) (args i) ((arguments i).choice (asks.subst (Subst.wkN _)))).subst _ = _
      rw [shown_subst, Naming.choice_subst, Asks.subst_subst, Eliminator.subst_subst, Subst.wkN_comp_append, Eliminator.subst_id, Asks.subst_id]
  | nested sort' case' inner' arguments' _ ih =>
    cases field with
    | nested η' levels' qs' args' is =>
      simp only [Naming.choice, shown, field_put, Naming.put]
      refine congrArg (fun as => Lifting.ofEliminator (Eliminator.ofLiftings η' levels' qs' as _) _ is) (funext fun i => ?_)
      rw [tied_subst, Naming.block_subst]
      simp only [Naming.choice_subst, Asks.wkN_subst]
      exact ih i
#print axioms shown_put
end Branching
end Language.Kernel
