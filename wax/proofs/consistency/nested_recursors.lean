/- What takes a value apart that holds values of its own type within another, such as a tree with a list of trees: MetaLean shows of each such list what the choice for that field says, by a recursor of the list whose elements are taken apart by the tree's. That recursor of the list is wax's recursor of the type added for it: it is well said where the tree's is, takes every value of the list, a variable too, and computes at each case of the list, where what is shown of an element is the tree's recursor at it. -/
import Metalean.SubjectReduction
namespace Language.Kernel
open Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {F : Eliminator ζ ℓ n ι}
/-- What is to be shown of values taken apart is well said: the types' parameters, and what is to be shown of these and of each opened one. -/
structure Aimed (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (F : Eliminator ζ ℓ n ι) : Prop where
  params : ∀ p, E[Γ] ⊢ F.args.params p : (E.get F.args.head).block.paramType F.args.levels F.args.params p
  inputs : ∀ i, PredicateEq E (Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i) ((E.get F.args.head).block.inputLevels i){F.args.levels} (inputLifting F i) (inputLifting F i)
  motive : ∀ s, E[Γ] ⊢ F.motive s : F.motiveType s E
/-- And so is what is chosen for each field that holds values of the types: what they are taken apart with is, but for what shows it. -/
structure Framed (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (F : Eliminator ζ ℓ n ι) : Prop extends Aimed E Γ F where
  choices : ∀ s c j, E[Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params] ⊢ [F.subst (Subst.wkN _); F.args.posField E s c j] F.choices s c j ≡ [F.subst (Subst.wkN _); F.args.posField E s c j] F.choices s c j
/-- And so are what shows it of each opened parameter, how far it goes, and what shows it at each case. -/
structure Eliminates (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (F : Eliminator ζ ℓ n ι) : Prop extends Framed E Γ F where
  values : ∀ i, E[(Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc (F.args.inputs i)] ⊢ F.sections i : F.predicates i
  allowed : (E.get F.args.head).block.RecAllowed E F.level
  minor : ∀ s c, E[Γ] ⊢ F.minor s c : F.caseFnType E s c
namespace Eliminates
/-- It takes every value of the type, whatever that is. -/
theorem taken (right : Eliminates E Γ F) {s : Fin ι.nsorts} {is is' : Subst ζ ℓ (ι.nindices s) n} {of of' : Expr ζ ℓ n} (spots : ∀ i, E[Γ] ⊢ is i ≡ is' i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i) (same : E[Γ] ⊢ of ≡ of' : F.args.ind s is) :
    E[Γ] ⊢ F.apply s is of ≡ F.apply s is' of' : Inductive.motiveResult (F.motive s) is of :=
  .recr ⟨rfl, rfl, right.params, fun i => (right.inputs i).type⟩ rfl (fun i => (right.inputs i).predicate) (fun i => (right.values i)) rfl right.allowed right.motive right.minor right.choices spots same
/-- At a case it computes to what shows it there, given all the case holds and what is shown of each field that holds values of the type. -/
theorem computes (right : Eliminates E Γ F) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {xs : Subst ζ ℓ (ι.ctors s c).nposFields n}
    (fields : ∀ f, E[Γ] ⊢ fs f : ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr F.args.levels F.args.params fs f) (held : ∀ j, E[Γ] ⊢ xs j : ((E.get F.args.head).block.ctors s c).positiveFieldExpr F.args fs j) :
    E[Γ] ⊢ F.iotaLhs E s c fs xs ≡ F.iotaRhs E s c fs xs : F.iotaType E s c fs xs :=
  WHRed.iota_defeq sane good (Eliminator.iotaLhs_hasType sane (.id good) right.params (fun i => (right.inputs i).type) (fun i => (right.inputs i).predicate) (fun i => (right.values i)) right.allowed right.motive right.minor right.choices fields held)
end Eliminates

/-! ### What is shown of a field -/

/-- Of what is of a type taken apart so, what that shows. -/
theorem shown_taken {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) n} {x : Expr ζ ℓ n} : (Lifting.ofEliminator F s is).value.inst x = F.apply s is x := by
  simp only [Lifting.ofEliminator, Expr.inst, Eliminator.apply_subst, Eliminator.subst_subst, Subst.wk_comp_extend, Eliminator.subst_id]
  exact congrArg₂ (F.apply s) (funext fun i => Expr.inst_wk (is i) x) (Subst.extend_last _ _)
variable {κ : IndArity} {fields : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → Fin (κ.ctors s c).nposFields → FieldSig κ} {t : Fin κ.nsorts} {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
/-- What takes the values of an added type apart: the container's recursor, with what is shown of a value of each opened parameter's argument. -/
def added (E : Env ζ) (F : Eliminator ζ ℓ n ι) (η : Head ζ (.inductive ⟨κ, fields⟩)) (ls : Fin κ.nlevels → Metalean.Level ℓ) (ps : Subst ζ ℓ κ.nparams n) (args : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)) (b : BlockElim ζ ℓ n ⟨κ, fields⟩) (es : (i : Fin κ.nnestables) → FieldElim ζ ℓ (n + κ.arity i) (ds i)) : Eliminator ζ ℓ n ⟨κ, fields⟩ :=
  .ofLiftings η ls ps (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) b
variable {η : Head ζ (.inductive ⟨κ, fields⟩)} {ls : Fin κ.nlevels → Metalean.Level ℓ} {ps : Subst ζ ℓ κ.nparams n} {args : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)} {b : BlockElim ζ ℓ n ⟨κ, fields⟩} {es : (i : Fin κ.nnestables) → FieldElim ζ ℓ (n + κ.arity i) (ds i)} {is : Subst ζ ℓ (κ.nindices t) n} {x : Expr ζ ℓ n}
/-- What is shown of a field within a container is the recursor of the added type at it. -/
theorem shown_within : ((PosField.nested η ls ps args is).interpret E F (.nested b es)).value.inst x = (added E F η ls ps args b es).apply t is x := by
  rw [PosField.interpret]; exact shown_taken
/-- Of a value of one of the types themselves, their own recursor at it. -/
theorem shown_own {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) n} : ((PosField.leaf is : PosField ζ ℓ n (.leaf s : FieldSig ι.toIndArity)).interpret E F .leaf).value.inst x = F.apply s is x := by
  rw [PosField.interpret]; exact shown_taken
/-- And where nothing is chosen, the value itself. -/
theorem shown_itself {d : FieldSig ι.toIndArity} {field : PosField ζ ℓ n d} : (field.interpret E F .skip).value.inst x = x := by
  rw [PosField.interpret_skip]; exact Subst.extend_last _ _
/-- In an added type's recursor, of a value of an opened parameter's argument what is shown of that. -/
theorem shown_argument {i : Fin κ.nnestables} {ys : Subst ζ ℓ (κ.arity i) n} : ((PosField.input ys : PosField ζ ℓ n (.input i : FieldSig κ)).interpret (ι := ⟨κ, fields⟩) E (added E F η ls ps args b es) .input).value.inst x = (((args i).interpret E (F.subst (Subst.wkN _)) (es i)).subst (Fin.append Subst.id ys)).value.inst x := by
  obtain ⟨_, _, _, _⟩ := b; rw [PosField.interpret]; rfl

/-! ### The recursor of an added type -/

variable {Δ : Ctx ζ ι.nlevels 0 m} {ps' : Subst ζ ι.nlevels ι.nparams m} {σ : Subst ζ ℓ m n} {us : Fin κ.nlevels → Metalean.Level ι.nlevels} {qs : Subst ζ ι.nlevels κ.nparams m} {args' : (i : Fin κ.nnestables) → PosField ζ ι.nlevels (m + κ.arity i) (ds i)} {is' : Subst ζ ι.nlevels (κ.nindices t) m}
/-- What is to be shown of the values of an added type is well said where that of the types' own is, once what is chosen for its arguments is; and so is what shows it of each argument where the types' own recursor is. -/
theorem Aimed.added_inputs (aimed : Aimed E Γ F) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (early : E[Δ] ⊢ ok) (given_ : Subst.comp ps'{F.args.levels} σ = F.args.params) (fits : E[Γ] ⊢ σ ⊣ Δ{F.args.levels})
    (params_ : ∀ p, E[Δ] ⊢ qs p : (E.get η).block.paramType us qs p) (args_ : ∀ i, PosFieldWF E (E.get F.args.head).block (Δ ++ (E.get η).block.inputTele us qs i) (ps'.comp (Subst.wkN _)) (args' i)) (levels_ : ∀ i, (args' i).level E (E.get F.args.head).block Metalean.Level.param = ((E.get η).block.inputLevels i){us})
    (chosen_ : ∀ i, E[Γ ++ (E.get η).block.inputTele us{F.args.levels} (Subst.comp qs{F.args.levels} σ) i] ⊢ [F.subst (Subst.wkN _); (args' i){F.args.levels}.subst (σ.liftN _)] es i ≡ [F.subst (Subst.wkN _); (args' i){F.args.levels}.subst (σ.liftN _)] es i) :
    (∀ p, E[Γ] ⊢ Subst.comp qs{F.args.levels} σ p : (E.get η).block.paramType us{F.args.levels} (Subst.comp qs{F.args.levels} σ) p) ∧ ∀ i, 
      let G := Kernel.added E F η us{F.args.levels} (Subst.comp qs{F.args.levels} σ) (fun i => (args' i){F.args.levels}.subst (σ.liftN _)) b es
      PredicateEq E (Γ ++ (E.get η).block.inputTele us{F.args.levels} (Subst.comp qs{F.args.levels} σ) i) ((E.get η).block.inputLevels i){us{F.args.levels}} (inputLifting G i) (inputLifting G i) ∧
        (Eliminates E Γ F → E[(Γ ++ (E.get η).block.inputTele us{F.args.levels} (Subst.comp qs{F.args.levels} σ) i).snoc (G.args.inputs i)] ⊢ G.sections i : G.predicates i) := by
  have same : E[Γ] ⊢ σ ≡ σ ⊣ Δ{F.args.levels} := fits
  have params (p) : E[Γ] ⊢ Subst.comp qs{F.args.levels} σ p : (E.get η).block.paramType us{F.args.levels} (Subst.comp qs{F.args.levels} σ) p := by
    simpa using! ((params_ p).instLevel F.args.levels).substitution_congr (.ofEq (early.instLevel _) same)
  have block := (sane.entryWF η).block
  refine ⟨params, fun i => ?_⟩
  have read := (args_ i).interpret (chosen_ i) sane rfl ((block.inputTele i params_).appendCtxWF early) ((block.inputTele i params).appendCtxWF good)
    (Inductive.params_lift given_) (Inductive.params_lift given_) rfl rfl (Defeq.params_wkN aimed.params) (PredicateEq.inputs_wkN fun i => (aimed.inputs i)) rfl
    (Defeq.motives_wkN aimed.motive) (block.liftInput i params_ same)
  rw [levels_ i, Metalean.Level.inst_inst] at read
  obtain ⟨into, what, premises, choices⟩ := b
  exact ⟨read.1, fun right => (read.2 (Defeq.sections_wkN fun i => (right.values i)) right.allowed (Defeq.minors_wkN right.minor) (ChoiceEq.choices_wkN right.choices)).value⟩
/-- Where the types' own recursor is well said, so is the one of each type added for a container that a case of theirs asks for, with the choice made there. -/
theorem Eliminates.added (right : Eliminates E Γ F) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (early : E[Δ] ⊢ ok) (given_ : Subst.comp ps'{F.args.levels} σ = F.args.params) (fits : E[Γ] ⊢ σ ⊣ Δ{F.args.levels})
    (asked : PosFieldWF E (E.get F.args.head).block Δ ps' (.nested η us qs args' is'))
    (chosen : E[Γ] ⊢ [F; (PosField.nested η us qs args' is'){F.args.levels}.subst σ] .nested b es ≡ [F; (PosField.nested η us qs args' is'){F.args.levels}.subst σ] .nested b es) :
    Eliminates E Γ (Kernel.added E F η us{F.args.levels} (Subst.comp qs{F.args.levels} σ) (fun i => (args' i){F.args.levels}.subst (σ.liftN _)) b es) := by
  cases asked with
  | nested params_ args_ levels_ _ =>
  cases chosen with
  | nested chosen_ allowed_ motive_ minor_ choices_ =>
  obtain ⟨params, inputs⟩ := right.toAimed.added_inputs sane good early given_ fits params_ args_ levels_ chosen_
  exact ⟨⟨⟨params, fun i => (inputs i).1, motive_⟩, choices_⟩, fun i => (inputs i).2 right, allowed_, minor_⟩

/-! ### Without the environment -/

variable {d : FieldSig ι.toIndArity} {ζ' : Sigs} {ℓ' : Nat}
/-- What is chosen for a field shows something of each value in it, and nothing only of what holds none. -/
inductive Shows : {n : Nat} → {d : FieldSig ι.toIndArity} → FieldElim ζ ℓ n d → Prop
  | const {n : Nat} : Shows (.skip : FieldElim ζ ℓ n (.const : FieldSig ι.toIndArity))
  | pi {n : Nat} {d : FieldSig ι.toIndArity} {choice : FieldElim ζ ℓ (n + 1) d} (body : Shows choice) : Shows (.pi choice)
  | leaf {n : Nat} {s : Fin ι.nsorts} : Shows (.leaf : FieldElim ζ ℓ n (.leaf s : FieldSig ι.toIndArity))
  | input {n : Nat} {i : Fin ι.nnestables} : Shows (.input : FieldElim ζ ℓ n (.input i : FieldSig ι.toIndArity))
  | nested {n : Nat} {κ : IndArity} {fields : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → Fin (κ.ctors s c).nposFields → FieldSig κ} {t : Fin κ.nsorts} {ds : Fin κ.nnestables → FieldSig ι.toIndArity} {b : BlockElim ζ ℓ n ⟨κ, fields⟩} {es : (i : Fin κ.nnestables) → FieldElim ζ ℓ (n + κ.arity i) (ds i)} (each : ∀ i, Shows (es i)) : Shows (.nested (t := t) b es)
/-- What MetaLean reads a field as, with such a choice: no environment is asked for a level. -/
def shown : {n : Nat} → {d : FieldSig ι.toIndArity} → Eliminator ζ ℓ n ι → PosField ζ ℓ n d → FieldElim ζ ℓ n d → Lifting ζ ℓ n
  | _, _, _, .const type level, _ => .const type level
  | _, _, F, .pi type level body, .pi choice => .pi type level (shown (F.subst Subst.wk) body choice)
  | _, _, F, .leaf (t := s) is, .leaf => .ofEliminator F s is
  | _, _, F, .input (i := i) spots, .input => (inputLifting F i).subst (Fin.append Subst.id spots)
  | _, _, F, .nested (t := s) η levels ps args is, .nested b es => .ofEliminator (.ofLiftings η levels ps (fun i => shown (F.subst (Subst.wkN _)) (args i) (es i)) b) s is
  | _, _, F, field, .skip => .const (field.type F.args) .zero
theorem Shows.read {choice : FieldElim ζ ℓ n d} (shows_ : Shows choice) {F : Eliminator ζ ℓ n ι} {field : PosField ζ ℓ n d} : field.interpret E F choice = shown F field choice := by
  induction shows_ with
  | const => cases field; rfl
  | pi _ ih => cases field; exact congrArg (Lifting.pi _ _) ih
  | leaf => cases field; rfl
  | input => cases field; rfl
  | nested _ ih =>
    cases field
    rw [PosField.interpret, shown]
    exact congrArg (fun as => Lifting.ofEliminator (.ofLiftings _ _ _ as _) _ _) (funext fun i => ih i)
theorem shown_subst {σ : Subst ζ ℓ n m} {F : Eliminator ζ ℓ n ι} {field : PosField ζ ℓ n d} {choice : FieldElim ζ ℓ n d} : (shown F field choice).subst σ = shown (F.subst σ) (field.subst σ) (choice.subst σ) := by
  fun_induction shown F field choice generalizing m with
  | case6 _ _ F field other => cases field with
    | const => exact absurd HEq.rfl (other _ _ _ rfl HEq.rfl)
    | _ => simp [shown, PosField.subst, FieldElim.subst]
  | _ => simp_all! [shown]
theorem shown_instL (put_ : Param ℓ → Metalean.Level ℓ') {F : Eliminator ζ ℓ n ι} {field : PosField ζ ℓ n d} {choice : FieldElim ζ ℓ n d} : (shown F field choice){put_} = shown F{put_} field{put_} (choice.instL put_) := by
  fun_induction shown F field choice with
  | case6 _ _ F field other => cases field with
    | const => exact absurd HEq.rfl (other _ _ _ rfl HEq.rfl)
    | _ => simp [PosField.instL, FieldElim.instL, shown, PosField.inst_eq]
  | _ => simp [PosField.instL, FieldElim.instL, shown, PosField.inst_eq, *]
theorem shown_map (within : ζ ≤ ζ') {F : Eliminator ζ ℓ n ι} {field : PosField ζ ℓ n d} {choice : FieldElim ζ ℓ n d} : (shown F field choice).map within = shown (F.map within) (field.map within) (choice.map within) := by
  fun_induction shown F field choice with
  | case6 _ _ F field other => cases field with
    | const => exact absurd HEq.rfl (other _ _ _ rfl HEq.rfl)
    | _ => simp [shown, PosField.map, FieldElim.map]
  | _ => simp [PosField.map, FieldElim.map, shown, *]
/-- What takes the values of an added type apart, with no environment asked: the container's recursor, with what is shown of each opened parameter's argument. -/
def tied (F : Eliminator ζ ℓ n ι) (η : Head ζ (.inductive ⟨κ, fields⟩)) (ls : Fin κ.nlevels → Metalean.Level ℓ) (ps : Subst ζ ℓ κ.nparams n) (args : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)) (b : BlockElim ζ ℓ n ⟨κ, fields⟩) (es : (i : Fin κ.nnestables) → FieldElim ζ ℓ (n + κ.arity i) (ds i)) : Eliminator ζ ℓ n ⟨κ, fields⟩ :=
  .ofLiftings η ls ps (fun i => shown (F.subst (Subst.wkN _)) (args i) (es i)) b
/-- It is the one MetaLean makes, in whatever environment, where the choice for each argument shows something of each value in it. -/
theorem tied_is (each : ∀ i, Shows (es i)) : added E F η ls ps args b es = tied F η ls ps args b es :=
  congrArg (fun as => Eliminator.ofLiftings η ls ps as b) (funext fun i => (each i).read)
theorem tied_subst {σ : Subst ζ ℓ n m} : (tied F η ls ps args b es).subst σ = tied (F.subst σ) η ls (ps.comp σ) (fun i => (args i).subst (σ.liftN _)) (b.subst σ) fun i => (es i).subst (σ.liftN _) := by
  simp only [tied, Eliminator.ofLiftings_subst, shown_subst, Eliminator.wkN_subst]
theorem tied_instL (put_ : Param ℓ → Metalean.Level ℓ') : (tied F η ls ps args b es){put_} = tied F{put_} η ls{put_} ps{put_} (fun i => (args i){put_}) (b.instL put_) fun i => (es i).instL put_ := by
  simp only [tied, Eliminator.ofLiftings_instL, shown_instL]; simp
theorem tied_map (within : ζ ≤ ζ') : (tied F η ls ps args b es).map within = tied (F.map within) (η.map within) ls (ps.map within) (fun i => (args i).map within) (b.map within) fun i => (es i).map within := by
  simp only [tied, Eliminator.ofLiftings_map, shown_map]; simp
#print axioms Eliminates.added
#print axioms Eliminates.computes
#print axioms tied_is
#print axioms tied_subst
#print axioms tied_instL
#print axioms tied_map
end Language.Kernel
