/- The frames of a block with containers in its fields are well said, so such a block stands with the recursors wax gives all its types. What is to be shown of a type is said of the same things in the block it is of there; what is chosen for a field is well said once that is so of each container in it, those of lower rank first; and a container's frame is where the own types' is. -/
import nests_written
namespace Language.Kernel
open Metalean
/-! ### Rows of binders that are the same -/

section
variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
/-- Where the variables of one row are of the types another gives them, the two are the same. -/
theorem rows_same (sane : E ⊢ ok) {m : Nat} {Δ Δ' : Ctx ζ ℓ n m} (good : E[Γ ++ Δ] ⊢ ok) (fits : E[Γ ++ Δ] ⊢ Subst.id ⊣ Γ ++ Δ') : E[Γ] ⊢ Δ ≡ Δ' ctx := by
  induction Δ with
  | nil => cases Δ' with
    | nil => exact .nil
    | snoc Δ' t => exact absurd Δ'.le (by omega)
  | @snoc m Δ A ih => cases Δ' with
    | nil => exact absurd Δ.le (by omega)
    | snoc Δ' A' =>
      have .snoc good_ ⟨u, lies⟩ := good
      have last := (fits (Fin.last _)).var_inv
      have early : E[Γ ++ Δ] ⊢ Subst.id ⊣ Γ ++ Δ' := fun v => by
        have := fits v.castSucc
        refine .strengthen sane good ?_
        have next : (Subst.id v : Expr ζ ℓ m).wk = Subst.id v.castSucc := by simp [Subst.id, Expr.wk, Expr.wkFrom]
        rw [next]; simpa using this
      refine .snoc (ih good_ early) ⟨u, ?_⟩
      have := (show E[(Γ ++ Δ).snoc A] ⊢ A.wk ≡ A'.wk typ by simpa using last.symm).sortEq sane good (lies.wk A)
      exact .strengthen sane good this
/-- So functions of the two that give the same are, however their lengths are written. -/
theorem pi_rows_same (sane : E ⊢ ok) {k k' : Nat} (long : k' = k) {Δ : Ctx ζ ℓ n (n + k)} {Δ' : Ctx ζ ℓ n (n + k')} (good : E[Γ ++ Δ] ⊢ ok) (fits : E[Γ ++ Δ] ⊢ Fin.append (fun v => .var (v.castAdd k)) (fun i : Fin k' => .var ((i.cast long).natAdd n)) ⊣ Γ ++ Δ')
    {T : Expr ζ ℓ (n + k)} {T' : Expr ζ ℓ (n + k')} {u : Metalean.Level ℓ} (same : E[Γ ++ Δ] ⊢ T ≡ T'.subst (Fin.append (fun v => .var (v.castAdd k)) fun i : Fin k' => .var ((i.cast long).natAdd n)) : .sort u) : E[Γ] ⊢ Δ.pi T ≡ Δ'.pi T' typ := by
  subst long
  have vars : Fin.append (fun v : Fin n => (.var (v.castAdd k') : Expr ζ ℓ (n + k'))) (fun i : Fin k' => .var ((i.cast rfl).natAdd n)) = Subst.id := Fin.append_castAdd_natAdd (f := Expr.var)
  rw [vars] at fits same
  rw [Expr.subst_id] at same
  exact .ofDefEq ((rows_same sane good fits).pi same).choose_spec
end
namespace Branching
variable {t : Branching} {ζ : Sigs} {text : t.Text ζ} {η : Realised t ζ} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {s : Fin t.sorts}
/-- What is to be shown of a type is said of the same things in the block it is of there. -/
theorem Contained.Stated.claims_same {c : Contained t ζ s} (right : c.Stated E text η) (index_is : ∀ i, (c.index i).val = i.val) (words : text.Right E) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) :
    E[Γ] ⊢ text.claims levels ps into s (kind η levels) ≡ c.words.claims (c.at_levels levels) (c.given levels ps) into c.sort (kind c.stand (c.at_levels levels)) typ := by
  have long : c.of.indices c.sort = t.indices s := by simpa using Fintype.card_congr c.index
  have tele := (words.indices s).instLevel (Q := fun _ => True) levels fun _ => trivial
  have good_ : E[Γ ++ text.spots levels ps s] ⊢ ok := (tele.substitution params).appendCtxWF good
  have fit : E[Γ ++ text.spots levels ps s] ⊢ Fin.append (fun p => (ps p).wkN (t.indices s)) (fun i => .var (i.natAdd n)) ⊣ (text.all s){levels} := by
    have := SubstEq.liftN tele params
    rwa [liftN_append, ← Ctx.instL_append] at this
  have there := right.spots_fit words fit
  have lead : c.given levels (fun p => (ps p).wkN (t.indices s)) = fun p => (c.given levels ps p).wkN (t.indices s) := by
    rw [show (fun p => (ps p).wkN (t.indices s)) = ps.comp (Subst.wkN (t.indices s)) from funext fun p => wkN_out.symm, ← given_subst]; exact funext fun p => wkN_out
  have at_ : ∀ i, c.spots (fun i : Fin (t.indices s) => (.var (i.natAdd n) : Expr ζ ℓ _)) i = .var ((i.cast long).natAdd n) := fun i => congrArg (fun i => Expr.var (Fin.natAdd n i)) (Fin.ext (index_is i))
  refine pi_rows_same sane long good_ (append_fits.mpr ⟨fun v => ?_, fun i => ?_⟩) ?_ (u := .imax t.level{levels} (.succ into))
  · have := good_.var (v.castAdd (t.indices s))
    rw [Ctx.get_append, Expr.wkN_eq_subst] at this; exact this
  · rw [Text.all, Ctx.instL_append, lead] at there
    have := (append_fits.mp there).2 i
    rw [at_] at this
    rw [show c.words.spots (c.at_levels levels) (c.given levels ps) c.sort = Ctx.substN (c.given levels ps) _ (c.words.indices c.sort){c.at_levels levels} from rfl, Ctx.proj_substN, Expr.subst_subst, Subst.liftN_comp_append]
    refine (congrArg (fun σ => E[_] ⊢ _ : Expr.subst σ _) (congrArg₂ Fin.append (funext fun p => (Expr.wkN_eq_subst _ _)) (funext fun earlier => at_ _))).mp this
  · have same := right.kind_same words fit
    refine .forallEDF ?_ .sortDF .sortDF
    rw [kind_subst]
    have is := (right.kind_is (levels := levels) (ps := fun p => (ps p).wkN (t.indices s)) (is := fun i => .var (i.natAdd n))).trans (congrArg₂ (kind c.stand (c.at_levels levels) · c.sort ·) lead (funext at_))
    refine (congrArg₂ (fun ps is => E[_] ⊢ kind η levels _ s _ ≡ kind c.stand (c.at_levels levels) ps c.sort is : _) (funext fun p => ?_) (funext fun i => ?_)).mp ((congrArg (Defeq E _ _ · _) is).mp same)
    · exact (Expr.wkN_eq_subst _ _).trans (wkN_append (σ := fun v => .var (v.castAdd (t.indices s)))).symm
    · exact (Fin.append_right (fun v : Fin n => (.var (v.castAdd (t.indices s)) : Expr ζ ℓ _)) (fun i : Fin (c.of.indices c.sort) => .var ((i.cast long).natAdd n)) i).symm
namespace Nest
/-! ### The containers in a field -/

variable {nest : Nest t ζ} {rank : Fin nest.count → Nat} {bound : Nat} {asks : Asks t ζ ℓ n}
/-- A field of the own types whose containers are all of those added to the block, at its parameters and of ranks below this one. -/
inductive Of (nest : Nest t ζ) (rank : Fin nest.count → Nat) (levels : Fin t.levels → Metalean.Level ℓ) (bound : Nat) : {n : Nat} → Subst ζ ℓ t.params n → Held t nest.base.opening.arity ζ ℓ n → Prop
  | const {n : Nat} {ps : Subst ζ ℓ t.params n} (type : Expr ζ ℓ n) (level : Metalean.Level ℓ) : Of nest rank levels bound ps ⟨.const type level, .const⟩
  | pi {n : Nat} {ps : Subst ζ ℓ t.params n} (type : Expr ζ ℓ n) (level : Metalean.Level ℓ) {shape : FieldSig nest.base.opening.arity} {field : PosField ζ ℓ (n + 1) shape} {names : Naming t shape} (body : Of nest rank levels bound (ps.comp Subst.wk) ⟨field, names⟩) : Of nest rank levels bound ps ⟨.pi type level field, .pi names⟩
  | leaf {n : Nat} {ps : Subst ζ ℓ t.params n} {s : Fin nest.base.opening.arity.nsorts} (is : Subst ζ ℓ (nest.base.opening.arity.nindices s) n) : Of nest rank levels bound ps ⟨.leaf is, .leaf⟩
  | input {n : Nat} {ps : Subst ζ ℓ t.params n} {i : Fin nest.base.opening.arity.nnestables} (spots : Subst ζ ℓ (nest.base.opening.arity.arity i) n) : Of nest rank levels bound ps ⟨.input spots, .input⟩
  | added {n : Nat} {ps : Subst ζ ℓ t.params n} {held : Held t nest.base.opening.arity ζ ℓ n} (b : Fin nest.count) (s : Fin (nest.added b).of.sorts) (is : Subst ζ ℓ (t.indices ((nest.added b).sort s)) n) (below : rank b < bound) (arguments : ∀ i, Of nest rank levels bound ps ⟨nest.given b le_rfl levels ps i, nest.arguments b i⟩) (same : held = Place.whole (.added b s) levels ps is) : Of nest rank levels bound ps held
theorem Of.less {smaller : Nat} {held : Held t nest.base.opening.arity ζ ℓ n} (of_ : nest.Of rank levels smaller ps held) (less : smaller ≤ bound) : nest.Of rank levels bound ps held := by
  induction of_ with
  | const type level => exact .const type level
  | pi type level _ ih => exact .pi type level ih
  | leaf is => exact .leaf is
  | input spots => exact .input spots
  | added b s is below _ same ih => exact .added b s is (by omega) ih same
/-- What takes values apart reads each container in a field as the frame of the type it is of the block. -/
inductive Reads (nest : Nest t ζ) (rank : Fin nest.count → Nat) (levels : Fin t.levels → Metalean.Level ℓ) (bound : Nat) : {n : Nat} → Subst ζ ℓ t.params n → Asks t ζ ℓ n → {ι : IndSig} → Eliminator ζ ℓ n ι → {d : FieldSig ι.toIndArity} → PosField ζ ℓ n d → Naming t d → Prop
  | const {n : Nat} {ps : Subst ζ ℓ t.params n} {asks : Asks t ζ ℓ n} {ι : IndSig} {F : Eliminator ζ ℓ n ι} (type : Expr ζ ℓ n) (level : Metalean.Level ℓ) : Reads nest rank levels bound ps asks F (.const type level) .const
  | pi {n : Nat} {ps : Subst ζ ℓ t.params n} {asks : Asks t ζ ℓ n} {ι : IndSig} {F : Eliminator ζ ℓ n ι} (type : Expr ζ ℓ n) (level : Metalean.Level ℓ) {d : FieldSig ι.toIndArity} {field : PosField ζ ℓ (n + 1) d} {names : Naming t d} (body : Reads nest rank levels bound (ps.comp Subst.wk) (asks.subst Subst.wk) (F.subst Subst.wk) field names) : Reads nest rank levels bound ps asks F (.pi type level field) (.pi names)
  | leaf {n : Nat} {ps : Subst ζ ℓ t.params n} {asks : Asks t ζ ℓ n} {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} (is : Subst ζ ℓ (ι.nindices s) n) : Reads nest rank levels bound ps asks F (.leaf is) .leaf
  | input {n : Nat} {ps : Subst ζ ℓ t.params n} {asks : Asks t ζ ℓ n} {ι : IndSig} {F : Eliminator ζ ℓ n ι} {i : Fin ι.nnestables} (spots : Subst ζ ℓ (ι.arity i) n) : Reads nest rank levels bound ps asks F (.input spots) .input
  | added {n : Nat} {ps : Subst ζ ℓ t.params n} {asks : Asks t ζ ℓ n} {ι : IndSig} {F : Eliminator ζ ℓ n ι} (b : Fin nest.count) (s : Fin (nest.added b).of.sorts) (is : Subst ζ ℓ ((nest.added b).of.indices s) n) (below : rank b < bound)
      {ds : Fin (nest.added b).opening.opened → FieldSig ι.toIndArity} {args : ∀ i, PosField ζ ℓ n (ds i)} {names : ∀ i, Naming t (ds i)} (arguments : ∀ i, Reads nest rank levels bound ps asks F (args i) (names i))
      (same : (nest.added b).framed le_rfl levels ps (fun i => shown F (args i) ((names i).choice asks)) asks = nest.added_frame b le_rfl levels ps asks) :
      Reads nest rank levels bound ps asks F (.nested (fields := (nest.added b).opening.sig.fields) (t := s) (nest.added b).head ((nest.added b).at_levels levels) ((nest.added b).kept le_rfl levels ps) args is) (.nested (nest.added b).sort (fun s => ((nest.added b).case s).symm) (nest.added b).inner names)
/-- What a container's values are taken apart with, where its arguments stand. -/
theorem added_frame_here {b : Fin nest.count} : nest.added_frame b le_rfl levels ps asks = (nest.added b).framed le_rfl levels ps (fun i => Held.read (ι := nest.base.opening.sig) ⟨nest.given b le_rfl levels ps i, nest.arguments b i⟩ (nest.base.own_frame le_rfl levels ps asks) asks) asks :=
  congrArg (fun said => (nest.added b).framed le_rfl levels _ said _) (funext fun i => congrArg₂ (fun (F : Eliminator ζ ℓ _ nest.base.opening.sig) asks => shown F (nest.given b le_rfl levels _ i) ((nest.arguments b i).choice asks)) (Eliminator.subst_id _) Asks.subst_id)
/-- The own types' frame does. -/
theorem Of.reads {held : Held t nest.base.opening.arity ζ ℓ n} (of_ : nest.Of rank levels bound ps held) : nest.Reads rank levels bound ps asks (ι := nest.base.opening.sig) (nest.base.own_frame le_rfl levels ps asks) held.field held.names := by
  induction of_ with
  | const type level => exact .const type level
  | pi type level _ ih => exact .pi type level (own_frame_subst ▸ ih)
  | leaf is => exact .leaf (ι := nest.base.opening.sig) is
  | input spots => exact .input (ι := nest.base.opening.sig) spots
  | added b s is below _ same ih =>
    subst same
    refine .added b s _ below (fun i => ih i) ?_
    rw [added_frame_here]; rfl
/-- Two containers in a field are the same where all that is said of them is. -/
theorem _root_.Language.Kernel.Branching.Held.nested_inj {α κ : IndArity} {fields : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → Fin (κ.ctors s c).nposFields → FieldSig κ} {s : Fin κ.nsorts} {ds ds' : Fin κ.nnestables → FieldSig α} {η η' : Head ζ (.inductive ⟨κ, fields⟩)} {ls ls' : Fin κ.nlevels → Metalean.Level ℓ} {qs qs' : Subst ζ ℓ κ.nparams n} {is is' : Subst ζ ℓ (κ.nindices s) n}
    {args : ∀ i, PosField ζ ℓ (n + κ.arity i) (ds i)} {args' : ∀ i, PosField ζ ℓ (n + κ.arity i) (ds' i)} {sort sort' : Fin κ.nsorts → Fin t.sorts} {case : ∀ s, Fin (κ.nctors s) → Fin (t.cases (sort s))} {case' : ∀ s, Fin (κ.nctors s) → Fin (t.cases (sort' s))} {inner inner' : ∀ s c j, Naming t (fields s c j)} {names : ∀ i, Naming t (ds i)} {names' : ∀ i, Naming t (ds' i)}
    (same : (⟨.nested η ls qs args is, .nested sort case inner names⟩ : Held t α ζ ℓ n) = ⟨.nested η' ls' qs' args' is', .nested sort' case' inner' names'⟩) :
    η = η' ∧ ls = ls' ∧ qs = qs' ∧ is = is' ∧ sort = sort' ∧ HEq case case' ∧ inner = inner' ∧ ∀ i, (⟨args i, names i⟩ : Held t α ζ ℓ (n + κ.arity i)) = ⟨args' i, names' i⟩ := by
  injection same with shape field names
  injection shape with _ _ _ _ shapes
  subst shapes
  have field := eq_of_heq field
  have names := eq_of_heq names
  simp only [PosField.nested.injEq, Naming.nested.injEq] at field names
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := field
  obtain ⟨rfl, case, rfl, rfl⟩ := names
  exact ⟨rfl, rfl, rfl, rfl, rfl, case, rfl, fun _ => rfl⟩
/-- And so does what takes a container apart, of a field that is such a one of the own types once the arguments are put in. -/
theorem Of.reads_put {κ : IndArity} {fields : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → Fin (κ.ctors s c).nposFields → FieldSig κ} {ds : Fin κ.nnestables → FieldSig nest.base.opening.arity} {η : Head ζ (.inductive ⟨κ, fields⟩)} {ls : Fin κ.nlevels → Metalean.Level ℓ}
    {sort : Fin κ.nsorts → Fin t.sorts} {case : ∀ s, Fin (κ.nctors s) → Fin (t.cases (sort s))} {inner : ∀ s c j, Naming t (fields s c j)} {arguments : ∀ i, Naming t (ds i)} {d : FieldSig κ} (names : Naming t d) : ∀ {n : Nat} {ps : Subst ζ ℓ t.params n} {asks : Asks t ζ ℓ n} {qs : Subst ζ ℓ κ.nparams n} {args : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)} {field : PosField ζ ℓ n d},
    nest.Of rank levels bound ps ⟨field_put η ls qs args field, names.put sort case inner arguments⟩ →
      nest.Reads rank levels bound ps asks (tied (ι := nest.base.opening.sig) (nest.base.own_frame le_rfl levels ps asks) η ls qs args (Naming.block sort case inner asks) fun i => (arguments i).choice (asks.subst (Subst.wkN _))) field names := by
  induction names with
  | const => intro _ _ _ _ _ field _; cases field; exact .const _ _
  | pi body ih =>
    intro _ ps asks qs args field of_
    cases field with
    | pi type level field =>
      cases of_ with
      | pi _ _ of_ =>
        refine .pi type level ?_
        rw [tied_subst, own_frame_subst, Naming.block_subst]
        simp only [Naming.choice_subst, Asks.wkN_subst]
        exact ih of_
      | added _ _ _ _ _ same => cases congrArg Held.shape same
  | leaf => intro _ _ _ _ _ field _; cases field; exact .leaf (ι := ⟨_, _⟩) _
  | input => intro _ _ _ _ _ field _; cases field; exact .input (ι := ⟨_, _⟩) _
  | nested sort' case' inner' names _ ih =>
    intro _ ps asks qs args field of_
    cases field with
    | nested η' ls' qs' args' is =>
      cases of_ with
      | added c s js below arguments' same =>
        injection congrArg Held.shape same with _ arity fields sort_ _
        subst arity
        cases eq_of_heq fields; cases eq_of_heq sort_
        obtain ⟨rfl, rfl, rfl, rfl, rfl, case_, rfl, each⟩ := Held.nested_inj same
        cases eq_of_heq case_
        have still : ∀ i, (⟨field_put η ls qs args (args' i), (names i).put sort case inner arguments⟩ : Held t nest.base.opening.arity ζ ℓ _) = ⟨nest.given c le_rfl levels ps i, nest.arguments c i⟩ := fun i => by
          refine Eq.trans ?_ (each i)
          have here : (fun j => (args j).subst ((Subst.wkN 0 : Subst ζ ℓ _ _).liftN _)) = args := funext fun j => (congrArg (PosField.subst · (args j)) (Subst.liftN_id _)).trans (PosField.subst_id _)
          exact (congrArg₂ (fun qs args => (⟨field_put η ls qs args (args' i), (names i).put sort case inner arguments⟩ : Held t nest.base.opening.arity ζ ℓ _)) (Subst.comp_id qs) here).symm
        refine .added c s _ below (fun i => ih i ((congrArg (nest.Of rank levels bound ps) (still i)).mpr (arguments' i))) ?_
        rw [added_frame_here]
        refine congrArg (fun said => (nest.added c).framed le_rfl levels _ said _) (funext fun i => ?_)
        exact (shown_put (names i)).trans (congrArg (fun held : Held t nest.base.opening.arity ζ ℓ _ => held.read (ι := nest.base.opening.sig) (nest.base.own_frame le_rfl levels ps asks) asks) (still i))
/-- What is chosen for each field that holds values of the types is well said. -/
abbrev Chosen (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) {ι : IndSig} (F : Eliminator ζ ℓ n ι) : Prop := ∀ s c j, E[Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params] ⊢ [F.subst (Subst.wkN _); F.args.posField E s c j] F.choices s c j ≡ [F.subst (Subst.wkN _); F.args.posField E s c j] F.choices s c j
/-- At the types of the containers of ranks below this one what is to be shown and what shows it is what MetaLean asks for, and so is what is chosen for their fields. -/
structure Below (nest : Nest t ζ) (rank : Fin nest.count → Nat) (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (asks : Asks t ζ ℓ n) (bound : Nat) : Prop where
  allowed : ∀ b, rank b < bound → (E.get (nest.added b).head).block.RecAllowed E asks.into
  motive : ∀ b, rank b < bound → ∀ s, E[Γ] ⊢ (nest.added_frame b le_rfl levels ps asks).motive s : (nest.added_frame b le_rfl levels ps asks).motiveType s E
  minor : ∀ b, rank b < bound → ∀ s c, E[Γ] ⊢ (nest.added_frame b le_rfl levels ps asks).minor s c : (nest.added_frame b le_rfl levels ps asks).caseFnType E s c
  choices : ∀ b, rank b < bound → Chosen E Γ (nest.added_frame b le_rfl levels ps asks)
theorem Below.wkN (below : nest.Below rank E Γ levels ps asks bound) {k : Nat} {Δ : Ctx ζ ℓ n (n + k)} : nest.Below rank E (Γ ++ Δ) levels (ps.comp (Subst.wkN k)) (asks.subst (Subst.wkN k)) bound where
  allowed := below.allowed
  motive b less := added_frame_subst (nest := nest) ▸ Defeq.motives_wkN (Θ := Δ) (below.motive b less)
  minor b less := added_frame_subst (nest := nest) ▸ Defeq.minors_wkN (Θ := Δ) (below.minor b less)
  choices b less := added_frame_subst (nest := nest) ▸ ChoiceEq.choices_wkN (Θ := Δ) (below.choices b less)
theorem Below.less {smaller : Nat} (below : nest.Below rank E Γ levels ps asks bound) (less : smaller ≤ bound) : nest.Below rank E Γ levels ps asks smaller where
  allowed b is := below.allowed b (by omega)
  motive b is := below.motive b (by omega)
  minor b is := below.minor b (by omega)
  choices b is := below.choices b (by omega)
/-- So what is chosen for a field with such containers is well said. -/
theorem Reads.chosen (at_ : ∀ b, (E.get (nest.added b).head).block = (nest.added b).said.block) {ι : IndSig} {F : Eliminator ζ ℓ n ι} {d : FieldSig ι.toIndArity} {field : PosField ζ ℓ n d} {names : Naming t d} (reads : nest.Reads rank levels bound ps asks F field names) (below : nest.Below rank E Γ levels ps asks bound) :
    E[Γ] ⊢ [F; field] names.choice asks ≡ [F; field] names.choice asks := by
  induction reads with
  | const => exact .skip
  | pi type level _ ih => exact .pi (ih (below.wkN (Δ := .snoc .nil type)))
  | leaf => exact .leaf
  | input => exact .input
  | @added n ps asks ι F b s is less ds args names arguments same ih =>
    have first : ∀ i, ((args i).interpret E (F.subst (Subst.wkN 0)) ((names i).choice (asks.subst (Subst.wkN 0)))) = shown F (args i) ((names i).choice asks) := fun i => by
      rw [((names i).shows ι.fields).read]; exact congrArg₂ (fun (F : Eliminator ζ ℓ _ ι) asks => shown F (args i) ((names i).choice asks)) (F.subst_id : F.subst (Subst.wkN 0) = F) (Asks.subst_id : asks.subst (Subst.wkN 0) = asks)
    have whole : Eliminator.ofLiftings (nest.added b).head ((nest.added b).at_levels levels) ((nest.added b).kept le_rfl levels ps) (fun i => (args i).interpret E (F.subst (Subst.wkN 0)) ((names i).choice (asks.subst (Subst.wkN 0)))) ((nest.added b).elim asks) = nest.added_frame b le_rfl levels ps asks := by
      rw [← same, Block.framed_here, funext first]
    refine .nested (fun i => ?_) (below.allowed b less) (fun s => ?_) (fun s c => ?_) (fun s c j => ?_)
    · rw [at_ b]
      have := ih i below
      refine (congrArg₂ (fun (F : Eliminator ζ ℓ n ι) asks => E[Γ] ⊢ [F; args i] (names i).choice asks ≡ [F; args i] (names i).choice asks) (F.subst_id : F.subst (Subst.wkN 0) = F) (Asks.subst_id : asks.subst (Subst.wkN 0) = asks)).mpr this
    · exact (congrArg (fun G => E[Γ] ⊢ (nest.added_frame b le_rfl levels ps asks).motive s : Eliminator.motiveType G s E) whole).mpr (below.motive b less s)
    · exact (congrArg (fun G => E[Γ] ⊢ (nest.added_frame b le_rfl levels ps asks).minor s c : Eliminator.caseFnType E G s c) whole).mpr (below.minor b less s c)
    · intro G G'
      have := below.choices b less s c j
      rw [← whole] at this
      exact this
/-! ### Each frame -/

theorem _root_.Language.Kernel.Branching.Block.named_choice {block : Block t ζ} {case : block.of.Case} (one : block.opening.Positive case) : (block.named one).choice asks = choosing block.opening (fun value => (block.names case value).choice asks) one := by
  cases one with
  | inl => rfl
  | inr own => exact Naming.after_choice
/-- What is chosen for each field is well said where it is for those of other types. -/
theorem _root_.Language.Kernel.Branching.Block.chosen {block : Block t ζ} (at_ : (E.get block.head).block = block.said.block) {said : Fin block.opening.opened → Lifting ζ ℓ n} (F : Eliminator ζ ℓ n block.opening.sig) (is : F = block.framed le_rfl levels ps said asks)
    (each : ∀ (case : block.of.Case) value, E[Γ ++ (block.said.block.ctors case.1 case.2).ordinaryFieldTele (block.at_levels levels) (block.kept le_rfl levels ps)] ⊢
      [F.subst (Subst.wkN _); ((block.said.given case value){block.at_levels levels}).subst (Fin.append (block.kept le_rfl levels (ps.comp (Subst.wkN _))) fun f => .var (f.natAdd n))] (block.names case value).choice (asks.subst (Subst.wkN _)) ≡
      [F.subst (Subst.wkN _); ((block.said.given case value){block.at_levels levels}).subst (Fin.append (block.kept le_rfl levels (ps.comp (Subst.wkN _))) fun f => .var (f.natAdd n))] (block.names case value).choice (asks.subst (Subst.wkN _))) : Nest.Chosen E Γ F := fun s c j => by
  rw [Block.framed_here] at is
  have head_ : (E.get F.args.head).block = block.said.block := by rw [is]; exact at_
  subst is
  rw [IndArgs.posField]
  change E[Γ ++ ((E.get block.head).block.ctors s c).ordinaryFieldTele (block.at_levels levels) (block.kept le_rfl levels ps)] ⊢ [_; (((E.get block.head).block.ctors s c).positive j){block.at_levels levels}.subst ((block.kept le_rfl levels ps).liftN _)] (block.named (case := ⟨s, c⟩) (block.opening.positive j)).choice _ ≡ [_; (((E.get block.head).block.ctors s c).positive j){block.at_levels levels}.subst ((block.kept le_rfl levels ps).liftN _)] (block.named (case := ⟨s, c⟩) (block.opening.positive j)).choice _
  rw [at_, Block.named_choice]
  refine choosing_same block.said (case := ⟨s, c⟩) (σ := (block.kept le_rfl levels ps).liftN _) (fun value => ?_) (block.opening.positive j)
  have := each ⟨s, c⟩ value
  rw [← Block.kept_subst, show Subst.comp (block.kept le_rfl levels ps) (Subst.wkN (block.opening.keeps ⟨s, c⟩)) = fun p => (block.kept le_rfl levels ps p).wkN _ from funext fun p => wkN_out, ← liftN_append] at this
  exact this
theorem motiveType_same {ι : IndSig} {F G : Eliminator ζ ℓ n ι} (args : F.args = G.args) (level : F.level = G.level) {s : Fin ι.nsorts} : F.motiveType s E = G.motiveType s E := by
  rw [Eliminator.motiveType, Eliminator.motiveType, args, level]
/-- In which order the frames are said: those of containers by their ranks, and the own types' last. -/
def Place.order (rank : Fin nest.count → Nat) (top : Nat) : {s : Fin t.sorts} → nest.Place s → Nat
  | _, .own _ => top
  | _, .added b _ => rank b
/-- What the block and its containers are to be, so that the frames are well said: each type is written as the other block's at the arguments; the containers' arguments are well said as fields of the own types, and so are the containers' levels and parameters over the own types'; and every container in a field of the own types, in an argument or in a field of a container is one of those added, of a rank below that whose field it is. -/
structure Typed (nest : Nest t ζ) (places : ∀ s, nest.Place s) (rank : Fin nest.count → Nat) (top : Nat) (E : Env ζ) (text : t.Text ζ) : Prop extends nest.Stated places E text where
  only : ∀ {s} (at_ : nest.Place s), at_ = places s
  written : ∀ s, (places s).part.Written E text
  words : text.Right E
  base_params : E[nest.base.words.params] ⊢ ok
  base_args : E[text.params] ⊢ nest.base.args ⊣ nest.base.words.params{nest.base.levels}
  below_top : ∀ b, rank b < top
  base_of {ℓ n : Nat} (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : nest.base.of.Case) (value : Fin (nest.base.opening.gives case)) (fs : Subst ζ ℓ (nest.base.opening.keeps case) n) :
    nest.Of rank levels top ps ⟨((nest.base.said.given case value){nest.base.at_levels levels}).subst (Fin.append (nest.base.kept le_rfl levels ps) fs), nest.base.names case value⟩
  added_of {ℓ n : Nat} (b : Fin nest.count) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : (nest.added b).of.Case) (value : Fin ((nest.added b).opening.gives case)) (fs : Subst ζ ℓ ((nest.added b).opening.keeps case) n) :
    nest.Of rank levels (rank b) ps ⟨field_put (fields := (nest.added b).opening.sig.fields) (nest.added b).head ((nest.added b).at_levels levels) ((nest.added b).kept le_rfl levels ps) (nest.given b le_rfl levels ps) (((((nest.added b).said.given case value)){(nest.added b).at_levels levels}).subst (Fin.append ((nest.added b).kept le_rfl levels ps) fs)),
      ((nest.added b).names case value).put (nest.added b).sort (fun s => ((nest.added b).case s).symm) (nest.added b).inner (nest.arguments b)⟩
  given_of {ℓ n : Nat} (b : Fin nest.count) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (i : Fin (nest.added b).opening.opened) : nest.Of rank levels (rank b) ps ⟨nest.given b le_rfl levels ps i, nest.arguments b i⟩
  given_right (b : Fin nest.count) : ∃ (us : Fin (nest.added b).of.levels → Metalean.Level nest.base.of.levels) (qs : Subst ζ nest.base.of.levels (nest.added b).opening.kept nest.base.of.params),
    (∀ p, (us p){nest.base.levels} = (nest.added b).levels p) ∧ (∀ p, ((qs p){nest.base.levels}).subst nest.base.args = (nest.added b).args ((nest.added b).opening.param p)) ∧ (∀ p, E[nest.base.words.params] ⊢ qs p : (nest.added b).said.block.paramType us qs p) ∧
      (∀ i, PosFieldWF E nest.base.said.block nest.base.words.params (fun p => .var (nest.base.opening.param p)) (nest.fields b i)) ∧ ∀ i, (nest.fields b i).level E nest.base.said.block Metalean.Level.param = ((nest.added b).opening.low i){us}
  base_allowed {ℓ : Nat} {into : Metalean.Level ℓ} : text.Opens into → nest.base.said.block.RecAllowed E into
  added_allowed (b : Fin nest.count) {ℓ : Nat} {into : Metalean.Level ℓ} : text.Opens into → (nest.added b).said.block.RecAllowed E into
namespace Typed
variable {places : ∀ s, nest.Place s} {top : Nat} (typed : nest.Typed places rank top E text) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels})
include typed sane good params
/-- What is to be shown of each type is of the type MetaLean asks of its frame. -/
theorem motive (what : ∀ s, E[Γ] ⊢ asks.motive s : text.claims levels ps asks.into s (kind (nest.frames places).stand levels)) {s : Fin t.sorts} (at_ : nest.Place s) : E[Γ] ⊢ asks.motive s : (at_.frame le_rfl levels ps asks).motiveType at_.part.contained.sort E := by
  have right := typed.only at_ ▸ typed.toStated.right typed.written typed.words sane s
  have here := typed.toStated.at_ at_
  have same := right.toStated.claims_same (into := asks.into) at_.part.seats.index_is typed.words sane good params
  have args_ : (at_.frame le_rfl levels ps asks).args = Branching.args at_.part.head (at_.part.contained.at_levels levels) (at_.part.contained.given levels ps) := by
    rw [typed.only at_]; exact typed.toStated.says.args s
  have stands : at_.part.contained.stand = itself at_.part.opening at_.part.contained.words at_.part.head := by cases at_ <;> rfl
  have level : (at_.frame le_rfl levels ps asks).level = asks.into := by cases at_ <;> rfl
  rw [motiveType_same (G := elimination at_.part.head (at_.part.contained.at_levels levels) (at_.part.contained.given levels ps) asks.into (fun _ => .prop) fun _ => .prop) args_ level, motive_is at_.part.said here, ← stands]
  exact same.conv (what s)
omit sane good params in
theorem added_chosen (b : Fin nest.count) (below : nest.Below rank E Γ levels ps asks (rank b)) : Chosen E Γ (nest.added_frame b le_rfl levels ps asks) := Block.chosen (block := nest.added b) (Γ := Γ) (typed.added_at b).block (nest.added_frame b le_rfl levels ps asks) rfl fun case value => by
  have reads := (typed.added_of b levels (ps.comp (Subst.wkN _)) case value fun f => .var (f.natAdd n)).reads_put (asks := asks.subst (Subst.wkN _))
  have := reads.chosen (fun b => (typed.added_at b).block) (below.wkN (Δ := ((nest.added b).said.block.ctors case.1 case.2).ordinaryFieldTele ((nest.added b).at_levels levels) ((nest.added b).kept le_rfl levels ps)))
  have here : (nest.added_frame b le_rfl levels ps asks).subst (Subst.wkN ((nest.added b).opening.keeps case)) = tied (nest.base.own_frame le_rfl levels (ps.comp (Subst.wkN _)) (asks.subst (Subst.wkN _))) (nest.added b).head ((nest.added b).at_levels levels) ((nest.added b).kept le_rfl levels (ps.comp (Subst.wkN _))) (nest.given b le_rfl levels (ps.comp (Subst.wkN _))) ((nest.added b).elim (asks.subst (Subst.wkN _))) fun i => (nest.arguments b i).choice ((asks.subst (Subst.wkN _)).subst (Subst.wkN _)) := by
    rw [added_frame_subst, added_frame, Head.map_refl]
  rw [here]; exact this
omit sane good params in
theorem base_chosen (below : nest.Below rank E Γ levels ps asks top) : Chosen E Γ (nest.base.own_frame le_rfl levels ps asks) := Block.chosen (block := nest.base) (Γ := Γ) typed.base_at.block (nest.base.own_frame le_rfl levels ps asks) rfl fun case value => by
  have reads := (typed.base_of levels (ps.comp (Subst.wkN _)) case value fun f => .var (f.natAdd n)).reads (asks := asks.subst (Subst.wkN _))
  have := reads.chosen (fun b => (typed.added_at b).block) (below.wkN (Δ := (nest.base.said.block.ctors case.1 case.2).ordinaryFieldTele (nest.base.at_levels levels) (nest.base.kept le_rfl levels ps)))
  rw [own_frame_subst]; exact this
/-- What is well said of the containers of ranks below one, once the premises at their types are. -/
theorem below (opens : text.Opens asks.into) (what : ∀ s, E[Γ] ⊢ asks.motive s : text.claims levels ps asks.into s (kind (nest.frames places).stand levels)) (bound : Nat)
    (minors : ∀ b, rank b < bound → ∀ s c, E[Γ] ⊢ (nest.added_frame b le_rfl levels ps asks).minor s c : (nest.added_frame b le_rfl levels ps asks).caseFnType E s c) : nest.Below rank E Γ levels ps asks bound := by
  induction bound using Nat.strong_induction_on with
  | ind bound ih =>
    exact {
      allowed := fun b _ => (congrArg (·.RecAllowed E asks.into) (typed.added_at b).block).mpr (typed.added_allowed b opens)
      motive := fun b _ s => typed.motive sane good params what (.added b s)
      minor := minors
      choices := fun b less => typed.added_chosen b (ih (rank b) less fun b' less' => minors b' (by omega)) }
omit sane good in
theorem base_fits : E[Γ] ⊢ nest.base.given le_rfl levels ps ⊣ nest.base.words.params{nest.base.at_levels levels} := by
  have := SubstEq.comp (Γ₁ := (nest.base.words.params{nest.base.levels}){levels}) (params_right (levels := levels) typed.words) (typed.base_args.instLevel levels) params
  rw [Ctx.instL_instL] at this
  rw [show nest.base.given le_rfl levels ps = Subst.comp nest.base.args{levels} ps from funext fun p => by rw [Block.given, Expr.map_refl]; rfl]; exact this
/-- What the own types' frame is to show is well said. -/
theorem base_aimed (what : ∀ s, E[Γ] ⊢ asks.motive s : text.claims levels ps asks.into s (kind (nest.frames places).stand levels)) : Aimed E Γ (nest.base.own_frame le_rfl levels ps asks) := by
  have fits := typed.base_fits params
  have here : nest.base.own_frame le_rfl levels ps asks = .ofLiftings nest.base.head _ _ _ _ := Block.framed_here
  refine ⟨?_, ?_, fun s => typed.motive sane good params what (.own s)⟩
  · rw [own_args]; exact (args_same nest.base.said typed.base_at fits).params
  · rw [here]
    exact predicates_same (into := asks.into) (motive := fun _ => .prop) (minors := fun _ => .prop) nest.base.said typed.base_at fits good
/-- And so is what a container's frame is to show, once that is well said of those of lower rank; and what shows it of each argument where the own types' frame is well said. -/
theorem added_aimed (what : ∀ s, E[Γ] ⊢ asks.motive s : text.claims levels ps asks.into s (kind (nest.frames places).stand levels)) (b : Fin nest.count) (below : nest.Below rank E Γ levels ps asks (rank b)) :
    Aimed E Γ (nest.added_frame b le_rfl levels ps asks) ∧ (Eliminates E Γ (nest.base.own_frame le_rfl levels ps asks) → ∀ i, E[(Γ ++ (E.get (nest.added_frame b le_rfl levels ps asks).args.head).block.inputTele (nest.added_frame b le_rfl levels ps asks).args.levels (nest.added_frame b le_rfl levels ps asks).args.params i).snoc ((nest.added_frame b le_rfl levels ps asks).args.inputs i)] ⊢ (nest.added_frame b le_rfl levels ps asks).sections i : (nest.added_frame b le_rfl levels ps asks).predicates i) := by
  obtain ⟨us, qs, levels_, params_, well, fields, ranks⟩ := typed.given_right b
  have own : (nest.base.own_frame le_rfl levels ps asks).args = Branching.args nest.base.head (nest.base.at_levels levels) (nest.base.given le_rfl levels ps) := own_args
  have us_ : (fun p => (us p){nest.base.at_levels levels}) = (nest.added b).at_levels levels := funext fun p => by
    rw [Block.at_levels, ← levels_, Metalean.Level.inst_inst]; rfl
  have qs_ : Subst.comp (fun p => (qs p){nest.base.at_levels levels}) (nest.base.given le_rfl levels ps) = (nest.added b).kept le_rfl levels ps := funext fun p => by
    rw [Block.kept, Block.given, Expr.map_refl, ← params_, Expr.instL_subst, Expr.instL_instL, Expr.subst_subst, Subst.comp]
    exact congrArg (Expr.subst · _) (funext fun p => by rw [Block.given, Expr.map_refl]; rfl)
  have at_ := (typed.added_at b).block
  have base_at := typed.base_at.block
  have aimed := typed.base_aimed sane good params what
  have read := aimed.added_inputs (Δ := nest.base.words.params) (ps' := fun p => .var (nest.base.opening.param p)) (σ := nest.base.given le_rfl levels ps) (η := (nest.added b).head) (us := us) (qs := qs) (args' := nest.fields b) (b := (nest.added b).elim asks) (es := fun i => (nest.arguments b i).choice (asks.subst (Subst.wkN 0))) sane good typed.base_params
    (by rw [own]; rfl) (by rw [own]; exact typed.base_fits params) (by rw [at_]; exact well) (by rw [at_, own]; change ∀ i, PosFieldWF E (E.get nest.base.head).block _ _ _; rw [base_at]; exact fields) (by rw [at_, own]; change ∀ i, (nest.fields b i).level E (E.get nest.base.head).block _ = _; rw [base_at]; exact ranks) (fun i => by
      rw [at_]
      have chosen := ((typed.given_of b levels ps i).reads (asks := asks)).chosen (fun b => (typed.added_at b).block) below
      have field : ((nest.fields b i){nest.base.at_levels levels}).subst ((nest.base.given le_rfl levels ps).liftN 0) = nest.given b le_rfl levels ps i := by rw [Nest.given, PosField.map_refl]; rfl
      change E[Γ] ⊢ [(nest.base.own_frame le_rfl levels ps asks).subst (Subst.wkN 0); ((nest.fields b i){nest.base.at_levels levels}).subst ((nest.base.given le_rfl levels ps).liftN 0)] _ ≡ [(nest.base.own_frame le_rfl levels ps asks).subst (Subst.wkN 0); ((nest.fields b i){nest.base.at_levels levels}).subst ((nest.base.given le_rfl levels ps).liftN 0)] _
      rw [field]
      exact (congrArg₂ (fun (F : Eliminator ζ ℓ n nest.base.opening.sig) asks => E[Γ] ⊢ [F; nest.given b le_rfl levels ps i] (nest.arguments b i).choice asks ≡ [F; nest.given b le_rfl levels ps i] (nest.arguments b i).choice asks) (Eliminator.subst_id _ : _ = nest.base.own_frame le_rfl levels ps asks) (Asks.subst_id : asks.subst (Subst.wkN 0) = asks)).mpr chosen)
  have field : (fun i => ((nest.fields b i){nest.base.at_levels levels}).subst ((nest.base.given le_rfl levels ps).liftN 0)) = nest.given b le_rfl levels ps := funext fun i => by rw [Nest.given, PosField.map_refl]; rfl
  have here : Kernel.added E (nest.base.own_frame le_rfl levels ps asks) (nest.added b).head (fun p => (us p){nest.base.at_levels levels}) (Subst.comp (fun p => (qs p){nest.base.at_levels levels}) (nest.base.given le_rfl levels ps)) (fun i => ((nest.fields b i){nest.base.at_levels levels}).subst ((nest.base.given le_rfl levels ps).liftN 0)) ((nest.added b).elim asks) (fun i => (nest.arguments b i).choice (asks.subst (Subst.wkN 0))) = nest.added_frame b le_rfl levels ps asks := by
    rw [tied_is (ι := nest.base.opening.sig) fun i => (nest.arguments b i).shows nest.base.opening.sig.fields, us_, qs_, field, added_frame, Head.map_refl]
  let Fits (G : Eliminator ζ ℓ n (nest.added b).opening.sig) : Prop := (∀ p, E[Γ] ⊢ G.args.params p : (E.get G.args.head).block.paramType G.args.levels G.args.params p) ∧ ∀ i,
    PredicateEq E (Γ ++ (E.get G.args.head).block.inputTele G.args.levels G.args.params i) ((E.get G.args.head).block.inputLevels i){G.args.levels} (inputLifting G i) (inputLifting G i) ∧
      (Eliminates E Γ (nest.base.own_frame le_rfl levels ps asks) → E[(Γ ++ (E.get G.args.head).block.inputTele G.args.levels G.args.params i).snoc (G.args.inputs i)] ⊢ G.sections i : G.predicates i)
  have fits : Fits (Kernel.added E (nest.base.own_frame le_rfl levels ps asks) (nest.added b).head (fun p => (us p){nest.base.at_levels levels}) (Subst.comp (fun p => (qs p){nest.base.at_levels levels}) (nest.base.given le_rfl levels ps)) (fun i => ((nest.fields b i){nest.base.at_levels levels}).subst ((nest.base.given le_rfl levels ps).liftN 0)) ((nest.added b).elim asks) (fun i => (nest.arguments b i).choice (asks.subst (Subst.wkN 0)))) := read
  rw [here] at fits
  exact ⟨⟨fits.1, fun i => (fits.2 i).1, fun s => typed.motive sane good params what (.added b s)⟩, fun right i => (fits.2 i).2 right⟩
omit sane good params in
/-- A premise that is as wax's frame at a type asks is as each frame at that type does. -/
theorem minors {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {premises : t.Case → Expr ζ ℓ n} {s : Fin t.sorts} (at_ : nest.Place s) (shown : ∀ one, (nest.frames places).Shown E Γ levels ps into motive premises ⟨s, one⟩) (c) :
    E[Γ] ⊢ (at_.frame le_rfl levels ps ⟨into, motive, premises⟩).minor at_.part.contained.sort c : (at_.frame le_rfl levels ps ⟨into, motive, premises⟩).caseFnType E at_.part.contained.sort c := by
  obtain rfl := typed.only at_
  obtain ⟨one, rfl⟩ := (places s).part.contained.case.surjective c
  exact (congrArg (fun e => E[Γ] ⊢ e : _) (typed.toStated.says.minor (levels := levels) (ps := ps) (into := into) (motive := motive) (premises := premises) ⟨s, one⟩)).mpr (shown one)
include sane in
omit good params in
/-- So the frames are all that is asked of them. -/
theorem right : (nest.frames places).Right E text fun s => (places s).order rank top where
  toSays := typed.toStated.says
  framed {_ _ Γ levels ps into motive premises} good opens params what s before := by
    have below := typed.below (asks := ⟨into, motive, premises⟩) sane good params opens what ((places s).order rank top) fun b less s' => typed.minors (.added b s') fun one => before ⟨_, one⟩ (by change (places ((nest.added b).sort s')).order rank top < _; rw [← typed.only (.added b s')]; exact less)
    suffices ∀ at_ : nest.Place s, nest.Below rank E Γ levels ps ⟨into, motive, premises⟩ (at_.order rank top) → Framed E Γ (at_.frame le_rfl levels ps ⟨into, motive, premises⟩) from this _ below
    intro at_ below
    cases at_ with
    | own s => exact ⟨typed.base_aimed sane good params what, typed.base_chosen below⟩
    | added b s => exact ⟨(typed.added_aimed sane good params what b below).1, typed.added_chosen b below⟩
  whole {_ _ Γ levels ps into motive premises} good opens params what shown s := by
    have below := typed.below (asks := ⟨into, motive, premises⟩) sane good params opens what top fun b _ s' => typed.minors (.added b s') fun one => shown ⟨_, one⟩
    have own : Eliminates E Γ (nest.base.own_frame le_rfl levels ps ⟨into, motive, premises⟩) := {
      toFramed := ⟨typed.base_aimed sane good params what, typed.base_chosen below⟩
      values := by
        rw [Block.own_frame, Block.framed_here]
        exact sections_right (into := into) (motive := fun _ => .prop) (minors := fun _ => .prop) nest.base.said typed.base_at (typed.base_fits params) good
      allowed := (congrArg (·.RecAllowed E into) typed.base_at.block).mpr (typed.base_allowed opens)
      minor := fun s' => typed.minors (.own s') fun one => shown ⟨_, one⟩ }
    change Eliminates E Γ ((places s).frame le_rfl levels ps ⟨into, motive, premises⟩)
    cases places s with
    | own s => exact own
    | added b s =>
      have less := typed.below_top b
      have before := below.less less.le
      have aimed := typed.added_aimed sane good params what b before
      exact ⟨⟨aimed.1, typed.added_chosen b before⟩, aimed.2 own, below.allowed b less, below.minor b less⟩
omit good params in
/-- A block with containers of its types in its fields, one within another too, stands with the recursors wax gives all of its types, those added for the containers among them. -/
theorem stands (order : Fin t.sorts → Nat) (tells : ∀ s, (places s).part.contained.Tells E text ∨ (places s).part.contained.Named (nest.frames places).stand fun other => order other < order s) (parted : ∀ s, (places s).part.contained.Parted (places s).part.opening (nest.frames places).stand) : (nest.frames places).stand.Stands E text :=
  (typed.right sane).stands order (typed.toStated.right typed.written typed.words sane) tells (fun s => typed.toStated.at_ (places s)) (fun s => by cases places s <;> rfl) parted typed.words sane
#print axioms stands
end Typed
end Nest
end Branching
end Language.Kernel
