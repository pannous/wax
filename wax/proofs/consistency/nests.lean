/- The frames of a block that holds values of its types within containers, one within another too: MetaLean declares the block's own types, each other one is a type of a container at arguments, and these are said once as fields of the own types. Of what each type's cases hold only this is asked: that the field, once the container's arguments are put in, is a function of what wax's is to the type wax names. -/
import named_fields
namespace Language.Kernel
open Metalean
namespace Branching
variable {t : Branching} {ζ ζ' ζ'' : Sigs} {text : t.Text ζ} {E : Env ζ} {ℓ ℓ' n m : Nat}

/-! ### Other blocks of which this one's types are -/

/-- Another block of MetaLean's at levels and arguments over this block's parameters, each of whose types is a type of this one: its indices, cases and what these hold stand in the same order, and the containers in its fields have names here. -/
structure Block (t : Branching) (ζ : Sigs) where
  of : Branching
  words : of.Text ζ
  opening : of.Opening
  said : opening.Said words
  head : Head ζ (.inductive opening.sig)
  levels : Fin of.levels → Metalean.Level t.levels
  args : Subst ζ t.levels of.params t.params
  sort : Fin of.sorts → Fin t.sorts
  index (s : Fin of.sorts) : Fin (of.indices s) ≃ Fin (t.indices (sort s))
  index_is : ∀ s i, (index s i).val = i.val
  case (s : Fin of.sorts) : Fin (t.cases (sort s)) ≃ Fin (of.cases s)
  place (s : Fin of.sorts) (one : Fin (t.cases (sort s))) : Fin (of.size ⟨s, case s one⟩) ≃ Fin (t.size ⟨sort s, one⟩)
  place_is : ∀ s one place_, (place s one place_).val = place_.val
  seat (s : Fin of.sorts) (one : Fin (t.cases (sort s))) : Fin (t.holds ⟨sort s, one⟩) → opening.Positive ⟨s, case s one⟩
  seat_is : ∀ s one own, place s one (opening.stands (seat s one own)) = at_own own
  names (case : of.Case) (value : Fin (opening.gives case)) : Naming t (opening.shapes case value)
namespace Block
variable (block : Block t ζ)
/-- One of its types, as a part of this block. -/
noncomputable def part (s : Fin block.of.sorts) : Part t ζ (block.sort s) where
  contained := {
    of := block.of
    words := block.words
    stand := itself block.opening block.words block.head
    levels := block.levels
    args := block.args
    sort := s
    index := block.index s
    case := block.case s
    place := block.place s
    place_is := block.place_is s }
  opening := block.opening
  said := block.said
  head := block.head
  seats := { index_is := block.index_is s, seat := block.seat s, seat_is := block.seat_is s }
/-- The names of each of its positive fields. -/
def named {case : block.of.Case} : (one : block.opening.Positive case) → Naming t (block.opening.shape one)
  | .inl value => block.names case value
  | .inr own => .after (block.of.arms case own) .leaf
def inner (s : Fin block.opening.sig.nsorts) (c : Fin (block.opening.sig.nctors s)) (j : Fin (block.opening.sig.ctors s c).nposFields) : Naming t (block.opening.sig.fields s c j) := block.named (case := ⟨s, c⟩) (block.opening.positive j)
/-- What its values are taken apart with. -/
def elim (asks : Asks t ζ' ℓ n) : BlockElim ζ' ℓ n block.opening.sig := Naming.block (κ := block.opening.arity) (fields := block.opening.sig.fields) block.sort (fun s => (block.case s).symm) block.inner asks
/-- Its levels, its kept parameters and its opened ones, given this block's. -/
def at_levels (levels : Fin t.levels → Metalean.Level ℓ) : Fin block.of.levels → Metalean.Level ℓ := fun p => (block.levels p){levels}
def given (within : ζ ≤ ζ') (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ' ℓ t.params n) : Subst ζ' ℓ block.of.params n := fun p => (((block.args p).map within){levels}).subst ps
def kept (within : ζ ≤ ζ') (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ' ℓ t.params n) : Subst ζ' ℓ block.opening.kept n := fun p => block.given within levels ps (block.opening.param p)
def free (within : ζ ≤ ζ') (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ' ℓ t.params n) (i : Fin block.opening.opened) : Expr ζ' ℓ n := block.given within levels ps (block.opening.free i)
section
variable {block} {within : ζ ≤ ζ'} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ' ℓ t.params n}
theorem given_subst {σ : Subst ζ' ℓ n m} : (block.given within levels ps).comp σ = block.given within levels (ps.comp σ) := funext fun _ => Expr.subst_subst ..
theorem at_levels_instL (put_ : Param ℓ → Metalean.Level ℓ') : (fun p => (block.at_levels levels p){put_}) = block.at_levels fun p => (levels p){put_} := funext fun _ => Metalean.Level.inst_inst ..
theorem given_instL (put_ : Param ℓ → Metalean.Level ℓ') : (fun p => (block.given within levels ps p){put_}) = block.given within (fun p => (levels p){put_}) fun p => (ps p){put_} := funext fun _ => by simp only [given, Expr.instL_subst, Expr.instL_instL]; rfl
theorem given_map (more : ζ' ≤ ζ'') : (fun p => (block.given within levels ps p).map more) = block.given (within.trans more) levels fun p => (ps p).map more := funext fun _ => by simp only [given, Expr.map_subst, Expr.map_instL, Expr.map_map]
theorem kept_subst {σ : Subst ζ' ℓ n m} : (block.kept within levels ps).comp σ = block.kept within levels (ps.comp σ) := funext fun _ => congrFun given_subst _
theorem free_subst {σ : Subst ζ' ℓ n m} {i} : (block.free within levels ps i).subst σ = block.free within levels (ps.comp σ) i := congrFun given_subst _
theorem kept_instL (put_ : Param ℓ → Metalean.Level ℓ') : (fun p => (block.kept within levels ps p){put_}) = block.kept within (fun p => (levels p){put_}) fun p => (ps p){put_} := funext fun _ => congrFun (given_instL put_) _
theorem free_instL (put_ : Param ℓ → Metalean.Level ℓ') {i} : (block.free within levels ps i){put_} = block.free within (fun p => (levels p){put_}) (fun p => (ps p){put_}) i := congrFun (given_instL put_) _
theorem kept_map (more : ζ' ≤ ζ'') : (fun p => (block.kept within levels ps p).map more) = block.kept (within.trans more) levels fun p => (ps p).map more := funext fun _ => congrFun (given_map more) _
theorem free_map (more : ζ' ≤ ζ'') {i} : (block.free within levels ps i).map more = block.free (within.trans more) levels (fun p => (ps p).map more) i := congrFun (given_map more) _
end
/-- What it is taken apart with where this is said of a value of each opened parameter. -/
def framed (within : ζ ≤ ζ') (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ' ℓ t.params n) (said : Fin block.opening.opened → Lifting ζ' ℓ n) (asks : Asks t ζ' ℓ n) : Eliminator ζ' ℓ n block.opening.sig :=
  .ofLiftings (block.head.map within) (block.at_levels levels) (block.kept within levels ps) said (block.elim asks)
/-- Where nothing is said of those: each value is itself what is shown of it. -/
def own_frame (within : ζ ≤ ζ') (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ' ℓ t.params n) (asks : Asks t ζ' ℓ n) : Eliminator ζ' ℓ n block.opening.sig :=
  block.framed within levels ps (fun i => .const (block.free within levels ps i) (block.opening.low i){block.at_levels levels}) asks
end Block

/-! ### The block and its containers -/

/-- The own types of a block, and each container whose types were added to it, with its opened parameters given as fields of the own types, over the parameters of these. -/
structure Nest (t : Branching) (ζ : Sigs) where
  base : Block t ζ
  count : Nat
  added : Fin count → Block t ζ
  shapes (b : Fin count) : Fin (added b).opening.opened → FieldSig base.opening.arity
  fields (b : Fin count) (i : Fin (added b).opening.opened) : PosField ζ base.of.levels base.of.params (shapes b i)
  arguments (b : Fin count) (i : Fin (added b).opening.opened) : Naming t (shapes b i)
namespace Nest
/-- Whose type each type of the block is: one of its own, or one of a container's. -/
inductive Place (nest : Nest t ζ) : Fin t.sorts → Type
  | own (s : Fin nest.base.of.sorts) : nest.Place (nest.base.sort s)
  | added (b : Fin nest.count) (s : Fin (nest.added b).of.sorts) : nest.Place ((nest.added b).sort s)
variable (nest : Nest t ζ)
/-- A container's opened parameters, as fields of the own types, given this block's levels and parameters. -/
def given (b : Fin nest.count) (within : ζ ≤ ζ') (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ' ℓ t.params n) (i : Fin (nest.added b).opening.opened) : PosField ζ' ℓ n (nest.shapes b i) := (((nest.fields b i).map within){nest.base.at_levels levels}).subst (nest.base.given within levels ps)
/-- What takes the values of a container apart: what is said of a value of an opened parameter is what the own types' frame says of the field that is. -/
def added_frame (b : Fin nest.count) (within : ζ ≤ ζ') (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ' ℓ t.params n) (asks : Asks t ζ' ℓ n) : Eliminator ζ' ℓ n (nest.added b).opening.sig :=
  tied (nest.base.own_frame within levels ps asks) ((nest.added b).head.map within) ((nest.added b).at_levels levels) ((nest.added b).kept within levels ps) (nest.given b within levels ps) ((nest.added b).elim asks) fun i => (nest.arguments b i).choice (asks.subst (Subst.wkN _))
namespace Place
variable {nest} {s : Fin t.sorts}
noncomputable def part : {s : Fin t.sorts} → nest.Place s → Part t ζ s
  | _, .own s => nest.base.part s
  | _, .added b s => (nest.added b).part s
noncomputable def frame : {s : Fin t.sorts} → (at_ : nest.Place s) → (within : ζ ≤ ζ') → (levels : Fin t.levels → Metalean.Level ℓ) → (ps : Subst ζ' ℓ t.params n) → (asks : Asks t ζ' ℓ n) → Eliminator ζ' ℓ n at_.part.opening.sig
  | _, .own _, within, levels, ps, asks => nest.base.own_frame within levels ps asks
  | _, .added b _, within, levels, ps, asks => nest.added_frame b within levels ps asks
end Place
section
variable {nest} {within : ζ ≤ ζ'} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ' ℓ t.params n} {asks : Asks t ζ' ℓ n}
theorem given_subst {b i} {σ : Subst ζ' ℓ n m} : (nest.given b within levels ps i).subst σ = nest.given b within levels (ps.comp σ) i := (PosField.subst_subst ..).trans (congrArg (PosField.subst · _) Block.given_subst)
theorem given_instL {b i} (put_ : Param ℓ → Metalean.Level ℓ') : (nest.given b within levels ps i){put_} = nest.given b within (fun p => (levels p){put_}) (fun p => (ps p){put_}) i := (PosField.instL_subst (ι := nest.base.opening.sig) ..).trans
  (congrArg₂ PosField.subst (Block.given_instL put_) ((PosField.instL_instL (ι := nest.base.opening.sig) ..).trans (congrArg (fun ls : Fin nest.base.of.levels → Metalean.Level ℓ' => ((nest.fields b i).map within){ls}) (Block.at_levels_instL put_))))
theorem given_map {b i} (more : ζ' ≤ ζ'') : (nest.given b within levels ps i).map more = nest.given b (within.trans more) levels (fun p => (ps p).map more) i := by
  rw [given, PosField.map_subst (ι := nest.base.opening.sig), PosField.map_instL (ι := nest.base.opening.sig), PosField.map_map]; exact congrArg (PosField.subst · _) (Block.given_map more)
theorem liftings_same {ι : IndSig} {head : Head ζ' (.inductive ι)} {ls ls' : Fin ι.nlevels → Metalean.Level ℓ} {qs qs' : Subst ζ' ℓ ι.nparams n} {as as' : (i : Fin ι.nnestables) → Lifting ζ' ℓ (n + ι.arity i)} {b b' : BlockElim ζ' ℓ n ι} (levels : ls = ls') (params : qs = qs') (said : ∀ i, as i = as' i) (elim : b = b') : Eliminator.ofLiftings head ls qs as b = .ofLiftings head ls' qs' as' b' := by
  obtain rfl := levels; obtain rfl := params; obtain rfl := funext said; obtain rfl := elim; rfl
theorem own_frame_subst {block : Block t ζ} {σ : Subst ζ' ℓ n m} : (block.own_frame within levels ps asks).subst σ = block.own_frame within levels (ps.comp σ) (asks.subst σ) := by
  rw [Block.own_frame, Block.framed, Eliminator.ofLiftings_subst, Block.elim, Naming.block_subst, Block.kept_subst]
  exact congrArg (fun said => Eliminator.ofLiftings _ _ _ said _) (funext fun i => (Lifting.const_subst ..).trans (congrArg (Lifting.const · _) Block.free_subst))
theorem added_frame_subst {b} {σ : Subst ζ' ℓ n m} : (nest.added_frame b within levels ps asks).subst σ = nest.added_frame b within levels (ps.comp σ) (asks.subst σ) := by
  rw [added_frame, tied_subst, own_frame_subst, Block.elim, Naming.block_subst, Block.kept_subst]
  simp only [Naming.choice_subst, Asks.wkN_subst]
  exact congrArg (fun fields => tied _ _ _ _ fields _ _) (funext fun i => given_subst)
theorem own_frame_instL {block : Block t ζ} (put_ : Param ℓ → Metalean.Level ℓ') : (block.own_frame within levels ps asks){put_} = block.own_frame within (fun p => (levels p){put_}) (fun p => (ps p){put_}) (asks.instL put_) := by
  rw [Block.own_frame, Block.framed, Eliminator.ofLiftings_instL]
  exact liftings_same (Block.at_levels_instL put_) (Block.kept_instL put_) (fun i => (Lifting.const_instL ..).trans (congrArg₂ Lifting.const (Block.free_instL put_) (by rw [← Block.at_levels_instL put_]; exact Metalean.Level.inst_inst ..))) Naming.block_instL
theorem added_frame_instL {b} (put_ : Param ℓ → Metalean.Level ℓ') : (nest.added_frame b within levels ps asks){put_} = nest.added_frame b within (fun p => (levels p){put_}) (fun p => (ps p){put_}) (asks.instL put_) := by
  rw [added_frame, tied_instL, own_frame_instL, Block.elim, Naming.block_instL]
  simp only [Naming.choice_instL, Asks.wkN_instL]
  exact liftings_same (Block.at_levels_instL put_) (Block.kept_instL put_) (fun i => congrArg (shown _ · _) (given_instL put_)) rfl
theorem own_frame_map {block : Block t ζ} (more : ζ' ≤ ζ'') : (block.own_frame within levels ps asks).map more = block.own_frame (within.trans more) levels (fun p => (ps p).map more) (asks.map more) := by
  rw [Block.own_frame, Block.framed, Eliminator.ofLiftings_map, Head.map_map]
  exact liftings_same rfl (Block.kept_map more) (fun i => (Lifting.const_map ..).trans (congrArg (Lifting.const · _) (Block.free_map more))) Naming.block_map
theorem added_frame_map {b} (more : ζ' ≤ ζ'') : (nest.added_frame b within levels ps asks).map more = nest.added_frame b (within.trans more) levels (fun p => (ps p).map more) (asks.map more) := by
  rw [added_frame, tied_map, own_frame_map, Block.elim, Naming.block_map]
  simp only [Naming.choice_map, Asks.wkN_map, Head.map_map]
  exact liftings_same rfl (Block.kept_map more) (fun i => congrArg (shown _ · _) (given_map more)) rfl
end
/-- What takes the values of each type apart. -/
noncomputable def frames (places : ∀ s, nest.Place s) : Frames fun s => (places s).part where
  frameIn within _ _ levels ps into motive premises s := (places s).frame within levels ps ⟨into, motive, premises⟩
  frame_given {_ _ _ _ _ _ _ _ _ _ s _} := by cases places s <;> first | exact own_frame_subst | exact added_frame_subst
  frame_levels {_ _ _ _ _ _ _ _ _ _ s} put_ := by cases places s <;> first | exact own_frame_instL put_ | exact added_frame_instL put_
  frame_within {_ _ _} more {_ _ _ _ _ _ _ s} := by cases places s <;> first | exact own_frame_map more | exact added_frame_map more
end Nest

/-! ### What a case holds, as a field of the own types -/

/-- A field with its shape and its names. -/
structure Held (t : Branching) (α : IndArity) (ζ : Sigs) (ℓ n : Nat) where
  {shape : FieldSig α}
  field : PosField ζ ℓ n shape
  names : Naming t shape
namespace Held
/-- A function of these to what has that field. -/
def after {α : IndArity} (count : Nat) (types : (place : Fin count) → Expr ζ ℓ (n + place)) (ranks : Fin count → Metalean.Level ℓ) (held : Held t α ζ ℓ (n + count)) : Held t α ζ ℓ n := ⟨field_after count types ranks held.field, held.names.after count⟩
variable {ι : IndSig} {F : Eliminator ζ ℓ n ι} {asks : Asks t ζ ℓ n}
/-- What is shown of it. -/
def read (held : Held t ι.toIndArity ζ ℓ n) (F : Eliminator ζ ℓ n ι) (asks : Asks t ζ ℓ n) : Lifting ζ ℓ n := shown F held.field (held.names.choice asks)
theorem read_is (E : Env ζ) {held : Held t ι.toIndArity ζ ℓ n} : held.read F asks = held.field.interpret E F (held.names.choice asks) := (held.names.shows ι.fields).read.symm
theorem read_after (E : Env ζ) {count : Nat} {types : (place : Fin count) → Expr ζ ℓ (n + place)} {ranks : Fin count → Metalean.Level ℓ} {held : Held t ι.toIndArity ζ ℓ (n + count)} : (held.after count types ranks).read F asks = lifting_after count types ranks (held.read (F.subst (Subst.wkN count)) (asks.subst (Subst.wkN count))) := by
  rw [read_is E, read_is E, after, Naming.after_choice, interpret_after]
end Held
/-- What takes a container's values apart says of a positive field what is chosen for its names. -/
theorem Block.field_is {block : Block t ζ} (at_ : (E.get block.head).block = block.said.block) {ls : Fin block.of.levels → Metalean.Level ℓ} {qs : Subst ζ ℓ block.opening.kept n} {said : Fin block.opening.opened → Lifting ζ ℓ n} {asks : Asks t ζ ℓ n} {case : block.of.Case} (one : block.opening.Positive case) {fs : Subst ζ ℓ (block.opening.keeps case) n} :
    ((Eliminator.ofLiftings block.head ls qs said (block.elim asks)).field E case.1 case.2 (finSumFinEquiv one)).subst (Fin.append Subst.id fs) = Held.read (ι := block.opening.sig) ⟨((block.said.positive one){ls}).subst (Fin.append qs fs), block.named one⟩ (.ofLiftings block.head ls qs said (block.elim asks)) asks := by
  rw [Eliminator.field, IndArgs.posField]
  change (PosField.interpret E _ (((((E.get block.head).block.ctors case.1 case.2).positive (finSumFinEquiv one)){ls}).subst (qs.liftN _)) ((block.inner case.1 case.2 (finSumFinEquiv one)).choice (asks.subst (Subst.wkN _)))).subst _ = _
  rw [at_, ((block.inner case.1 case.2 (finSumFinEquiv one)).shows block.opening.sig.fields).read, shown_subst]
  have each : ∀ other : block.opening.Positive case, other = one → Held.read (ι := block.opening.sig) ⟨((block.said.positive other){ls}).subst (Fin.append qs fs), block.named other⟩ (.ofLiftings block.head ls qs said (block.elim asks)) asks = Held.read (ι := block.opening.sig) ⟨((block.said.positive one){ls}).subst (Fin.append qs fs), block.named one⟩ (.ofLiftings block.head ls qs said (block.elim asks)) asks := by
    rintro _ rfl; rfl
  refine Eq.trans ?_ (each (block.opening.positive (finSumFinEquiv one)) (finSumFinEquiv.symm_apply_apply one))
  rw [Eliminator.subst_subst, Subst.wkN_comp_append, Eliminator.subst_id, PosField.subst_subst, Subst.liftN_comp_append, Subst.comp_id, Naming.choice_subst, Asks.subst_subst, Subst.wkN_comp_append, Asks.subst_id]
  rfl
theorem Block.framed_here {block : Block t ζ} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {said : Fin block.opening.opened → Lifting ζ ℓ n} {asks : Asks t ζ ℓ n} : block.framed le_rfl levels ps said asks = .ofLiftings block.head (block.at_levels levels) (block.kept le_rfl levels ps) said (block.elim asks) := by rw [Block.framed, Head.map_refl]
theorem Block.framed_field {block : Block t ζ} (at_ : (E.get block.head).block = block.said.block) {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {said : Fin block.opening.opened → Lifting ζ ℓ n} {asks : Asks t ζ ℓ n} {case : block.of.Case} (one : block.opening.Positive case) {fs : Subst ζ ℓ (block.opening.keeps case) n} :
    ((block.framed le_rfl levels ps said asks).field E case.1 case.2 (finSumFinEquiv one)).subst (Fin.append Subst.id fs) = Held.read (ι := block.opening.sig) ⟨((block.said.positive one){block.at_levels levels}).subst (Fin.append (block.kept le_rfl levels ps) fs), block.named one⟩ (block.framed le_rfl levels ps said asks) asks := by
  rw [framed_here]; exact field_is at_ one
namespace Nest
variable {nest : Nest t ζ} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {asks : Asks t ζ ℓ n}
/-- A type of the block at these indices, as a field of the own types. -/
def Place.whole : {s : Fin t.sorts} → nest.Place s → (levels : Fin t.levels → Metalean.Level ℓ) → (ps : Subst ζ ℓ t.params n) → (is : Subst ζ ℓ (t.indices s) n) → Held t nest.base.opening.arity ζ ℓ n
  | _, .own s, _, _, is => ⟨.leaf (t := s) fun i => is (nest.base.index s i), .leaf⟩
  | _, .added b s, levels, ps, is => ⟨.nested (fields := (nest.added b).opening.sig.fields) (t := s) (nest.added b).head ((nest.added b).at_levels levels) ((nest.added b).kept le_rfl levels ps) (nest.given b le_rfl levels ps) fun i => is ((nest.added b).index s i), .nested (nest.added b).sort (fun s => ((nest.added b).case s).symm) (nest.added b).inner (nest.arguments b)⟩
/-- What MetaLean finds where a case holds a value of the block's types, as a field of the own types. -/
noncomputable def Place.seen : {s : Fin t.sorts} → nest.Place s → (levels : Fin t.levels → Metalean.Level ℓ) → (ps : Subst ζ ℓ t.params n) → (one : Fin (t.cases s)) → (held : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ n) → (own : Fin (t.holds ⟨s, one⟩)) → Held t nest.base.opening.arity ζ ℓ n
  | _, .own s, levels, ps, one, held, mine => ⟨((nest.base.said.positive (nest.base.seat s one mine)){nest.base.at_levels levels}).subst (Fin.append (nest.base.kept le_rfl levels ps) fun f => held (nest.base.place s one (at_field (nest.base.opening.field f)))), nest.base.named _⟩
  | _, .added b s, levels, ps, one, held, mine => ⟨field_put (nest.added b).head ((nest.added b).at_levels levels) ((nest.added b).kept le_rfl levels ps) (nest.given b le_rfl levels ps)
      (((((nest.added b).said.positive ((nest.added b).seat s one mine)){(nest.added b).at_levels levels}).subst (Fin.append ((nest.added b).kept le_rfl levels ps) fun f => held ((nest.added b).place s one (at_field ((nest.added b).opening.field f)))))),
      ((nest.added b).named _).put (nest.added b).sort (fun s => ((nest.added b).case s).symm) (nest.added b).inner (nest.arguments b)⟩
/-- Of such a field is shown what the type's own frame shows. -/
theorem Place.read_whole {s : Fin t.sorts} (at_ : nest.Place s) {is : Subst ζ ℓ (t.indices s) n} : (at_.whole levels ps is).read (ι := nest.base.opening.sig) (nest.base.own_frame le_rfl levels ps asks) asks = .ofEliminator (at_.frame le_rfl levels ps asks) at_.part.contained.sort (at_.part.contained.spots is) := by
  cases at_ with
  | own s => rfl
  | added b s =>
    change Lifting.ofEliminator (tied (nest.base.own_frame le_rfl levels ps asks) (nest.added b).head _ _ _ _ _) _ _ = Lifting.ofEliminator (tied _ ((nest.added b).head.map le_rfl) _ _ _ _ _) _ _
    rw [Head.map_refl]; rfl
/-- What a type's frame says of a value that a case holds is what the own types' says of the field it is there. -/
theorem Place.read_seen {s : Fin t.sorts} (at_ : nest.Place s) (there : (E.get at_.part.head).block = at_.part.said.block) {one : Fin (t.cases s)} {held : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ n} {own : Fin (t.holds ⟨s, one⟩)} :
    ((at_.frame le_rfl levels ps asks).field E at_.part.contained.sort (at_.part.contained.case one) (finSumFinEquiv (at_.part.seats.seat one own))).subst (Fin.append Subst.id fun f => at_.part.contained.holding held (at_field (at_.part.opening.field f))) = (at_.seen levels ps one held own).read (ι := nest.base.opening.sig) (nest.base.own_frame le_rfl levels ps asks) asks := by
  cases at_ with
  | own s => exact Block.framed_field (block := nest.base) there (nest.base.seat s one own)
  | added b s =>
    refine (Block.framed_field (block := nest.added b) there ((nest.added b).seat s one own)).trans ((shown_put (η := (nest.added b).head.map le_rfl) _).trans ?_)
    simp only [Head.map_refl]; rfl
/-! ### What the frames say -/

theorem _root_.Language.Kernel.Branching.Block.given_here {block : Block t ζ} {s} : block.given le_rfl levels ps = (block.part s).contained.given levels ps := funext fun _ => by rw [Block.given, Expr.map_refl]; rfl
/-- What the block and its containers say of each other: MetaLean declares each of them, the arguments of a container are of the types that the fields given for its opened parameters are, and what a case holds is, as a field of the own types, a function of what it is here to the type it is of here. -/
structure Stated (nest : Nest t ζ) (places : ∀ s, nest.Place s) (E : Env ζ) (text : t.Text ζ) : Prop where
  base_at : nest.base.said.At E nest.base.head
  added_at : ∀ b, (nest.added b).said.At E (nest.added b).head
  opens : ∀ b i, (((nest.fields b i){nest.base.levels}).subst nest.base.args).type (Branching.args nest.base.head nest.base.levels nest.base.args) = (nest.added b).args ((nest.added b).opening.free i)
  holds {ℓ n : Nat} (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : t.Case) (held : Fin (t.size case) → Expr ζ ℓ n) (own : Fin (t.holds case)) : ∃ ranks,
    (places case.1).seen levels ps case.2 held own = ((places (t.of case own)).whole levels (fun p => (ps p).wkN _) (text.aims levels ps (others held) own)).after (t.arms case own) (fun place => ((text.arm case own place){levels}).subst ((Branching.given ps (others held) (t.ahead_low case own)).liftN place)) ranks
theorem own_args {block : Block t ζ} : (block.own_frame le_rfl levels ps asks).args = Branching.args block.head (block.at_levels levels) (block.given le_rfl levels ps) := by
  rw [Block.own_frame, Block.framed_here]; rfl
theorem own_aims {block : Block t ζ} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {premises premises' : t.Case → Expr ζ ℓ n} : SameAim (block.own_frame le_rfl levels ps ⟨into, motive, premises⟩) (block.own_frame le_rfl levels ps ⟨into, motive, premises'⟩) := ⟨rfl, rfl, rfl⟩
/-- A field given for an opened parameter is of the type that is the container's argument there. -/
theorem Stated.given_type {places : ∀ s, nest.Place s} (stated : nest.Stated places E text) {b i} : (nest.given b le_rfl levels ps i).type (Branching.args nest.base.head (nest.base.at_levels levels) (nest.base.given le_rfl levels ps)) = (nest.added b).free le_rfl levels ps i := by
  rw [Block.free, Block.given, Expr.map_refl, ← stated.opens b i, PosField.type_instL, PosField.type_subst, args_instL, args_subst, Nest.given, PosField.map_refl, PosField.instL_subst (ι := nest.base.opening.sig), PosField.instL_instL (ι := nest.base.opening.sig), PosField.subst_subst]
  have same : nest.base.given le_rfl levels ps = Subst.comp nest.base.args{levels} ps := funext fun p => by rw [Block.given, Expr.map_refl]; rfl
  rw [same]; rfl
theorem Stated.added_args {places : ∀ s, nest.Place s} (stated : nest.Stated places E text) {b} : (nest.added_frame b le_rfl levels ps asks).args = Branching.args (nest.added b).head ((nest.added b).at_levels levels) ((nest.added b).given le_rfl levels ps) := by
  have inputs : ∀ i, (shown ((nest.base.own_frame le_rfl levels ps asks).subst (Subst.wkN 0)) (nest.given b le_rfl levels ps i) ((nest.arguments b i).choice (asks.subst (Subst.wkN 0)))).type = (nest.added b).free le_rfl levels ps i := fun i => by
    rw [← ((nest.arguments b i).shows nest.base.opening.sig.fields).read (E := E), PosField.interpret_type, show (nest.base.own_frame le_rfl levels ps asks).subst (Subst.wkN 0) = _ from Eliminator.subst_id _, own_args]
    exact stated.given_type
  change (⟨(nest.added b).head.map le_rfl, _, (nest.added b).kept le_rfl levels ps, fun i => (shown _ _ _).type⟩ : IndArgs ζ ℓ n (nest.added b).opening.sig) = ⟨_, _, _, _⟩
  rw [Head.map_refl]
  exact congrArg _ (funext inputs)
theorem Stated.at_ {places : ∀ s, nest.Place s} (stated : nest.Stated places E text) {s : Fin t.sorts} (at_ : nest.Place s) : at_.part.said.At E at_.part.head := by
  cases at_ with
  | own s => exact stated.base_at
  | added b s => exact stated.added_at b
/-- So the frames say what they are to. -/
theorem Stated.says {places : ∀ s, nest.Place s} (stated : nest.Stated places E text) : (nest.frames places).Says E text where
  args s := by
    change ((places s).frame _ _ _ _).args = _
    cases places s with
    | own s => exact own_args.trans (congrArg (Branching.args _ _) Block.given_here)
    | added b s => exact stated.added_args.trans (congrArg (Branching.args _ _) Block.given_here)
  what s := by
    change ((places s).frame _ _ _ _).motive _ = _
    cases places s <;> rfl
  minor {_ _ _ _ _ _ premises} case := by
    obtain ⟨s, one⟩ := case
    change ((places s).frame _ _ _ _).minor _ _ = _
    cases places s with
    | own s => exact congrArg (fun one => premises ⟨nest.base.sort s, one⟩) ((nest.base.case s).symm_apply_apply one)
    | added b s => exact congrArg (fun one => premises ⟨(nest.added b).sort s, one⟩) (((nest.added b).case s).symm_apply_apply one)
  aim {_ _ levels ps into motive premises premises'} s := by
    change SameAim ((places s).frame _ _ _ _) ((places s).frame _ _ _ _)
    cases places s with
    | own s => exact own_aims
    | added b s =>
      exact ⟨stated.added_args.trans stated.added_args.symm, funext fun i => (shown_alike (F := (nest.base.own_frame le_rfl levels ps ⟨into, motive, premises⟩).subst (Subst.wkN 0)) (F' := (nest.base.own_frame le_rfl levels ps ⟨into, motive, premises'⟩).subst (Subst.wkN 0)) ((nest.arguments b i).alike (asks := Asks.subst (Subst.wkN 0) ⟨into, motive, premises⟩) (asks' := Asks.subst (Subst.wkN 0) ⟨into, motive, premises'⟩) nest.base.opening.sig.fields rfl) (own_aims.subst _) _).2, rfl⟩
  alike s := by
    change ∀ c j, Alike (((places s).frame _ _ _ _).choices _ c j) (((places s).frame _ _ _ _).choices _ c j)
    cases places s with
    | own s => exact fun c j => (nest.base.inner s c j).alike nest.base.opening.sig.fields rfl
    | added b s => exact fun c j => ((nest.added b).inner s c j).alike (nest.added b).opening.sig.fields rfl
  shows s := by
    change ∀ c j, Shows (((places s).frame _ _ _ _).choices _ c j)
    cases places s with
    | own s => exact fun c j => (nest.base.inner s c j).shows nest.base.opening.sig.fields
    | added b s => exact fun c j => ((nest.added b).inner s c j).shows (nest.added b).opening.sig.fields
  field {_ _ levels ps into motive premises} case held own := by
    obtain ⟨ranks, is⟩ := stated.holds levels ps case held own
    refine ⟨ranks, ?_⟩
    refine ((places case.1).read_seen (asks := ⟨into, motive, premises⟩) (stated.at_ _).block).trans ?_
    rw [is, Held.read_after E, own_frame_subst, show ps.comp (Subst.wkN (t.arms case own)) = fun p => (ps p).wkN _ from funext fun p => wkN_out, Place.read_whole]
    refine congrArg (fun F => lifting_after _ _ _ (Lifting.ofEliminator F _ _)) ?_
    have := (nest.frames places).frame_given (within := le_rfl) (levels := levels) (ps := ps) (into := into) (motive := motive) (premises := premises) (s := t.of case own) (σ := Subst.wkN (t.arms case own))
    rw [show ps.comp (Subst.wkN (t.arms case own)) = fun p => (ps p).wkN _ from funext fun p => wkN_out] at this
    exact this.symm
#print axioms Stated.says
end Nest
end Branching
end Language.Kernel
