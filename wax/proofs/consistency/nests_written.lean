/- Where each type of a block is written as another block's at arguments, it is that: place by place what a case holds is of the same type there. A place that holds a value of another type is written alike; one that holds a value of the block's own types is, as a field of the own types, a function of what it is here to the type it is of here (`Nest.Stated.holds`), and so has the same type. -/
import nests
namespace Language.Kernel
open Metalean
namespace Branching
variable {t : Branching} {ζ : Sigs} {text : t.Text ζ} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {s : Fin t.sorts}

/-- A type of the block is written as the other's at these arguments: its indices are of the same types, it lies in the same level, and each value of another type that a case holds, and the indices the case ends at, are what they are there. -/
structure Part.Written (part : Part t ζ s) (E : Env ζ) (text : t.Text ζ) : Prop where
  right : part.contained.words.Right E
  level : part.contained.of.level{part.contained.levels} = t.level
  args : E[text.params] ⊢ part.contained.args ⊣ part.contained.words.params{part.contained.levels}
  spots : E[text.all s] ⊢ Fin.append (fun p => (part.contained.args p).wkN _) (fun i => .var ((part.contained.index i).natAdd _)) ⊣ (part.contained.words.all part.contained.sort){part.contained.levels}
  spots_back : E[text.params ++ Ctx.substN part.contained.args _ (part.contained.words.indices part.contained.sort){part.contained.levels}] ⊢ Fin.append (fun p => .var (p.castAdd _)) (fun i => .var ((part.contained.index.symm i).natAdd _)) ⊣ text.all s
  field : ∀ (one : Fin (t.cases s)) (field : Fin (t.fields ⟨s, one⟩)), ∃ f, part.contained.place one (at_field f) = at_field field ∧ ∀ {ℓ n : Nat} (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (held : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ n),
    text.lies levels ps (others held) field = part.contained.words.lies (part.contained.at_levels levels) (part.contained.given levels ps) (others (part.contained.holding held)) f
  target : ∀ (one : Fin (t.cases s)) {ℓ n : Nat} (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (held : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ n),
    part.contained.spots (text.targets levels ps ⟨s, one⟩ (others held)) = part.contained.words.targets (part.contained.at_levels levels) (part.contained.given levels ps) (part.contained.other one) (others (part.contained.holding held))
/-- The type of a field of a container, once its arguments are put in. -/
theorem field_put_type {ι : IndSig} {κ : IndArity} {fields : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → Fin (κ.ctors s c).nposFields → FieldSig κ} {ds : Fin κ.nnestables → FieldSig ι.toIndArity} {η : Head ζ (.inductive ⟨κ, fields⟩)} {ls : Fin κ.nlevels → Metalean.Level ℓ} {d : FieldSig κ} {qs : Subst ζ ℓ κ.nparams n} {args : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)} {field : PosField ζ ℓ n d} {a : IndArgs ζ ℓ n ι} :
    (field_put η ls qs args field).type a = field.type (ι := ⟨κ, fields⟩) ⟨η, ls, qs, fun i => (args i).type (a.subst (Subst.wkN _))⟩ := by
  induction field with
  | const => rfl
  | pi type level field ih =>
    refine congrArg (Expr.forallE type) (ih.trans (congrArg (fun inputs => field.type (ι := ⟨κ, fields⟩) ⟨η, ls, qs.comp Subst.wk, inputs⟩) (funext fun i => ?_)))
    refine Eq.trans ?_ (PosField.type_subst ..).symm
    rw [IndArgs.subst_subst, IndArgs.subst_subst, Subst.wkN_comp_liftN]
  | leaf => rfl
  | input spots =>
    refine Eq.trans ?_ (PosField.type_subst ..).symm
    rw [IndArgs.subst_subst, Subst.wkN_comp_append, IndArgs.subst_id]; rfl
  | nested η' ls' qs' args' is ih =>
    refine congrArg (Expr.ind η' _ ls' qs' · is) (funext fun i => (ih i).trans (congrArg (fun inputs => (args' i).type (ι := ⟨κ, fields⟩) ⟨η, ls, qs.comp (Subst.wkN _), inputs⟩) (funext fun j => ?_)))
    refine Eq.trans ?_ (PosField.type_subst ..).symm
    rw [IndArgs.subst_subst, IndArgs.subst_subst, Subst.wkN_comp_liftN]
/-- What MetaLean finds at a positive field is of the type the words say. -/
theorem seen_owed {o : t.Opening} {η : Head ζ (.inductive o.sig)} (said : o.Said text) (at_ : said.At E η) {case : t.Case} {xs : Subst ζ ℓ (t.fields case) n} (one : o.Positive case) :
    (((said.positive one){levels}).subst (Fin.append (fun p => ps (o.param p)) fun f => xs (o.field f))).type (Branching.args η levels ps) = text.owed o (kinds (itself o text η) levels) levels ps xs one := by
  have whole := owned_is (levels := levels) (ps := ps) (xs := xs) (j := finSumFinEquiv one) said at_
  rw [at_.block] at whole
  have : ∀ other : o.Positive case, other = one → (((said.positive other){levels}).subst (Fin.append (fun p => ps (o.param p)) fun f => xs (o.field f))).type (Branching.args η levels ps) = text.owed o (kinds (itself o text η) levels) levels ps xs other → (((said.positive one){levels}).subst (Fin.append (fun p => ps (o.param p)) fun f => xs (o.field f))).type (Branching.args η levels ps) = text.owed o (kinds (itself o text η) levels) levels ps xs one := by
    rintro _ rfl same; exact same
  exact this (o.positive (finSumFinEquiv one)) (finSumFinEquiv.symm_apply_apply one) whole
namespace Nest
variable {nest : Nest t ζ} {places : ∀ s, nest.Place s}
theorem Place.stands {s : Fin t.sorts} (at_ : nest.Place s) : at_.part.contained.stand = itself at_.part.opening at_.part.contained.words at_.part.head := by cases at_ <;> rfl
variable (stated : nest.Stated places E text) (written : ∀ s, (places s).part.Written E text) (words : text.Right E) (sane : E ⊢ ok)
include stated written sane in
theorem Stated.contained (s : Fin t.sorts) : (places s).part.contained.Stated E text (nest.frames places).stand where
  made := by rw [Place.stands]; exact itself_made (places s).part.said (stated.at_ _) sane
  right := (written s).right
  kind_is := gathered_kind
  made_is := gathered_made
  level := (written s).level
  args := (written s).args
  spots := (written s).spots
  spots_back := (written s).spots_back
include stated in
theorem Stated.given_inputs {b : Fin nest.count} : (fun i => (nest.given b le_rfl levels ps i).type ((Branching.args nest.base.head (nest.base.at_levels levels) (nest.base.given le_rfl levels ps)).subst (Subst.wkN 0))) = (nest.added b).free le_rfl levels ps :=
  funext fun i => (congrArg (fun a : IndArgs ζ ℓ n nest.base.opening.sig => PosField.type a (nest.given b le_rfl levels ps i)) (IndArgs.subst_id _)).trans stated.given_type
include stated in
/-- A type of the block, as a field of the own types, is that type. -/
theorem Stated.whole_type {is : Subst ζ ℓ (t.indices s) n} : ((places s).whole levels ps is).field.type (Branching.args nest.base.head (nest.base.at_levels levels) (nest.base.given le_rfl levels ps)) = kind (nest.frames places).stand levels ps s is := by
  have each : ∀ at_ : nest.Place s, (at_.whole levels ps is).field.type (Branching.args nest.base.head (nest.base.at_levels levels) (nest.base.given le_rfl levels ps)) = kind at_.part.contained.stand (at_.part.contained.at_levels levels) (at_.part.contained.given levels ps) at_.part.contained.sort (at_.part.contained.spots is) := fun at_ => by
    cases at_ with
    | own s =>
      change (Branching.args nest.base.head _ (nest.base.given le_rfl levels ps)).ind s _ = own_kind nest.base.head _ ((nest.base.part s).contained.given levels ps) s _
      rw [Block.given_here (s := s)]; rfl
    | added b s =>
      refine (congrArg (fun inputs => Expr.ind (nest.added b).head s ((nest.added b).at_levels levels) ((nest.added b).kept le_rfl levels ps) inputs fun i => is ((nest.added b).index s i)) stated.given_inputs).trans ?_
      change own_kind (nest.added b).head _ ((nest.added b).given le_rfl levels ps) s _ = own_kind (nest.added b).head _ (((nest.added b).part s).contained.given levels ps) s _
      rw [Block.given_here (s := s)]; rfl
  exact (each _).trans (gathered_kind (c := fun s => (places s).part.contained) (apart := (nest.frames places).apart)).symm
include stated in
/-- And what a case holds there is of the type the other block says. -/
theorem Stated.seen_type {one : Fin (t.cases s)} {held : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ n} {own : Fin (t.holds ⟨s, one⟩)} :
    ((places s).seen levels ps one held own).field.type (Branching.args nest.base.head (nest.base.at_levels levels) (nest.base.given le_rfl levels ps)) =
      (places s).part.contained.words.owed (places s).part.opening (kinds (places s).part.contained.stand ((places s).part.contained.at_levels levels)) ((places s).part.contained.at_levels levels) ((places s).part.contained.given levels ps) (others ((places s).part.contained.holding held)) ((places s).part.seats.seat one own) := by
  suffices ∀ at_ : nest.Place s, (at_.seen levels ps one held own).field.type (Branching.args nest.base.head (nest.base.at_levels levels) (nest.base.given le_rfl levels ps)) = at_.part.contained.words.owed at_.part.opening (kinds at_.part.contained.stand (at_.part.contained.at_levels levels)) (at_.part.contained.at_levels levels) (at_.part.contained.given levels ps) (others (at_.part.contained.holding held)) (at_.part.seats.seat one own) from this _
  intro at_
  cases at_ with
  | own s =>
    refine Eq.trans ?_ (seen_owed (ps := (nest.base.part s).contained.given levels ps) (xs := others ((nest.base.part s).contained.holding held)) nest.base.said stated.base_at (nest.base.seat s one own))
    rw [← Block.given_here (s := s)]; rfl
  | added b s =>
    refine Eq.trans ?_ (seen_owed (ps := ((nest.added b).part s).contained.given levels ps) (xs := others (((nest.added b).part s).contained.holding held)) (nest.added b).said (stated.added_at b) ((nest.added b).seat s one own))
    refine (field_put_type (ι := nest.base.opening.sig)).trans ?_
    refine (congrArg (fun inputs => PosField.type (ι := (nest.added b).opening.sig) ⟨(nest.added b).head, (nest.added b).at_levels levels, (nest.added b).kept le_rfl levels ps, inputs⟩ _) stated.given_inputs).trans ?_
    rw [← Block.given_here (block := nest.added b) (s := s)]; rfl
include stated in
/-- So a value of the block's own types is of the same type in both. -/
theorem Stated.own_type {one : Fin (t.cases s)} {held : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ n} {own : Fin (t.holds ⟨s, one⟩)} :
    text.branch (kinds (nest.frames places).stand levels) levels ps (others held) own = (places s).part.contained.words.owed (places s).part.opening (kinds (places s).part.contained.stand ((places s).part.contained.at_levels levels)) ((places s).part.contained.at_levels levels) ((places s).part.contained.given levels ps) (others ((places s).part.contained.holding held)) ((places s).part.seats.seat one own) := by
  obtain ⟨ranks, is⟩ := stated.holds levels ps ⟨s, one⟩ held own
  rw [← stated.seen_type, is]
  refine Eq.trans ?_ (field_after_type ..).symm
  rw [args_subst, Block.given_subst, show ps.comp (Subst.wkN (t.arms ⟨s, one⟩ own)) = fun p => (ps p).wkN _ from funext fun p => wkN_out, stated.whole_type, Text.branch, arms_are]
  rfl
include stated written words sane in
/-- Place by place what a case holds is of the same type in both, once what stands before it is of its type. -/
theorem Stated.place_same {one : Fin (t.cases s)} {held : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ n} (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (place : Fin ((places s).part.contained.of.size ((places s).part.contained.other one)))
    (early : ∀ before : Fin (t.size ⟨s, one⟩), before.val < place.val → E[Γ] ⊢ held before : (text.entry (nest.frames places).stand levels ⟨s, one⟩ before).subst (Fin.append ps fun earlier => held (earlier.castLE before.isLt.le))) :
    E[Γ] ⊢ (text.entry (nest.frames places).stand levels ⟨s, one⟩ ((places s).part.contained.place one place)).subst (Fin.append ps fun earlier => held (earlier.castLE ((places s).part.contained.place one place).isLt.le)) ≡
      ((places s).part.contained.words.entry (places s).part.contained.stand ((places s).part.contained.at_levels levels) ((places s).part.contained.other one) place).subst (Fin.append ((places s).part.contained.given levels ps) fun earlier => (places s).part.contained.holding held (earlier.castLE place.isLt.le)) typ := by
  have kinded := contained_kinded words fun s => ⟨_, stated.contained written sane s⟩
  have there := stated.contained written sane s
  have given_ := there.given_fits words params
  have place_is := (places s).part.contained.place_is one
  induction place using (measure fun place : Fin ((places s).part.contained.of.size ((places s).part.contained.other one)) => place.val).wf.induction with
  | h place ih =>
  -- the fields before it, here and there
  have fields_ : ∀ field : Fin (t.fields ⟨s, one⟩), (at_field field).val < place.val → E[Γ] ⊢ others held field : text.lies levels ps (others held) field := fun field less => by
    have := early _ less; rwa [entry_field] at this
  have fields_there : ∀ field : Fin ((places s).part.contained.of.fields ((places s).part.contained.other one)), (at_field field).val < place.val → E[Γ] ⊢ others ((places s).part.contained.holding held) field : (places s).part.contained.words.lies ((places s).part.contained.at_levels levels) ((places s).part.contained.given levels ps) (others ((places s).part.contained.holding held)) field := fun field less => by
    have same := ih (at_field field) less fun before less' => early before (by omega)
    have := same.conv (early _ (by rw [place_is]; exact less))
    rwa [entry_field] at this
  have at_place := place_is place
  suffices ∀ q, (places s).part.contained.place one place = q → E[Γ] ⊢ (text.entry (nest.frames places).stand levels ⟨s, one⟩ q).subst (Fin.append ps fun earlier => held (earlier.castLE q.isLt.le)) ≡
      ((places s).part.contained.words.entry (places s).part.contained.stand ((places s).part.contained.at_levels levels) ((places s).part.contained.other one) place).subst (Fin.append ((places s).part.contained.given levels ps) fun earlier => (places s).part.contained.holding held (earlier.castLE place.isLt.le)) typ from this _ rfl
  refine Branching.places (fun field is => ?_) (fun own is => ?_)
  · obtain ⟨f, placed, same⟩ := (written s).field one field
    obtain rfl := ((places s).part.contained.place one).injective (is.trans placed.symm)
    rw [placed] at at_place
    rw [entry_field, entry_field, ← same]
    exact IsType.typeEq ⟨_, lies_typed words params field fun before less => fields_ before (lt_of_lt_of_eq (t.early ⟨s, one⟩ before field less) at_place)⟩
  · have seated := (places s).part.seats.seat_is one own
    obtain rfl := ((places s).part.contained.place one).injective (is.trans seated.symm)
    rw [seated] at at_place
    rw [entry_own]
    have here := branch_same kinded words good params own fun before less => fields_ before (lt_of_lt_of_eq (t.behind ⟨s, one⟩ own before less) at_place)
    rw [stated.own_type] at here
    refine here.trans ?_
    have right_ := here.symm.trans here
    revert fields_there right_
    generalize (places s).part.seats.seat one own = seat
    intro fields_there right_
    cases seat with
    | inl value =>
      have said := entry_field (text := (places s).part.contained.words) (η := (places s).part.contained.stand) (levels := (places s).part.contained.at_levels levels) (ps := (places s).part.contained.given levels ps) (held := (places s).part.contained.holding held) ((places s).part.opening.value value)
      exact (congrArg (TypeEq E Γ _) said.symm).mp right_
    | inr mine =>
      have said := entry_own (text := (places s).part.contained.words) (η := (places s).part.contained.stand) (levels := (places s).part.contained.at_levels levels) (ps := (places s).part.contained.given levels ps) (held := (places s).part.contained.holding held) mine
      refine (congrArg (TypeEq E Γ _) said.symm).mp ?_
      exact (branch_same there.made.toKinded there.right good given_ mine fun before less => fields_there before ((places s).part.contained.of.behind _ mine before less)).symm
/-- The levels and arguments a type is at, given this block's own levels and parameters where so many values stand after them. -/
theorem at_own_levels {c : Contained t ζ s} : c.at_levels Metalean.Level.param = c.levels := funext fun _ => Metalean.Level.inst_id _
theorem given_own {c : Contained t ζ s} {k : Nat} : c.given Metalean.Level.param (fun p => .var (p.castAdd k)) = fun p => (c.args p).wkN k := funext fun p => by
  change Expr.subst (fun p : Fin t.params => .var (p.castAdd k)) ((c.args p){Metalean.Level.param}) = _
  rw [Expr.instL_param, Expr.wkN_eq_subst]; rfl
theorem held_before_own {η : Realised t ζ} {case : t.Case} {count : Nat} {low : count ≤ t.size case} : text.held_before η Metalean.Level.param case .var count low = Contained.before text η case count low :=
  congrArg Ctx.ofEntries (funext fun place => (congrArg (Expr.subst · _) (Subst.liftN_id place.val)).trans (Expr.subst_id _))
include stated written words sane in
/-- So where each type of the block is written as another's at arguments, and holds what it holds there, it is that type. -/
theorem Stated.right (s : Fin t.sorts) : (places s).part.contained.Right E text (nest.frames places).stand := by
  have there := stated.contained written sane s
  have kinded := contained_kinded words fun s => ⟨_, stated.contained written sane s⟩
  have params : E[text.params{Metalean.Level.param}] ⊢ ok := params_right words
  have own := var_fits params
  refine { there with places := fun one place => ?_, ends := fun one => ?_ }
  · have before := held_before_right (case := ⟨s, one⟩) kinded words params own _ ((places s).part.contained.place one place).isLt.le
    have lead := fits_wkN (Ξ := text.held_before (nest.frames places).stand Metalean.Level.param ⟨s, one⟩ .var _ ((places s).part.contained.place one place).isLt.le) own
    have := stated.place_same written words sane before lead place fun early less => sighted_typed before early (by rw [(places s).part.contained.place_is]; exact less)
    rw [held_before_own, Ctx.instL_param, show (fun p : Fin t.params => (Expr.var p : Expr ζ t.levels t.params).wkN ((places s).part.contained.place one place).val) = fun p => .var (p.castAdd _) from funext fun p => Expr.var_wkN _ _, given_own, at_own_levels] at this
    refine (congrArg₂ (fun one other => TypeEq E _ (Expr.subst one _) (Expr.subst other _)) ?_ (congrArg (Fin.append _) (funext fun earlier => ?_))).mp this |> fun this => (congrArg (TypeEq E _ · _) (Expr.subst_id _)).mp this
    · exact (congrArg (Fin.append _) (funext fun earlier => dite_eq_left earlier.isLt)).trans (Fin.append_castAdd_natAdd (f := Expr.var))
    · have less : ((places s).part.contained.place one (earlier.castLE place.isLt.le)).val < ((places s).part.contained.place one place).val := by
        rw [(places s).part.contained.place_is, (places s).part.contained.place_is]; exact earlier.isLt
      refine (dite_eq_left less).trans (congrArg Expr.var (Fin.ext ?_))
      exact congrArg (t.params + ·) ((places s).part.contained.place_is one _)
  · have whole : E[text.whole (nest.frames places).stand Metalean.Level.param ⟨s, one⟩] ⊢ ok := held_at_right kinded words params own
    have fit := var_fits whole
    rw [show (Expr.var : Subst ζ t.levels (t.params + t.size ⟨s, one⟩) _) = Fin.append (fun p => .var (p.castAdd _)) fun place => .var (place.natAdd _) from (Fin.append_castAdd_natAdd (f := Expr.var)).symm] at fit
    obtain ⟨leads, fits⟩ := whole_fits.mp fit
    have lies := kinded.kind_same (targets_fit words leads fits.others)
    have is : kind (nest.frames places).stand Metalean.Level.param (fun p => .var (p.castAdd _)) s (text.targets Metalean.Level.param (fun p => .var (p.castAdd _)) ⟨s, one⟩ (others fun place => .var (place.natAdd _))) = _ := there.kind_is
    rw [(written s).target, given_own, at_own_levels] at is
    exact (congrArg (TypeEq E _ _) is).mp (IsType.typeEq ⟨_, lies⟩)
#print axioms Stated.right
end Nest
end Branching
end Language.Kernel
