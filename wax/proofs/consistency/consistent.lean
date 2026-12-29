/- A world of definitions, laws and opaque values alone, each naming no level parameter but its own, proves no falsehood. -/
import sound
namespace Language.Kernel
open Metalean

/-- A world as declarations let in one by one make it: the step `declares` of `World.Became` from the empty world, with two premises more, which the rules lack.
    Each declaration names no level parameter but its own; the kernel's `levels_declared` asks that. And no operation on texts is declared, as `Kind.By` lets it have any type. -/
inductive World.CameAlone : World → Dependences → Prop
  | same : World.CameAlone World.empty fun _ => none
  | declares {world : World} {all : Dependences} {id : Int} {declared : Declared} {own : Prop} {law : Bool} {offered : Option Term} : World.CameAlone world all → world.Free id declared → declared.kind.By law offered → Licensed world .none declared.type law offered →
      (∀ used, Uses (declared.type :: offered.toList) used → ¬ all.Reaches used id) → (world.with id declared).Settled →
      (∀ term ∈ declared.type :: offered.toList, ∀ name ∈ term.parameters, name ∈ declared.levels) → (∀ operation, declared.kind ≠ .texts operation) →
      World.CameAlone (world.with id declared) (all.with id ⟨Uses (declared.type :: offered.toList), own⟩)

variable {ζ : Sigs} {ℓ n : Nat} {given_ : String → Metalean.Level ℓ}
/-- The reading rests on the constants the term names alone. -/
theorem Term.meant_named {M M' : Meanings ζ} {t : Term} (same : ∀ part ∈ t.named, ∀ {ℓ : Nat} (levels : Nat → Metalean.Level ℓ), M part.1 levels = M' part.1 levels) :
    ∀ {n : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n}, t.meant M given_ free bound = t.meant M' given_ free bound := by
  induction t with
  | constant id levels => intros; simp only [Term.meant]; rw [same (id, levels.length) (by simp [Term.named])]
  | lambda _ _ ih jh | pi _ _ ih jh | apply _ _ ih jh => intros; simp only [Term.meant, ih fun _ is => same _ (List.mem_append_left _ is), jh fun _ is => same _ (List.mem_append_right _ is)]
  | letIn _ _ _ ih jh kh =>
    intros; simp only [Term.meant, ih fun _ is => same _ (List.mem_append_left _ (List.mem_append_left _ is)), jh fun _ is => same _ (List.mem_append_left _ (List.mem_append_right _ is)), kh fun _ is => same _ (List.mem_append_right _ is)]
  | _ => intros; rfl
theorem Term.uses_named {t : Term} {part : Int × Nat} (is : part ∈ t.named) : t.uses part.1 := by
  induction t <;> simp_all [Term.named, Term.uses] <;> grind
theorem Fit.bare {world : World} {t : Term} : ∀ {depth : Nat}, Fit world [] depth t → t.frees = [] := by
  induction t with
  | free id => intro depth ⟨type, is⟩; simp only [typedBy] at is; split at is <;> simp_all
  | lambda _ _ ih jh | pi _ _ ih jh | apply _ _ ih jh => intro depth ⟨a, b⟩; simp [Term.frees, ih a, jh b]
  | letIn _ _ _ ih jh kh => intro depth ⟨a, b, c⟩; simp [Term.frees, ih a, jh b, kh c]
  | projection _ _ _ ih => intro depth ⟨_, a⟩; exact ih a
  | _ => intros; rfl

/-- What a world let in one declaration after the other keeps of each: how it was licensed, said of the world as it is now, and what it names. -/
structure World.Told (world : World) (all : Dependences) : Prop where
  blockless : ∀ id, world.block id = none
  counts : world.counting = none
  texts : world.text = none
  whole : ∀ id declared, world.declared id = some declared → declared.type.frees = [] ∧ ∀ value, declared.kind = .value value → value.frees = []
  each : ∀ id declared, world.declared id = some declared → ∃ law offered, declared.kind.By law offered ∧ Licensed world .none declared.type law offered ∧ (∀ operation, declared.kind ≠ .texts operation) ∧
    (∀ term ∈ declared.type :: offered.toList, ∀ name ∈ term.parameters, name ∈ declared.levels) ∧ ∀ used, Uses (declared.type :: offered.toList) used → all.Names id used
  /-- no declaration comes back to itself -/
  founded : WellFounded fun used id => all.Names id used
theorem Licensed.wider {larger : World} (within : world.Within larger) {type : Term} {law : Bool} {offered : Option Term} (h : Licensed world .none type law offered) : Licensed larger .none type law offered where
  typed := let ⟨sort, level, typed, is, zero⟩ := h.typed; ⟨sort, level, typed.wider within, is.wider within, zero⟩
  valued := fun value is => let ⟨given', typed, same⟩ := h.valued value is; ⟨given', typed.wider within, same.wider within⟩
/-- A declaration none of whose names comes to it leaves no circle. -/
theorem Dependences.founded_with {all : Dependences} {id : Int} {one : Dependence} (founded : WellFounded fun used id => all.Names id used) (apart : ∀ used, one.names used → ¬ all.Reaches used id) : WellFounded fun used other => (all.with id one).Names other used := by
  have still {other used : Int} (not : other ≠ id) (names : (all.with id one).Names other used) : all.Names other used := by simpa [Dependences.Names, Dependences.with, not] using names
  have away : ∀ other, ¬ all.Reaches other id → Acc (fun used other => (all.with id one).Names other used) other := fun other => by
    induction founded.apply other with
    | intro other _ ih =>
      intro never
      have not : other ≠ id := fun same => never (same ▸ .here)
      exact ⟨_, fun used names => ih used (still not names) fun reaches => never (.through (still not names) reaches)⟩
  have here : Acc (fun used other => (all.with id one).Names other used) id := ⟨_, fun used names => away used (apart used (by simpa [Dependences.Names, Dependences.with] using names))⟩
  refine ⟨fun other => ?_⟩
  induction founded.apply other with
  | intro other _ ih =>
    by_cases same : other = id
    · exact same ▸ here
    · exact ⟨_, fun used names => ih used (still same names)⟩
theorem World.CameAlone.told {world : World} {all : Dependences} (h : world.CameAlone all) : world.Told all := by
  induction h with
  | same => exact ⟨fun _ => rfl, rfl, rfl, by simp [World.empty], by simp [World.empty], ⟨fun _ => ⟨_, fun _ names => by simp [Dependences.Names] at names⟩⟩⟩
  | @declares world all id declared own law offered _ free by_ licensed apart settled own_levels textless ih =>
    have within : world.Within (world.with id declared) := World.with_within free
    refine ⟨ih.blockless, ih.counts, ih.texts, fun other known at_ => ⟨(settled.whole.types _ _ at_).bare, fun value kind => (settled.whole.values _ _ _ at_ kind).bare⟩, fun other known at_ => ?_, Dependences.founded_with ih.founded apart⟩
    by_cases same : other = id
    · subst same; rw [World.with_here] at at_; cases at_
      exact ⟨law, offered, by_, licensed.wider within, textless, own_levels, fun used uses => ⟨_, by simp [Dependences.with]; rfl, uses⟩⟩
    · rw [World.with_apart same] at at_
      obtain ⟨law, offered, by_, licensed, textless, own_levels, names⟩ := ih.each _ _ at_
      exact ⟨law, offered, by_, licensed.wider within, textless, own_levels, fun used uses => by simpa [Dependences.Names, Dependences.with, same] using names used uses⟩

/-- The declaration of this id, and the value it was let in with. -/
structure World.Offers (world : World) (all : Dependences) (id : Int) (declared : Declared) (value : Term) : Prop where
  known : world.declared id = some declared
  by_ : ∃ law, declared.kind.By law (some value) ∧ Licensed world .none declared.type law (some value)
  own : ∀ term ∈ [declared.type, value], ∀ name ∈ term.parameters, name ∈ declared.levels
  names : ∀ used, Uses [declared.type, value] used → all.Names id used
/-- Where nothing is only supposed, each declaration has its value. -/
theorem World.Told.offers {world : World} {all : Dependences} (told : world.Told all) (supposes_nothing : ∀ id declared, world.declared id = some declared → declared.kind ≠ .postulate) {id : Int} {declared : Declared} (known : world.declared id = some declared) :
    ∃ value, world.Offers all id declared value := by
  obtain ⟨law, offered, by_, licensed, textless, own, names⟩ := told.each _ _ known
  cases offered with
  | some value => exact ⟨value, known, ⟨law, by_, licensed⟩, own, names⟩
  | none =>
    have := supposes_nothing _ _ known
    generalize declared.kind = kind at by_ this textless
    cases by_ with
    | supposed => exact absurd rfl this
    | texts operation => exact absurd rfl (textless operation)
/-- A value the declaration computes to is the one it was let in with. -/
theorem World.Offers.value_is {world : World} {all : Dependences} {id : Int} {declared : Declared} {value other : Term} (offers : world.Offers all id declared value) (kind : declared.kind = .value other) : other = value := by
  obtain ⟨law, by_, _⟩ := offers.by_; rw [kind] at by_; cases by_; rfl

open Classical in
/-- Each constant read as the value it was let in with, whose own constants are read so before it. -/
noncomputable def World.Told.meanings {world : World} {all : Dependences} (told : world.Told all) (ζ : Sigs) : Meanings ζ :=
  told.founded.fix (C := fun _ => {ℓ : Nat} → (Nat → Metalean.Level ℓ) → Expr ζ ℓ 0) fun id earlier {_} levels =>
    if offers : ∃ declared value, world.Offers all id declared value then
      offers.choose_spec.choose.means (fun used {_} levels => if names : all.Names id used then earlier used names levels else .prop) (fun name => levels (offers.choose.levels.idxOf name)) fun _ => .prop
    else .prop
theorem World.Told.meanings_is {world : World} {all : Dependences} (told : world.Told all) {id : Int} {declared : Declared} {value : Term} (offers : world.Offers all id declared value) :
    ∃ value, world.Offers all id declared value ∧ ∀ {ℓ : Nat} (levels : Nat → Metalean.Level ℓ), told.meanings ζ id levels = value.means (told.meanings ζ) (fun name => levels (declared.levels.idxOf name)) fun _ => .prop := by
  have some_ : ∃ declared value, world.Offers all id declared value := ⟨_, _, offers⟩
  have chosen := some_.choose_spec.choose_spec
  have same : some_.choose = declared := Option.some.inj (chosen.known.symm.trans offers.known)
  refine ⟨some_.choose_spec.choose, same ▸ chosen, fun levels => ?_⟩
  rw [World.Told.meanings, WellFounded.fix_eq, dite_eq_left some_, congrArg Declared.levels same]
  refine Term.meant_named fun part among _ _ => ?_
  rw [dite_eq_left (chosen.names _ ⟨_, by simp, Term.uses_named among⟩)]

variable {E : Env ζ}
/-- What a declaration's type and value come to is come to from what they name. -/
theorem World.Told.comes {world : World} {all : Dependences} (told : world.Told all) {id : Int} {declared : Declared} {value t : Term} (offers : world.Offers all id declared value) (among : t ∈ [declared.type, value]) {last : Int} (comes : t.Comes world last) :
    ∃ used, all.Names id used ∧ all.Reaches used last := by
  have further {used other last : Int} (reaches : all.Reaches used other) (names : all.Names other last) : all.Reaches used last := by
    induction reaches with
    | here => exact .through names .here
    | through step _ ih => exact .through step (ih names)
  induction comes with
  | named is => exact ⟨_, offers.names _ ⟨t, among, is⟩, .here⟩
  | type _ known is ih =>
    obtain ⟨used, names, reaches⟩ := ih; obtain ⟨_, _, _, _, _, _, all_names⟩ := told.each _ _ known
    exact ⟨used, names, further reaches (all_names _ ⟨_, List.mem_cons_self, is⟩)⟩
  | value _ known kind is ih =>
    obtain ⟨used, names, reaches⟩ := ih; obtain ⟨_, _, by_, _, _, _, all_names⟩ := told.each _ _ known
    rw [kind] at by_; cases by_
    exact ⟨used, names, further reaches (all_names _ ⟨_, by simp, is⟩)⟩
theorem World.Told.plain {world : World} {all : Dependences} (told : world.Told all) (supposes_nothing : ∀ id declared, world.declared id = some declared → declared.kind ≠ .postulate) : world.Plain where
  blockless := told.blockless
  counts := told.counts
  texts := told.texts
  kinds := fun other known at_ => by
    obtain ⟨_, _, ⟨law, by_, _⟩, _, _⟩ := told.offers supposes_nothing at_
    generalize known.kind = kind at by_; cases by_ <;> simp
  types := fun other known at_ => by
    obtain ⟨_, _, ⟨_, _, licensed⟩, own, _⟩ := told.offers supposes_nothing at_
    obtain ⟨_, _, typed, _, _⟩ := licensed.typed
    exact ⟨typed.whole, (told.whole _ _ at_).1, own _ (by simp)⟩
  values := fun other known v at_ kind => by
    obtain ⟨value, offers⟩ := told.offers supposes_nothing at_
    obtain rfl := offers.value_is kind
    obtain ⟨_, _, licensed⟩ := offers.by_
    obtain ⟨_, typed, _⟩ := licensed.valued _ rfl
    exact ⟨typed.whole, (told.whole _ _ at_).2 _ kind, offers.own _ (by simp)⟩
/-- Every constant stands in MetaLean, whatever is declared there. -/
theorem World.Told.stands (sane : E ⊢ ok) {world : World} {all : Dependences} (told : world.Told all) (supposes_nothing : ∀ id declared, world.declared id = some declared → declared.kind ≠ .postulate) (id : Int) : Stands E (told.meanings ζ) world id := by
  have plain := told.plain supposes_nothing
  suffices ∀ last, all.Reaches id last → Stands E (told.meanings ζ) world last from this id .here
  induction told.founded.apply id with
  | intro id _ ih =>
    intro last reaches
    cases reaches with
    | through names rest => exact ih _ names _ rest
    | here =>
      refine ⟨fun declared known {ℓ} levels => ?_, fun declared v known kind {ℓ} levels => ?_⟩
      · obtain ⟨_, offers⟩ := told.offers supposes_nothing known
        obtain ⟨value, offers, is⟩ := told.meanings_is (ζ := ζ) offers
        have holds {t : Term} (among : t ∈ [declared.type, value]) : Holds E (told.meanings ζ) world (fun name => levels (declared.levels.idxOf name)) #t[] (fun _ => .prop) .none t :=
          ⟨fun last comes => let ⟨used, names, reaches⟩ := told.comes offers among comes; ih used names last reaches, fun _ _ _ known => by simp [Hypotheses.none] at known⟩
        obtain ⟨_, _, licensed⟩ := offers.by_
        obtain ⟨_, _, type_typed, _, _⟩ := licensed.typed
        obtain ⟨_, value_typed, same⟩ := licensed.valued value rfl
        obtain ⟨v_, whole, _, backed⟩ := value_typed.sound plain sane .nil (holds (by simp))
        obtain ⟨_, g_⟩ := v_.regular
        have t_ := (type_typed.sound plain sane .nil (holds (by simp))).1
        rw [is]
        exact .defeqDF (same.sound plain sane .nil whole type_typed.whole ⟨backed, fun _ _ _ known => by simp [Hypotheses.none] at known⟩ (holds (by simp)) g_ t_) v_
      · obtain ⟨_, offers⟩ := told.offers supposes_nothing known
        obtain ⟨value, offers, is⟩ := told.meanings_is (ζ := ζ) offers
        rw [offers.value_is kind]; exact is levels

/-- No term is a proof of `∀ A: Prop, A` in a world of definitions, laws and opaque values where nothing is only supposed. -/
theorem consistent_alone {world : World} {all : Dependences} (came : world.CameAlone all) (supposes_nothing : ∀ id declared, world.declared id = some declared → declared.kind ≠ .postulate) : ¬ ∃ proof, Typed world .none proof falsehood := by
  rintro ⟨proof, typed⟩
  have told := came.told
  have holds : Holds ClassicalEnv.E (told.meanings _) world (ℓ := 0) (fun _ => .zero) #t[] (fun _ => .prop) .none proof :=
    ⟨fun id _ => told.stands ClassicalEnv.wf₇ supposes_nothing id, fun _ _ _ known => by simp [Hypotheses.none] at known⟩
  have proven := (typed.sound (told.plain supposes_nothing) ClassicalEnv.wf₇ .nil holds).1
  have m := ClassicalEnv.model.{0}
  simpa using (m.soundness (m.separates ClassicalEnv.wf₇) (t := .falseTy) proven ![] .nil).mem
#print axioms consistent_alone
end Language.Kernel
