/- A world of definitions, laws and opaque values alone, none left without its value, proves no falsehood. -/
import sound
import alone
namespace Language.Kernel
open Metalean
open scoped Metalean.Domain

/-- A world whose constants all stand in an environment of MetaLean without axioms of its own proves no falsehood. -/
theorem consistent_standing {ζ : Sigs} {E : Env ζ} {M : Meanings ζ} {world : World} (since : Env.Prefix ClassicalEnv.E E) (axiomless : since.Forall (¬IsAxiom ·)) (sane : E ⊢ ok) (shut : world.Shut) (stands : ∀ id, Stands E M world id) : ¬ ∃ proof, Typed world .none proof falsehood := by
  rintro ⟨proof, typed⟩
  have proven := (typed.sound shut (fun _ _ _ _ _ _ => stands) sane .nil (given_ := fun _ => (.zero : Metalean.Level 0)) (free := fun _ => .prop) ⟨fun id _ => stands id, fun _ _ _ known => by simp [Hypotheses.none] at known⟩).1
  have m := ClassicalEnv.model.{0}.extend since axiomless sane
  simpa using (m.soundness (m.separates sane) (t := .falseTy) proven ![] .nil).mem
#print axioms consistent_standing

/-- What is given where no function is: nothing gives it a type. -/
def untyped {ζ : Sigs} {ℓ n : Nat} : Expr ζ ℓ n := .app .prop .prop
theorem untyped_is {ζ : Sigs} {E : Env ζ} (sane : E ⊢ ok) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) {A : Expr ζ ℓ n} : ¬ E[Γ] ⊢ untyped : A := fun typed => by
  obtain ⟨_, _, function_, _⟩ := Defeq.app_inv typed
  have e := congrArg unpack (typeValue_eq sane good (Defeq.sort_inv function_))
  simp [value, eval_eq E Γ (.sort _), eval_pi, pi, evaluate] at e

variable {ζ : Sigs} {ℓ n : Nat} {given_ : String → Metalean.Level ℓ}
/-- Only constants are read, as these say. -/
def Meanings.of (constant : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0) : Meanings ζ where
  constant := constant
  number _ := untyped
  text _ := untyped
  projection _ _ {_ _} _ := untyped
  projection_subst := rfl
/-- The reading rests on the constants the term names alone. -/
theorem Term.meant_named {constant constant' : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0} {t : Term} (same : ∀ part ∈ t.named, ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), constant part.1 levels = constant' part.1 levels) :
    ∀ {n : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n}, t.meant (.of constant) given_ free bound = t.meant (.of constant') given_ free bound := by
  induction t with
  | constant id levels => intros; simp only [Term.meant, Meanings.of]; rw [same (id, levels.length) (by simp [Term.named])]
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
  shortcuts : ∀ id kind, ¬ world.shortcut id kind
  truths : world.truths = none
  signs : world.signs = none
  whole : ∀ id declared, world.declared id = some declared → declared.type.frees = [] ∧ ∀ value, declared.kind = .value value → value.frees = []
  each : ∀ id declared, world.declared id = some declared → ∃ law offered, declared.kind.By law offered ∧ Licensed world .none declared law offered ∧ ∀ used, Uses (declared.type :: offered.toList) used → all.Names id used
  /-- no declaration comes back to itself -/
  founded : WellFounded fun used id => all.Names id used
theorem Licensed.wider {larger : World} (within : world.Within larger) {declared : Declared} {law : Bool} {offered : Option Term} (h : Licensed world .none declared law offered) : Licensed larger .none declared law offered where
  owns := h.owns
  typed := let ⟨sort, level, typed, is, zero⟩ := h.typed; ⟨sort, level, typed.wider within, is.wider within, zero⟩
  valued := fun value is => let ⟨given', typed, same⟩ := h.valued value is; ⟨given', typed.wider within, same.wider within⟩
  row := fun operation is => let ⟨text, truth, known, ⟨id, no, _, truths, there⟩, same⟩ := h.row operation is; let ⟨now, there, _⟩ := within.declared there; ⟨text, truth, within.text known, ⟨id, no, now, within.truths truths, there⟩, same.wider within⟩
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
/-- One more declaration, supposed or not, is told of as those before it are. -/
theorem World.Told.with {world : World} {all : Dependences} (told : world.Told all) {id : Int} {declared : Declared} {own : Prop} {law : Bool} {offered : Option Term} (free : world.Free id declared) (by_ : declared.kind.By law offered) (licensed : Licensed world .none declared law offered)
    (apart : ∀ used, Uses (declared.type :: offered.toList) used → ¬ all.Reaches used id) (settled : (world.with id declared).Settled) : (world.with id declared).Told (all.with id ⟨Uses (declared.type :: offered.toList), own⟩) := by
  have within : world.Within (world.with id declared) := World.with_within free
  refine ⟨told.blockless, told.counts, told.texts, told.shortcuts, told.truths, told.signs, fun other known at_ => ⟨(settled.whole.types _ _ at_).bare, fun value kind => (settled.whole.values _ _ _ at_ kind).bare⟩, fun other known at_ => ?_, Dependences.founded_with told.founded apart⟩
  by_cases same : other = id
  · subst same; rw [World.with_here] at at_; cases at_
    exact ⟨law, offered, by_, licensed.wider within, fun used uses => ⟨_, by simp [Dependences.with]; rfl, uses⟩⟩
  · rw [World.with_apart same] at at_
    obtain ⟨law, offered, by_, licensed, names⟩ := told.each _ _ at_
    exact ⟨law, offered, by_, licensed.wider within, fun used uses => by simpa [Dependences.Names, Dependences.with, same] using names used uses⟩
theorem World.CameAlone.told {world : World} {all : Dependences} {waits : Int → Prop} (h : world.CameAlone all waits) : world.Told all := by
  induction h with
  | same => exact ⟨fun _ => rfl, rfl, rfl, fun _ _ => id, rfl, rfl, by simp [World.empty], by simp [World.empty], ⟨fun _ => ⟨_, fun _ names => by simp [Dependences.Names] at names⟩⟩⟩
  | declares _ free _ by_ licensed apart settled ih => exact ih.with free by_ licensed apart settled
  | @promises _ _ _ _ declared _ free _ kind licensed apart settled ih =>
    exact ih.with (law := false) (offered := none) free (kind ▸ .supposed) licensed (fun used ⟨term, among, uses⟩ => apart used (by simp at among; exact among ▸ uses)) settled

/-- The declaration of this id, and the value it was let in with. -/
structure World.Offers (world : World) (all : Dependences) (id : Int) (declared : Declared) (value : Term) : Prop where
  known : world.declared id = some declared
  by_ : ∃ law, declared.kind.By law (some value) ∧ Licensed world .none declared law (some value)
  own : ∀ term ∈ [declared.type, value], ∀ name ∈ term.parameters, name ∈ declared.levels
  names : ∀ used, Uses [declared.type, value] used → all.Names id used
/-- Where nothing is only supposed, each declaration has its value. -/
theorem World.Told.offers {world : World} {all : Dependences} (told : world.Told all) (supposes_nothing : ∀ id declared, world.declared id = some declared → declared.kind ≠ .postulate) {id : Int} {declared : Declared} (known : world.declared id = some declared) :
    ∃ value, world.Offers all id declared value := by
  obtain ⟨law, offered, by_, licensed, names⟩ := told.each _ _ known
  cases offered with
  | some value => exact ⟨value, known, ⟨law, by_, licensed⟩, licensed.owns, names⟩
  | none =>
    have := supposes_nothing _ _ known
    have textless := licensed.row
    generalize declared.kind = kind at by_ this textless
    cases by_ with
    | supposed => exact absurd rfl this
    | texts operation => obtain ⟨_, _, is, _⟩ := textless operation rfl; rw [told.texts] at is; cases is
/-- A value the declaration computes to is the one it was let in with. -/
theorem World.Offers.value_is {world : World} {all : Dependences} {id : Int} {declared : Declared} {value other : Term} (offers : world.Offers all id declared value) (kind : declared.kind = .value other) : other = value := by
  obtain ⟨law, by_, _⟩ := offers.by_; rw [kind] at by_; cases by_; rfl

open Classical in
/-- Each constant read as the value it was let in with, whose own constants are read so before it. -/
noncomputable def World.Told.constants {world : World} {all : Dependences} (told : world.Told all) (ζ : Sigs) : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0 :=
  told.founded.fix (C := fun _ => {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0) fun id earlier {_} levels =>
    if offers : ∃ declared value, world.Offers all id declared value ∧ levels.length = declared.levels.length then
      offers.choose_spec.choose.means (.of fun used {_} levels => if names : all.Names id used then earlier used names levels else .prop) (by_name offers.choose.levels levels) fun _ => .prop
    else untyped
noncomputable abbrev World.Told.meanings {world : World} {all : Dependences} (told : world.Told all) (ζ : Sigs) : Meanings ζ := .of (told.constants ζ)
theorem World.Told.meanings_is {world : World} {all : Dependences} (told : world.Told all) {id : Int} {declared : Declared} {value : Term} (offers : world.Offers all id declared value) {ℓ : Nat} (levels : List (Metalean.Level ℓ)) (long : levels.length = declared.levels.length) :
    ∃ value, world.Offers all id declared value ∧ (told.meanings ζ).constant id levels = value.means (told.meanings ζ) (by_name declared.levels levels) fun _ => .prop := by
  have some_ : ∃ declared value, world.Offers all id declared value ∧ levels.length = declared.levels.length := ⟨_, _, offers, long⟩
  have chosen := some_.choose_spec.choose_spec.1
  have same : some_.choose = declared := Option.some.inj (chosen.known.symm.trans offers.known)
  refine ⟨some_.choose_spec.choose, same ▸ chosen, ?_⟩
  change told.constants ζ id levels = _
  rw [World.Told.constants, WellFounded.fix_eq, dite_eq_left some_]
  have read : by_name some_.choose.levels levels = by_name declared.levels levels := by rw [same]
  refine (congrArg (fun given_ => Term.means _ given_ _ _) read).trans (Term.meant_named fun part among _ _ => by
    rw [dite_eq_left (chosen.names _ ⟨_, by simp, Term.uses_named among⟩)]; rfl)
theorem World.Told.meanings_none {world : World} {all : Dependences} (told : world.Told all) {id : Int} {ℓ : Nat} {levels : List (Metalean.Level ℓ)} (none_ : ¬ ∃ declared value, world.Offers all id declared value ∧ levels.length = declared.levels.length) :
    (told.meanings ζ).constant id levels = untyped := by
  change told.constants ζ id levels = _
  rw [World.Told.constants, WellFounded.fix_eq, dite_eq_right none_]

variable {E : Env ζ}
theorem World.Told.single {world : World} {all : Dependences} (told : world.Told all) {id : Int} : world.single id = none := by simp [World.single, told.blockless id]
theorem World.Told.rests {world : World} {all : Dependences} (told : world.Told all) {t : Term} {id : Int} (is : t.rests world id) : t.uses id := by
  induction t <;> simp_all [Term.rests, Term.uses, told.counts, told.texts] <;> grind
/-- What a declaration's type and value come to is come to from what they name. -/
theorem World.Told.comes {world : World} {all : Dependences} (told : world.Told all) {id : Int} {declared : Declared} {value t : Term} (offers : world.Offers all id declared value) (among : t ∈ [declared.type, value]) {last : Int} (comes : t.Comes world last) :
    ∃ used, all.Names id used ∧ all.Reaches used last := by
  have further {used other last : Int} (reaches : all.Reaches used other) (names : all.Names other last) : all.Reaches used last := by
    induction reaches with
    | here => exact .through names .here
    | through step _ ih => exact .through step (ih names)
  induction comes with
  | named is => exact ⟨_, offers.names _ ⟨t, among, told.rests is⟩, .here⟩
  | brings _ is ih =>
    obtain ⟨used, names, reaches⟩ := ih
    refine ⟨used, names, further reaches ?_⟩
    cases is with
    | type known is => obtain ⟨_, _, _, _, all_names⟩ := told.each _ _ known; exact all_names _ ⟨_, List.mem_cons_self, told.rests is⟩
    | value known kind is => obtain ⟨_, _, by_, _, all_names⟩ := told.each _ _ known; rw [kind] at by_; cases by_; exact all_names _ ⟨_, by simp, told.rests is⟩
    | rule known kind => obtain ⟨_, _, by_, _⟩ := told.each _ _ known; rw [kind] at by_; cases by_
    | case known | owner known | fields known => rw [told.single] at known; cases known
    | counts known => rw [told.counts] at known; cases known
    | shortcut known | signs known => exact absurd known (told.shortcuts _ _)
    | truths _ _ known => rw [told.truths] at known; cases known
    | texts _ _ known => rw [told.texts] at known; cases known
theorem World.Told.shut {world : World} {all : Dependences} (told : world.Told all) (supposes_nothing : ∀ id declared, world.declared id = some declared → declared.kind ≠ .postulate) : world.Shut where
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
  rules := fun _ _ _ known kind => by obtain ⟨_, _, by_, _⟩ := told.each _ _ known; rw [kind] at by_; cases by_
  counting := by simp [told.counts]
  signs := by simp [told.signs]
  truths := by simp [told.truths]
  text := by simp [told.texts]
  singles := by simp [told.single]
/-- Every constant stands in MetaLean, whatever is declared there. -/
theorem World.Told.stands (sane : E ⊢ ok) {world : World} {all : Dependences} (told : world.Told all) (supposes_nothing : ∀ id declared, world.declared id = some declared → declared.kind ≠ .postulate) (id : Int) : Stands E (told.meanings ζ) world id := by
  have shut := told.shut supposes_nothing
  have never {id : Int} {declared : Declared} (known : world.declared id = some declared) : (∃ value, declared.kind = .value value) ∨ declared.kind = .opaque := by
    obtain ⟨_, _, ⟨_, by_, _⟩, _⟩ := told.offers supposes_nothing known
    generalize declared.kind = kind at by_; cases by_ <;> simp
  have takes : Takes E (told.meanings ζ) world := fun _ _ _ known kind => by have := never known; simp [kind] at this
  suffices ∀ last, all.Reaches id last → Stands E (told.meanings ζ) world last from this id .here
  induction told.founded.apply id with
  | intro id _ ih =>
    intro last reaches
    cases reaches with
    | through names rest => exact ih _ names _ rest
    | here =>
      have valued {declared : Declared} (known : world.declared id = some declared) {ℓ : Nat} (levels : List (Metalean.Level ℓ)) (long : levels.length = declared.levels.length) :
          ∃ value, world.Offers all id declared value ∧ (told.meanings ζ).constant id levels = value.means (told.meanings ζ) (by_name declared.levels levels) (fun _ => .prop) ∧ E[#t[]] ⊢ (told.meanings ζ).constant id levels : declared.type.means (told.meanings ζ) (by_name declared.levels levels) fun _ => .prop := by
        obtain ⟨_, offers⟩ := told.offers supposes_nothing known
        obtain ⟨value, offers, is⟩ := told.meanings_is (ζ := ζ) offers levels long
        have holds {t : Term} (among : t ∈ [declared.type, value]) : Holds E (told.meanings ζ) world (by_name declared.levels levels) #t[] (fun _ => .prop) .none t :=
          ⟨fun last comes => let ⟨used, names, reaches⟩ := told.comes offers among comes; ih used names last reaches, fun _ _ _ known => by simp [Hypotheses.none] at known⟩
        obtain ⟨_, _, licensed⟩ := offers.by_
        obtain ⟨_, _, type_typed, _, _⟩ := licensed.typed
        obtain ⟨_, value_typed, same⟩ := licensed.valued value rfl
        obtain ⟨v_, whole, _, backed⟩ := value_typed.sound shut takes sane .nil (holds (by simp))
        obtain ⟨_, g_⟩ := v_.regular
        have t_ := (type_typed.sound shut takes sane .nil (holds (by simp))).1
        refine ⟨value, offers, is, is ▸ ?_⟩
        exact .defeqDF (same.sound shut takes sane .nil whole type_typed.whole ⟨backed, fun _ _ _ known => by simp [Hypotheses.none] at known⟩ (holds (by simp)) g_ t_) v_
      exact {
        long := fun declared known _ _ _ good levels _ typed => by
          by_contra apart
          rw [told.meanings_none (fun ⟨_, _, offers, long⟩ => apart (by cases known.symm.trans offers.known; exact long))] at typed
          exact untyped_is sane good (by simpa [untyped] using typed)
        type := fun _ known _ levels long => let ⟨_, _, _, typed⟩ := valued known levels long; typed
        value := fun _ _ known kind _ levels long => by obtain ⟨_, offers, is, typed⟩ := valued known levels long; rw [offers.value_is kind, ← is]; exact typed
        iota := fun _ _ known kind => by have := never known; simp [kind] at this
        proofs := fun _ _ known kind => by have := never known; simp [kind] at this
        quotient := fun _ _ _ known kind => by have := never known; simp [kind] at this
        joined := fun _ known kind => by have := never known; simp [kind] at this
        compared := fun _ _ _ known kind => by have := never known; simp [kind] at this
        shortcut := fun _ _ known => absurd known (told.shortcuts _ _)
        counts := by simp [told.counts]
        texts := by simp [told.texts]
        single := by simp [told.single]
        part := fun good _ _ _ typed => (untyped_is sane good typed).elim }

/-- No term is a proof of `∀ A: Prop, A` in a world of definitions, laws and opaque values, some of them promised first, where nothing is only supposed: then no promise waits either. -/
theorem consistent_alone {world : World} {all : Dependences} {waits : Int → Prop} (came : world.CameAlone all waits) (supposes_nothing : ∀ id declared, world.declared id = some declared → declared.kind ≠ .postulate) : ¬ ∃ proof, Typed world .none proof falsehood := by
  exact consistent_standing .refl .refl ClassicalEnv.wf₇ (came.told.shut supposes_nothing) (came.told.stands ClassicalEnv.wf₇ supposes_nothing)
#print axioms consistent_alone
end Language.Kernel
