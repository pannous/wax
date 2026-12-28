/- Strict positivity: the kernel's `positive`. -/
import occurring
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site}

theorem Frame.Positive.later {frame : Frame} {before after : Hypotheses} {field : Term} {yes : Bool} (h : frame.Positive world before field yes) (more : Later before after) : frame.Positive world after field yes := by
  induction h with
  | without same without => exact .without (same.later more) without
  | is same names => exact .is (same.later more) names
  | function same without known fresh _ ih => exact .function (same.later more) without (more known) (fresh.later more) ih

theorem Beside.supposed {type : Term} {x : Value} (binder : String) {state : State} (h : Beside world types s held state.objects) (hx : Held ((s.by held).seen state.objects) type x) (fits : Fit world types 0 type) :
    Calls exported (key% "hypothesis (Checker, text, Term) -> Term") [.object s.checker, .text binder, x] state (ComesBeside world types s held state fun types' objects value =>
      ∃ id, typedBy types id = Option.none ∧ Varies objects id value ∧ Fit world types' 0 (.free id) ∧ typedBy types' id = some type ∧ ∀ terms : List Term, (∀ term ∈ terms, term.Known types) → Fresh (typedBy types') id type terms) :=
  h.goes fun places stands sees => hypothesis_varies (s := s.with places) binder stands (hx.seen sees) fits
theorem Beside.placed {body value : Term} {b v : Value} {state : State} (h : Beside world types s held state.objects) (closed : value.loose = 0)
    (hb : Held ((s.by held).seen state.objects) body b) (hv : Held ((s.by held).seen state.objects) value v) :
    Calls exported (key% "instantiated (Term, Term) -> Term") [b, v] state (ComesBeside world types s held state fun _ => (Held · (body.placed [value] 0))) :=
  h.goes fun places stands sees => instantiated_comes (s := s.with places) stands closed (hb.seen sees) (hv.seen sees)

/-- What `positive` finds of a field. -/
def Allowed (frame : Frame) (world : World) (field : Term) (types : List Term) (_ : List Object) (value : Value) : Prop := ∃ yes, value = .truth yes ∧ frame.Positive world (typedBy types) field yes
theorem positive_goes {frame : Frame} {b : Nat} {fields : List (String × Value)} {name : String} : ∀ (depth : Nat), Below world depth → ∀ {types : List Term} {field : Term} {x : Value} {state : State},
    Beside world types s held state.objects → (b, .record "BlockCheck" fields) ∈ held → state.globals = s.shared → Checks s frame ((s.by held).seen state.objects) fields → Held ((s.by held).seen state.objects) field x → Fit world types 0 field →
    Calls (checking depth) (key% "positive (BlockCheck, Term, text) -> bool") [.object b, x, .text name] state (ComesBeside world types s held state (Allowed frame world field)) := by
  intro depth
  induction depth using Nat.strongRecOn with | _ depth ih => ?_
  intro less types field x state h at_ shares checks hx fits
  refine Calls.right (function := function% "positive (BlockCheck, Term, text) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  have parts {types' : List Term} {objects : List Object} (is : Beside world types' s held objects) := fun name locals => part_is (is.is at_) (State.mk locals state.globals objects state.world) name rfl
  obtain ⟨q, types_is, types_⟩ := checks.types
  straight [parts h, checks.checker]
  onward Beside.computed (state := State.mk _ _ _ _) (by exact h) (less depth (by omega)) (by exact shares) (by exact hx) fits
  rintro t _ ⟨types1, objects1, rfl, since1, h1, type, ht, computes⟩
  straight [parts h1, types_is]
  onward holds_is depth (State.mk _ _ _ _) (by exact ht.seen hide_sees) (by exact (types_.seen since1.sees).seen hide_sees)
  rintro _ _ ⟨yes, more, rfl, rfl, without⟩
  obtain ⟨since2, h2⟩ := h1.makes more
  straight [↓(inverted _).calls]
  refine ⟨fun no => ⟨types1, since1.then since2, h2, false, rfl, .without (since2.onward computes.1) (without no)⟩, fun _ => ?_⟩
  have ht2 := ht.seen since2.sees
  have fits2 := since2.fits computes.2
  have since' := since1.then since2
  obtain ⟨shape, shaped, reads, -⟩ := held_reads ht2
  have reads := fun locals => reads (State.mk locals state.globals (objects1 ++ more) state.world) hide_sees
  have here := (checks.seen since'.sees).seen hide_sees
  cases type with
  | pi domain body =>
    obtain ⟨binder, y, z, rfl, hy, hz⟩ := shaped
    straight [reads, parts h2, types_is]
    onward holds_is depth (State.mk _ _ _ _) (by exact hy.seen hide_sees) (by exact (types_.seen since'.sees).seen hide_sees)
    rintro _ _ ⟨takes, more', rfl, rfl, without'⟩
    obtain ⟨since3, h3⟩ := h2.makes more'
    have since'' := since'.then since3
    straight []
    refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun no => ?_⟩
    straight [parts h3, checks.checker]
    onward Beside.supposed binder (state := State.mk _ _ _ _) (by exact h3) (by exact hy.seen since3.sees) (since3.fits fits2.1)
    rintro v _ ⟨types4, objects4, rfl, since4, h4, id, new, varies, free, known, fresh⟩
    straight []
    onward Beside.placed (state := State.mk _ _ _ _) (by exact h4) rfl (by exact hz.seen (since3.then since4).sees) (by exact varies.held)
    rintro w _ ⟨types5, objects5, rfl, since5, h5, hw⟩
    have last := (since3.then since4).then since5
    straight []
    ending ih depth (by omega) (less.under (by omega)) (state := State.mk _ _ _ _) (by exact h5) at_ (by exact shares) (by exact checks.seen (since'.then last).sees) (by exact hw)
      (Fit.placed (values := [.free id]) (by simpa using since5.fits free) (by simpa using last.fits fits2.2))
    rintro _ _ ⟨types6, objects6, rfl, since6, h6, yes', rfl, positive⟩
    have onto := since5.then since6
    exact ⟨types6, _, rfl, since'.then (last.then since6), h6, yes', rfl,
      .function ((last.then since6).onward (since2.onward computes.1)) (without' no) (onto.extends known) ((fresh [body] (by simpa using (since3.fits fits2.2).known)).later onto.extends) positive⟩
  | _ =>
    first
      | (simp only [Shaped] at shaped; subst shaped)
      | obtain ⟨_, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
    straight [reads]
    onward occurrence_is depth (State.mk _ _ _ _) (by exact h2.is at_) (by exact here) (by exact ht2.seen hide_sees)
    rintro _ _ ⟨more', rfl, found⟩
    obtain ⟨since3, h3⟩ := h2.makes more'
    rcases found with rfl | ⟨place, indices, rfl, names⟩
    · straight [↓(same_ints _ _).calls]
      exact ⟨refused_never (by rfl), by easily⟩
    · straight [↓(same_ints _ _).calls]
      exact ⟨fun no => absurd no (by omega), fun _ => ⟨types1, since'.then since3, h3, true, rfl, .is ((since2.then since3).onward computes.1) names⟩⟩
rests_on positive_goes
end Language.Kernel
