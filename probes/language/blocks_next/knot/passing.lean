/- A type or a case given the parameters of its block: the kernel's `parameters_passed`. -/
import entering_blocks
import beside
import opened
import multiplying
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site}

theorem Takes.later {before after : Hypotheses} {term rest : Term} {keys : List Int} (h : Takes world before term keys rest) (more : Later before after) : Takes world after term keys rest := by
  induction h with
  | rest => exact .rest
  | next typed same _ ih => exact .next (typed.later more) (same.later more) ih
/-- One variable more. -/
theorem Takes.more {hypotheses : Hypotheses} {term domain body type : Term} {keys : List Int} {key : Int} (h : Takes world hypotheses term keys (.pi domain body)) (typed : Typed world hypotheses (.free key) type) (same : Equal world hypotheses domain type) :
    Takes world hypotheses term (keys ++ [key]) (body.read key) := by
  generalize is : Term.pi domain body = rest at h
  induction h with
  | rest => subst is; exact .next typed same .rest
  | next typed' same' _ ih => exact .next typed' same' (ih is)
theorem AllHeld.one {objects : List Object} {term : Term} {item : Value} {address : Nat} (there : objects[address]? = some (.list [item])) (h : Held objects term item) : AllHeld objects [term] (.object address) :=
  ⟨address, [item], rfl, there, rfl, fun place term' is => by
    cases place with
    | zero => obtain rfl : term = term' := by simpa using is
              exact ⟨item, rfl, h⟩
    | succ _ => simp at is⟩

theorem Term.under_none (term : Term) : term.under 0 = term := by cases term <;> rfl
/-- A function type given its first argument. -/
theorem Beside.argued {domain body value : Term} {c list : Value} {state : State} (h : Beside world types s held state.objects) (closed : value.loose = 0)
    (hc : Held ((s.by held).seen state.objects) (.pi domain body) c) (hv : AllHeld ((s.by held).seen state.objects) [value] list) :
    Calls exported (key% "after_arguments (Term, list<Term>) -> Term") [c, list] state (ComesBeside world types s held state fun _ objects made => Held objects (body.placed [value] 0) made) :=
  h.goes fun places stands sees => stands.makes (by
    have := after_arguments_is (callee := .pi domain body) (values := [value]) (state.hiding (s.with places).own) (by simpa using closed) (hc.seen sees) (hv.seen sees)
    simpa only [List.length_singleton, Term.under, Term.under_none] using this) fun sees held => held.seen sees
/-- The block's check, as the kernel keeps it: its checker, a variable for each of its types, and those of its parameters. -/
structure Enters (s : Site) (keys parameters : List Int) (objects : List Object) (fields : List (String × Value)) : Prop where
  checker : fields.lookup "c" = some (.object s.checker)
  parameters : ∃ p, fields.lookup "parameters" = some p ∧ Variables objects parameters p
  types : ∃ p, fields.lookup "types" = some p ∧ Variables objects keys p
theorem Enters.seen {keys parameters : List Int} {objects others : List Object} {fields : List (String × Value)} (sees : Sees objects others) (h : Enters s keys parameters objects fields) : Enters s keys parameters others fields :=
  ⟨h.checker, let ⟨p, is, held⟩ := h.parameters; ⟨p, is, held.seen sees⟩, let ⟨p, is, held⟩ := h.types; ⟨p, is, held.seen sees⟩⟩
/-- And what the headers told of it: the level its types lie in, and how many indices each takes. -/
structure Checks (s : Site) (frame : Frame) (objects : List Object) (fields : List (String × Value)) : Prop extends Enters s frame.types frame.parameters objects fields where
  level : fields.lookup "level" = some frame.level.held
  indices : ∃ p, fields.lookup "indices" = some p ∧ Items objects (frame.indices.map fun (count : Nat) => .int count) p
theorem Checks.seen {frame : Frame} {objects others : List Object} {fields : List (String × Value)} (sees : Sees objects others) (h : Checks s frame objects fields) : Checks s frame others fields :=
  ⟨h.toEnters.seen sees, h.level, let ⟨p, is, held⟩ := h.indices; ⟨p, is, held.seen sees⟩⟩

macro "passed% " name:str : term => `(variable% $name ∈ "parameters_passed (BlockCheck, Term, text, text) -> Term")
/-- What stands in the loop: the type given the parameters so far. -/
def Passing (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (b : Nat) (keys : List Int) (term : Term) (list : Nat) (state : State) (done : Nat) (now : State) : Prop := 
  ∃ types' objects' after value, Since world types (s.by held) state.objects types' objects' ∧ Beside world types' s held objects' ∧ now.objects = objects' ∧ now.globals = state.globals ∧ now.world = state.world ∧
      now.read (variable% "held·" 0 ∈ "parameters_passed (BlockCheck, Term, text, text) -> Term") = some (.object list) ∧ now.read (passed% "b") = some (.object b) ∧ now.read (passed% "rest") = some value ∧
      Held ((s.by held).seen objects') after value ∧ Fit world types' 0 after ∧ Takes world (typedBy types') term (keys.take done) after
theorem parameters_passed_goes (depth : Nat) (less : Below world depth) {keys parameters : List Int} {b : Nat} {fields : List (String × Value)} {term : Term} {x : Value} {name rule : String} {state : State}
    (h : Beside world types s held state.objects) (at_ : (b, .record "BlockCheck" fields) ∈ held) (shares : state.globals = s.shared) (enters : Enters s keys parameters ((s.by held).seen state.objects) fields)
    (known : ∀ key ∈ parameters, ∃ type, typedBy types key = some type) (hx : Held ((s.by held).seen state.objects) term x) (fits : Fit world types 0 term) :
    Calls (checking depth) (key% "parameters_passed (BlockCheck, Term, text, text) -> Term") [.object b, x, .text name, .text rule] state
      (ComesBeside world types s held state fun types' objects value => ∃ after, Held objects after value ∧ Fit world types' 0 after ∧ Takes world (typedBy types') term parameters after) := by
  have walks (value : Value) : Gives exported (key% "walked (list<Term>) -> list<Term>") [value] value := by word_does []
  obtain ⟨p, parameters_is, list, items, rfl, there, long, each⟩ := enters.parameters
  have parts {types' : List Term} {objects : List Object} (is : Beside world types' s held objects) := part_is (is.is at_)
  refine Calls.right (function := function% "parameters_passed (BlockCheck, Term, text, text) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [fun name locals => parts h (State.mk locals state.globals state.objects state.world) name rfl, parameters_is, ↓(walks _).calls]
  refine (term_list_count _ (by exact hide_sees there (by nofun)) _).mpr ?_
  refine ⟨_, rfl, Meets.times (fun done now => Passing world types s held b parameters term list state done now) _ rfl ?_
      ⟨types, _, term, x, .here h.stands, h, rfl, rfl, rfl, by reads, by reads, by reads, hx, fits, .rest⟩ ?_⟩
  · rintro done ⟨locals, _, _, _⟩ within ⟨types1, objects1, after, value, since1, h1, rfl, rfl, rfl, held_is, b_is, rest_is, holds, fits1, takes⟩
    turning [held_is, b_is, rest_is]
    onward term_list_item _ _ (by exact hide_sees (since1.sees there (by nofun)) (by nofun))
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega] at item_at
    have few : done < parameters.length := by omega
    obtain ⟨other, at_, varies⟩ := each done parameters[done] (List.getElem?_eq_getElem few)
    cases item_at.symm.trans at_
    have varies' := varies.seen since1.sees
    have named : Fit world types1 0 (.free parameters[done]) := let ⟨_, is⟩ := known _ (List.getElem_mem few); ⟨_, since1.extends is⟩
    turning [held_is, b_is, rest_is]
    onward binder_domain_is (State.mk _ _ _ _) hide_sees (by exact holds)
    rintro domain_ _ ⟨rfl, rfl | ⟨domain, body, rfl, hd⟩⟩
    · turning [held_is, b_is, rest_is, ↓term_absent.calls]
      exact ⟨refused_never (by rfl), by easily⟩
    obtain ⟨d, rfl⟩ := hd.address
    turning [held_is, b_is, rest_is, parts h1, List.lookup, enters.checker, ↓(term_there _).calls]
    turning [held_is, b_is, rest_is, parts h1, List.lookup, enters.checker, read_made, write_made]
    onward Beside.typed (state := State.mk _ _ _ _) (by exact h1) (less depth (by omega)) (by exact shares) (by exact varies'.held) named
    rintro t _ ⟨types2, objects2, rfl, since2, h2, type, ht, typed, fits2⟩
    turning [held_is, b_is, rest_is, parts h2, List.lookup, enters.checker]
    onward Beside.equal (state := State.mk _ _ _ _) (by exact h2) (less depth (by omega)) (by exact shares) (by exact hd.seen since2.sees) (by exact ht) (since2.fits fits1.1) fits2
    rintro _ _ ⟨types3, objects3, rfl, since3, h3, alike, rfl, equal⟩
    turning [held_is, b_is, rest_is, ↓(inverted _).calls]
    refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun yes => ?_⟩
    have equal := equal (by simpa using yes)
    obtain ⟨since4, h4⟩ := h3.makes [.list [item]]
    have ours := h3.stands.sees_new (more := [.list [item]]) (object := .list [item]) (Nat.le_refl _) (by simp)
    have more := (since2.then since3).then since4
    have rest_reads : ∀ objects, (State.mk locals state.globals objects state.world).read (passed% "rest") = some value := fun _ => rest_is
    turning [held_is, b_is, rest_reads, read_made, write_made]
    onward Beside.argued (value := .free parameters[done]) (state := State.mk _ _ _ _) (by exact h4) (by rfl) (by exact holds.seen more.sees) (AllHeld.one (by exact ours) (by exact varies'.held.seen more.sees))
    rintro next _ ⟨types5, objects5, rfl, since5, h5, hn⟩
    have onto := more.then since5
    turning []
    exact ⟨⟨types5, objects5, _, next, since1.then onto, h5, rfl, rfl, rfl, by carried held_is, by carried b_is, by simp [State.read, State.write, lookup_replaced], hn,
      Fit.placed (values := [.free parameters[done]]) (by simpa using onto.fits named) (onto.fits fits1.2), by
        rw [← List.take_append_getElem few]
        exact (takes.later onto.extends).more (((since3.then since4).then since5).typed typed) ((since4.then since5).later equal)⟩,
      by simp [State.read, State.write, lookup_replaced], by simp [State.read, State.write, lookup_replaced, limitOf]⟩
  · rintro ⟨locals, _, _, _⟩ ⟨types1, objects1, after, value, since1, h1, rfl, rfl, rfl, held_is, b_is, rest_is, holds, fits1, takes⟩
    turning [rest_is]
    exact ⟨types1, since1, h1, after, holds, fits1, by rwa [long, List.take_length] at takes⟩
rests_on parameters_passed_goes
end Language.Kernel
