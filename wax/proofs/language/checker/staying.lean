/- Which variables a term's parts name: binders and what they lead to stay inside the variables given with their own. -/
import recursing
import reducing
import fitting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
variable {world : World} {hypotheses : Hypotheses} {some_ other_ : Int → Prop} {term rest : Term} {entered more : List (Int × Term)}

/-- These variables, and the keys of these binders. -/
def or_those (some_ : Int → Prop) (entered : List (Int × Term)) : Int → Prop := fun id => id ∈ entered.map (·.1) ∨ some_ id
/-- Each binder's type names no more than the variables given and the binders before it, and what is left no more than those and all of them. -/
def Stays (some_ : Int → Prop) : List (Int × Term) → Term → Prop
  | [], rest => Inside some_ rest
  | one :: more, rest => Inside some_ one.2 ∧ Stays (or_this some_ one.1) more rest

theorem Inside.wider (h : Inside some_ term) (wider : ∀ id, some_ id → other_ id) : Inside other_ term := fun id at_ => wider id (h id at_)
theorem or_those_next {one : Int × Term} : or_those (or_this some_ one.1) more = or_those some_ (one :: more) := by
  funext id; simp only [or_those, or_this, List.map_cons, List.mem_cons]; exact propext ⟨fun h => by grind, fun h => by grind⟩
theorem or_those_all : or_those (or_those some_ entered) more = or_those some_ (entered ++ more) := by
  funext id; simp only [or_those, List.map_append, List.mem_append]; exact propext ⟨fun h => by grind, fun h => by grind⟩
theorem or_those_none : or_those some_ [] = some_ := by funext id; simp [or_those]
theorem stays_is : ∀ {entered : List (Int × Term)} {some_ : Int → Prop}, Stays some_ entered rest ↔ Stays some_ entered (.bound 0) ∧ Inside (or_those some_ entered) rest
  | [], some_ => by simp [Stays, or_those_none, Inside, Term.frees]
  | one :: more, some_ => by rw [Stays, Stays, stays_is, or_those_next]; exact and_assoc.symm
theorem Stays.last (h : Stays some_ entered rest) : Inside (or_those some_ entered) rest := (stays_is.mp h).2
theorem Stays.leading (h : Stays some_ entered rest) {other : Term} (is : Inside (or_those some_ entered) other) : Stays some_ entered other := stays_is.mpr ⟨(stays_is.mp h).1, is⟩
theorem Stays.append {other : Term} : ∀ {entered : List (Int × Term)} {some_ : Int → Prop}, Stays some_ entered rest → Stays (or_those some_ entered) more other → Stays some_ (entered ++ more) other
  | [], _, _, onto => by rwa [or_those_none] at onto
  | _ :: _, _, h, onto => ⟨h.1, h.2.append (by rwa [or_those_next])⟩
theorem Stays.wider : ∀ {entered : List (Int × Term)} {some_ other_ : Int → Prop}, Stays some_ entered rest → (∀ id, some_ id → other_ id) → Stays other_ entered rest
  | [], _, _, h, wider => Inside.wider h wider
  | _ :: _, _, _, h, wider => ⟨h.1.wider wider, h.2.wider fun id is => is.imp_right (wider id)⟩
/-- Binders whose types name none of each other. -/
theorem Stays.of_each : ∀ {entered : List (Int × Term)} {some_ : Int → Prop}, (∀ one ∈ entered, Inside some_ one.2) → Inside (or_those some_ entered) rest → Stays some_ entered rest
  | [], _, _, is => by rwa [or_those_none] at is
  | one :: more, _, each, is => ⟨each one (by simp), .of_each (fun other among => (each other (by simp [among])).more) (by rwa [or_those_next])⟩
theorem Opens.stays (h : Opens hypotheses term entered rest) : ∀ {some_ : Int → Prop}, Inside some_ term → Stays some_ entered rest := by
  induction h with
  | rest => exact fun is => is
  | binder _ _ _ ih => exact fun is => ⟨(parts is).1, ih (parts is).2.read⟩
theorem Inside.enclosed {key : Int} {depth : Nat} (h : Inside (or_this some_ key) term) : Inside some_ (term.enclosed key false depth) := fun id at_ => let ⟨named, apart⟩ := frees_enclosed at_; (h id named).resolve_left apart
theorem Stays.over {function : Bool} : ∀ {entered : List (Int × Term)} {some_ : Int → Prop}, Stays some_ entered rest → Inside some_ (Term.over function entered rest)
  | [], _, h => h
  | one :: more, _, h => by
    have inner := h.2.over (function := function) |>.enclosed (depth := 0)
    intro id at_
    cases function <;> simp only [Term.over, Term.frees, List.mem_append, ite_true, Bool.false_eq_true, ite_false] at at_ <;> exact at_.elim (h.1 id) (inner id)
/-- What a variable's type may name is no more when the variable has a type of these. -/
theorem Closed.adds {key : Int} {domain : Term} (h : Closed hypotheses some_) (is : Inside some_ domain) (known : hypotheses key = some domain) : Closed hypotheses (or_this some_ key) := by
  rintro id type (rfl | among) there other at_
  · cases known.symm.trans there; exact .inr (is other at_)
  · exact .inr (h id type among there other at_)
theorem Closed.sooner {after : Hypotheses} (h : Closed after some_) (later : Later hypotheses after) : Closed hypotheses some_ := fun id type among there => h id type among (later there)
theorem Stays.closed : ∀ {entered : List (Int × Term)} {some_ : Int → Prop}, Stays some_ entered rest → Closed hypotheses some_ → (∀ one ∈ entered, hypotheses one.1 = some one.2) → Closed hypotheses (or_those some_ entered)
  | [], _, _, closed, _ => by rwa [or_those_none]
  | one :: more, _, h, closed, known => by rw [← or_those_next]; exact h.2.closed (closed.adds h.1 (known one (by simp))) fun other among => known other (by simp [among])

theorem frees_within {term : Term} : ∀ {count : Nat}, (term.within count).frees ⊆ term.frees := by
  intro count id
  induction count generalizing term with
  | zero => cases term <;> exact fun h => h
  | succ count ih =>
    cases term with
    | lambda => exact fun h => by simp only [Term.frees, List.mem_append]; exact .inr (ih h)
    | _ => exact fun h => h
theorem Inside.given_all {given : List Term} (h : Inside some_ term) (all : ∀ value ∈ given, Inside some_ value) : Inside some_ (term.given_all given) :=
  Inside.applied.mpr ⟨Inside.placed (fun id at_ => h id (frees_within at_)) fun value among => all value (List.mem_of_mem_take among), fun value among => all value (List.mem_of_mem_drop among)⟩
theorem Inside.parts (h : Inside some_ term) : Inside some_ term.head ∧ ∀ value ∈ term.arguments, Inside some_ value := by rw [← term.taken_apart] at h; exact Inside.applied.mp h
theorem Inside.variables {entered : List (Int × Term)} (all : ∀ one ∈ entered, some_ one.1) : ∀ value ∈ variables_of entered, Inside some_ value := by
  intro value among id at_
  obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
  cases List.mem_singleton.mp at_
  exact all one inside
theorem Inside.nth {values : List Term} {place : Nat} (all : ∀ value ∈ values, Inside some_ value) : Inside some_ (values.getD place (.bound 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases is : values[place]? with
  | none => exact fun id at_ => by simp [Term.frees] at at_
  | some value => exact all value (List.mem_of_getElem? is)
theorem Making.within_inside {m : Making} (h : Inside some_ term) (all : ∀ one ∈ m.parameters, some_ one.1) : Inside some_ (m.within term) := Inside.placed (fun id at_ => h id (frees_under at_)) (.variables all)
theorem Making.motive_inside {m : Making} {place : Nat} {indices : List Term} (all : ∀ one ∈ m.motives, some_ one.1) (each : ∀ index ∈ indices, Inside some_ index) (is : Inside some_ term) : Inside some_ (m.motive place indices term) :=
  Inside.applied.mpr ⟨.nth (.variables all), fun value among => (List.mem_append.mp among).elim (each value) fun among => List.mem_singleton.mp among ▸ is⟩
theorem Making.type_inside {m : Making} {place : Nat} {indices : List Term} (types : ∀ type ∈ m.types, Inside some_ type) (all : ∀ one ∈ m.parameters, some_ one.1) (each : ∀ index ∈ indices, Inside some_ index) : Inside some_ (m.type place indices) :=
  Inside.applied.mpr ⟨.nth types, fun value among => (List.mem_append.mp among).elim (Inside.variables all value) (each value)⟩
/-- Turned back, a term names none of the variables that stood for the containers. -/
theorem Making.Turns.inside {m : Making} {made : Term} (h : m.Turns world hypotheses term made) (bare : ∀ one ∈ m.containers, one.2.is.frees = []) : ∀ {some_ : Int → Prop}, Inside (fun id => id ∈ m.scope ∨ some_ id) term → Inside some_ made := by
  have under {some_ : Int → Prop} {key : Int} {term : Term} (is : Inside (fun id => id ∈ m.scope ∨ some_ id) term) : Inside (fun id => id ∈ m.scope ∨ or_this some_ key id) (term.read key) := is.read.wider fun id at_ => by unfold or_this at *; grind
  induction h with
  | same term no => exact fun is id at_ => (is id at_).resolve_left (no id at_)
  | @container key container given turned made among long _ gives ih =>
    intro some_ is
    have each : ∀ value ∈ turned, Inside some_ value := fun value inside => by
      obtain ⟨place, low, rfl⟩ := List.mem_iff_getElem.mp inside
      exact ih place _ _ (List.getElem?_eq_getElem (long ▸ low)) (List.getElem?_eq_getElem low) ((Inside.applied.mp is).2 _ (List.getElem_mem _))
    have whole := Inside.parts (Inside.given_all (Inside.bare (some_ := some_) (bare _ among)) fun value inside => each value (List.mem_of_mem_take (i := m.parameters.length) inside))
    obtain ⟨leading, is_, rfl⟩ := gives
    refine Inside.applied.mpr ⟨?_, fun value inside => (List.mem_append.mp inside).elim (whole.2 value) fun inside => each value (List.mem_of_mem_drop inside)⟩
    split at is_
    · exact is_ ▸ whole.1
    · unfold Term.case_of at is_
      split at is_
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at is_
        obtain ⟨_, _, _, _, _, _, rfl⟩ := is_
        exact .bare rfl
      · cases is_
  | apply _ _ _ ih jh => exact fun is => Inside.pair.mpr ⟨ih (Inside.pair.mp is).1, jh (Inside.pair.mp is).2⟩
  | projection owner field _ ih => exact fun is => ih is
  | lambda key _ _ _ _ _ ih jh => exact fun is id at_ => (List.mem_append.mp at_).elim (ih (Language.Kernel.parts is).1 id) (Inside.enclosed (jh (under (Language.Kernel.parts is).2)) id)
  | pi key _ _ _ _ _ ih jh => exact fun is id at_ => (List.mem_append.mp at_).elim (ih (Language.Kernel.parts is).1 id) (Inside.enclosed (jh (under (Language.Kernel.parts is).2)) id)
  | letIn key _ _ _ _ _ _ ih jh kh =>
    intro some_ is id at_
    rcases List.mem_append.mp at_ with at_ | at_
    · exact (List.mem_append.mp at_).elim (ih (parts3 is).1 id) (jh (parts3 is).2.1 id)
    · exact Inside.enclosed (kh (under (parts3 is).2.2)) id at_
rests_on Making.Turns.inside
rests_on Stays.over
end Language.Kernel
