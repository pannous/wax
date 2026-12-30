/- What the rules make of a block's recursors is what the block is stated with: the type of each, and what it computes to at each case. The rules state it of variables, put back under their binders; here it is read as functions of so many binders.
   This is said of `Making` itself, so it is checked beside the kernel's rules: test/wax/test_checker_proof.sh. -/
import history
import licensed_fits
namespace Language.Kernel
variable {world : World} {h : Hypotheses} {types : Nat → Term} {body : Term}

/-! ### Variables put back under their binders -/

/-- Variables that stand in a row after others, put back under their binders, leave the function of them, or its type, over those others. -/
theorem over_row {function : Bool} : ∀ {entered : List (Int × Term)} {front : List Int} {types : Nat → Term}, (front ++ entered.map (·.1)).Nodup → (∀ (place : Nat) one, entered[place]? = some one → one.2 = (types place).standing (front ++ (entered.map (·.1)).take place)) →
    (∀ place, place < entered.length → (types place).frees = [] ∧ (types place).loose ≤ front.length + place) → body.frees = [] → body.loose ≤ front.length + entered.length →
    Term.over function entered (body.standing (front ++ entered.map (·.1))) = (Term.gathered function entered.length types body).standing front := by
  intro entered
  induction entered with
  | nil => intro front types _ _ _ _ _; simp [Term.over, gathered_none]
  | cons one rest ih =>
    intro front types distinct each shut bare low
    obtain ⟨key, domain⟩ := one
    have first : domain = (types 0).standing front := by simpa using each 0 _ rfl
    have apart : key ∉ front := fun among => (List.nodup_append.mp distinct).2.2 key among key (List.mem_cons_self ..) rfl
    have ih := ih (front := front ++ [key]) (types := fun place => types (place + 1)) (by simpa using distinct) (fun place one is => by simpa using each (place + 1) one is)
      (fun place less => by have := shut (place + 1) (by simp; omega); exact ⟨this.1, by simp; omega⟩) bare (by simp at low ⊢; omega)
    rw [List.append_assoc] at ih
    simp only [Term.over, List.map_cons, List.length_cons]
    rw [show front ++ key :: rest.map (·.1) = front ++ ([key] ++ rest.map (·.1)) from rfl, ih, first, gathered_more]
    have inner : ((Term.gathered function rest.length (fun place => types (place + 1)) body).standing (front ++ [key])).enclosed key false 0 = (Term.gathered function rest.length (fun place => types (place + 1)) body).standing front 1 :=
      enclosed_standing apart (gathered_frees (fun place less => (shut (place + 1) (by simp; omega)).1) bare) (gathered_loose (fun place less => by have := (shut (place + 1) (by simp; omega)).2; omega) (by simp at low; omega))
    rw [inner]; cases function <;> rfl
theorem raised_from {by_ from_ : Nat} : ∀ {t : Term} {depth : Nat}, t.renumbered (· + by_) (from_ + depth) = t.renumbered (fun index => if index < from_ then index else index + by_) depth := by
  intro t
  induction t with
  | bound index => intro depth; simp only [Term.renumbered, Term.bound.injEq]; split <;> split <;> (try split) <;> omega
  | lambda _ _ ih jh | pi _ _ ih jh => intro depth; simp only [Term.renumbered]; rw [ih, Nat.add_assoc, jh]
  | apply _ _ ih jh => intro depth; simp only [Term.renumbered]; rw [ih, jh]
  | letIn _ _ _ ih jh kh => intro depth; simp only [Term.renumbered]; rw [ih, jh, Nat.add_assoc, kh]
  | projection _ _ _ ih => intro depth; simp only [Term.renumbered]; rw [ih]
  | _ => intros; rfl
/-- A term said over the first and the last of these, with so many between them that it does not name, is what it is without those. -/
theorem between_standing {t : Term} {front middle last : List Int} (low : t.loose ≤ front.length + last.length) : (t.raised middle.length last.length).standing (front ++ middle ++ last) = t.standing (front ++ last) := by
  rw [show t.raised middle.length last.length = _ from raised_from (from_ := last.length) (depth := 0)]
  refine renumbered_placed (fun index less => ?_) (by simpa using low)
  simp only [List.length_map, List.length_append] at less ⊢
  split
  · next near =>
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by omega)]
    congr 2; simp; omega
  · next far =>
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    congr 2; omega

theorem renumbered_gathered {new : Nat → Nat} {function : Bool} : ∀ {count : Nat} {types : Nat → Term} {depth : Nat}, (Term.gathered function count types body).renumbered new depth = .gathered function count (fun place => (types place).renumbered new (depth + place)) (body.renumbered new (depth + count)) := by
  intro count
  induction count with
  | zero => intros; rfl
  | succ count ih =>
    intro types depth
    rw [gathered_more, gathered_more]
    cases function <;> simp only [Bool.false_eq_true, ↓reduceIte, Term.renumbered, ih, Nat.add_zero] <;> simp only [Nat.add_assoc, Nat.add_comm 1]
theorem renumbered_applied {new : Nat → Nat} {depth : Nat} : ∀ {arguments : List Term} {f : Term}, (f.applied arguments).renumbered new depth = (f.renumbered new depth).applied (arguments.map (·.renumbered new depth)) := fun {arguments} => by
  induction arguments with
  | nil => intro; rfl
  | cons one rest ih => intro f; exact ih (f := .apply f one)
theorem applied_loose {outer : Nat} : ∀ {arguments : List Term} {f : Term}, f.loose ≤ outer → (∀ one ∈ arguments, one.loose ≤ outer) → (f.applied arguments).loose ≤ outer := fun {arguments} => by
  induction arguments with
  | nil => exact fun low _ => low
  | cons one rest ih => exact fun low each => ih (f := .apply _ one) (by simp only [Term.loose]; exact Nat.max_le.mpr ⟨low, each one (List.mem_cons_self ..)⟩) fun other among => each other (List.mem_cons_of_mem _ among)
theorem applied_shut {arguments : List Term} {f : Term} (bare : f.frees = []) (each : ∀ one ∈ arguments, one.frees = []) : (f.applied arguments).frees = [] := List.eq_nil_iff_forall_not_mem.mpr fun id is => by
  rcases frees_applied.mp is with is | ⟨one, among, is⟩
  · rw [bare] at is; cases is
  · rw [each one among] at is; cases is
/-- Binders outside are raised, and those within stay. -/
theorem binders_raised {count by_ depth : Nat} : (binders count depth).map (·.raised by_ depth) = binders count (depth + by_) := by
  simp only [binders, List.map_map]
  exact List.map_congr_left fun place _ => by simp only [Function.comp, Term.renumbered]; rw [ite_eq_right (by omega)]; congr 1; omega
theorem binders_kept {count by_ depth : Nat} (within : count ≤ depth) : (binders count 0).map (·.raised by_ depth) = binders count 0 := by
  simp only [binders, List.map_map]
  exact List.map_congr_left fun place among => by have := List.mem_range.mp among; simp only [Function.comp, Term.renumbered]; rw [ite_eq_left (by omega)]

/-! ### What a making is for -/

/-- The making is for these types: they and their cases stand as their constants, none for a container, the headers and cases are as they are declared, and what is found of a case is each value of the block's own types that it holds, in their order. -/
structure Making.For (m : Making) (pattern : Pattern) (block : WrittenBlock) (frame : Frame) (found : List (List CaseFound)) : Prop where
  types : m.types = pattern.kinds.map fun kin => pattern.word kin.type
  cases : m.cases = pattern.kinds.map fun kin => kin.cases.map fun shape => pattern.word shape.id
  containers : m.containers = []
  level : m.level = pattern.into
  parameters : block.parameters = pattern.params
  written : ∀ (place : Nat) kin, pattern.kinds[place]? = some kin → ∃ type, block.types[place]? = some type ∧ type.type = pattern.header kin ∧ type.cases = kin.cases.map (pattern.case_type place)
  long : block.types.length = pattern.kinds.length
  indices : ∀ (place : Nat) kin, pattern.kinds[place]? = some kin → frame.indices[place]? = some kin.indices
  found : ∀ (place : Nat) kin, pattern.kinds[place]? = some kin → ∀ (at_ : Nat) shape, kin.cases[at_]? = some shape → ∃ facts, (found.getD place [])[at_]? = some facts ∧ facts.fields = shape.size ∧ facts.recursive = (shape.places true).map (· + 1)
/-- The hypothesis for each value of the block's own types is stated of that value's type as it is written, and not only once it is computed, with variables that are used for nothing else. -/
def Making.Written (m : Making) (h : Hypotheses) : Prop := ∀ row ∈ m.minors, ∀ minor ∈ row, ∀ one ∈ minor.inductions, ∀ type, (one.field, type) ∈ minor.fields →
  (∃ given, Opens h type one.binders ((m.types.getD one.of (.bound 0)).applied given) ∧ one.of < m.types.length ∧ one.indices = given.drop m.parameters.length) ∧ ((m.shared ++ minor.fields ++ minor.inductions.map (·.hypothesis)).map (·.1) ++ one.binders.map (·.1)).Nodup
/-- A variable read for the nearest binder is taken out again, where the term does not name it. -/
theorem read_enclosed {key : Int} : ∀ {t : Term} {depth : Nat}, key ∉ t.frees → t.loose ≤ depth + 1 → (t.placed [.free key] depth).enclosed key false depth = t := by
  intro t
  induction t with
  | bound index =>
    intro depth _ low
    simp only [Term.loose] at low
    simp only [Term.placed, List.length_singleton]
    split
    · rfl
    · obtain rfl : index = depth := by omega
      simp [Term.enclosed]
  | free id => intro depth apart _; have : id ≠ key := fun same => apart (List.mem_singleton.mpr same.symm); simp [Term.placed, Term.enclosed, this]
  | lambda _ _ ih jh | pi _ _ ih jh => intro depth apart low; simp only [Term.loose] at low; simp only [Term.placed, Term.enclosed]; rw [ih (fun is => apart (List.mem_append_left _ is)) (by omega), jh (fun is => apart (List.mem_append_right _ is)) (by omega)]
  | apply _ _ ih jh => intro depth apart low; simp only [Term.loose] at low; simp only [Term.placed, Term.enclosed]; rw [ih (fun is => apart (List.mem_append_left _ is)) (by omega), jh (fun is => apart (List.mem_append_right _ is)) (by omega)]
  | letIn _ _ _ ih jh kh => intro depth apart low; simp only [Term.loose] at low; simp only [Term.placed, Term.enclosed]; rw [ih (fun is => apart (List.mem_append_left _ (List.mem_append_left _ is))) (by omega), jh (fun is => apart (List.mem_append_left _ (List.mem_append_right _ is))) (by omega), kh (fun is => apart (List.mem_append_right _ is)) (by omega)]
  | projection _ _ _ ih => intro depth apart low; simp only [Term.placed, Term.enclosed]; rw [ih apart low]
  | constant => intros; simp [Term.placed, Term.enclosed]
  | _ => intros; rfl
theorem read_closed {body : Term} {key : Int} (low : body.loose ≤ 1) : (body.read key).loose = 0 := Nat.le_zero.mp (Term.placed_loose (fun _ among => by cases List.mem_singleton.mp among; rfl) (by simpa using low))
/-- With no containers a closed term is what it is turned back into. -/
theorem Making.Turns.nothing {m : Making} (none_ : m.containers = []) {term made : Term} (turns : m.Turns world h term made) : term.loose = 0 → made = term := by
  have scope : m.scope = [] := by rw [Making.scope, none_]; rfl
  induction turns with
  | same => exact fun _ => rfl
  | container among => rw [none_] at among; cases among
  | apply _ _ _ ih jh => intro whole; simp only [Term.loose, Nat.max_eq_zero_iff] at whole; rw [ih whole.1, jh whole.2]
  | projection _ _ _ ih => exact fun whole => by rw [ih whole]
  | lambda key _ _ _ apart _ ih jh | pi key _ _ _ apart _ ih jh => intro whole; simp only [Term.loose, Nat.max_eq_zero_iff] at whole; rw [ih whole.1, jh (read_closed (by omega)), read_enclosed apart (by omega)]
  | letIn key _ _ _ _ apart _ ih jh kh => intro whole; simp only [Term.loose, Nat.max_eq_zero_iff] at whole; rw [ih whole.1.1, jh whole.1.2, kh (read_closed (by omega)), read_enclosed apart (by omega)]
namespace Pattern
variable {pattern : Pattern} {m : Making} {block : WrittenBlock} {frame : Frame} {found : List (List CaseFound)}
/-- The variables of the parameters, of what is to be shown and of what shows it at the cases. -/
abbrev _root_.Language.Kernel.Making.firsts (m : Making) : List Int := m.parameters.map (·.1)
abbrev _root_.Language.Kernel.Making.goals (m : Making) : List Int := m.motives.map (·.1)
/-- The parameters stand in a row, the types of each as they are declared. -/
theorem _root_.Language.Kernel.Making.Right.first (for_ : m.For pattern block frame found) (right : m.Right world h block frame found) : m.parameters.length = pattern.params ∧ ∀ (place : Nat) one, m.parameters[place]? = some one → one.2 = (pattern.param place).standing (m.firsts.take place) := by
  obtain ⟨first, _, first_is, opens, long⟩ := right.parameters
  rw [for_.parameters] at long
  obtain ⟨kin, there⟩ : ∃ kin, pattern.kinds[0]? = some kin := ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp first_is).1; rw [for_.long] at this; exact this)⟩
  obtain ⟨_, is, header, _⟩ := for_.written 0 kin there
  cases first_is.symm.trans is
  exact ⟨long, fun place one is => (opens.standing header place one (by have := (List.getElem?_eq_some_iff.mp is).1; omega) is).2⟩
/-- What stands in a header or a case after the parameters, given these. -/
theorem within_is {rest : Term} (count : m.parameters.length = pattern.params) : m.within (.gathered false pattern.params pattern.param rest) = rest.standing m.firsts := by
  rw [Making.within, count, under_gathered]; simp only [Term.standing, variables_of, List.map_map]; rfl
theorem type_is (for_ : m.For pattern block frame found) {place : Nat} (low : place < pattern.kinds.length) {given : List Term} :
    m.type place given = (pattern.word (pattern.kin place).type).applied (m.firsts.map .free ++ given) := by
  rw [Making.type, for_.types, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem low, kin_is low]; simp [variables_of]; rfl
/-- What is to be shown of a value of the type at this place, seen right after the parameters. -/
def goal (pattern : Pattern) (place : Nat) : Term := let kin := pattern.kin place
  .gathered false kin.indices kin.index (.pi (pattern.at_type place kin.indices (binders kin.indices 0)) (.sort pattern.into))
theorem motive_goal {place : Nat} : pattern.motive place = (pattern.goal place).raised place 0 := by
  rw [goal, Term.raised, renumbered_gathered, motive]
  simp only [Nat.zero_add, Term.renumbered, at_type]
  rw [renumbered_applied, List.map_append]
  have one := binders_raised (count := pattern.params) (by_ := place) (depth := (pattern.kin place).indices)
  have other := binders_kept (count := (pattern.kin place).indices) (by_ := place) (Nat.le_refl _)
  simp only [Term.raised] at one other
  rw [one, other]; rfl
theorem at_shut {place depth outer : Nat} {indices : List Term} (low : depth + pattern.params ≤ outer) (each : ∀ index ∈ indices, index.frees = [] ∧ index.loose ≤ outer) : (pattern.at_type place depth indices).frees = [] ∧ (pattern.at_type place depth indices).loose ≤ outer := by
  constructor
  · refine List.eq_nil_iff_forall_not_mem.mpr fun id is => ?_
    rcases frees_applied.mp is with is | ⟨one, among, is⟩
    · cases is
    · rcases List.mem_append.mp among with among | among
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; cases is
      · rw [(each one among).1] at is; cases is
  · refine applied_loose (Nat.zero_le _) fun one among => ?_
    rcases List.mem_append.mp among with among | among
    · obtain ⟨place, less, rfl⟩ := List.mem_map.mp among
      have := List.mem_range.mp less; simp only [Term.loose]; omega
    · exact (each one among).2
theorem own_binders {count depth outer : Nat} (low : depth + count ≤ outer) : ∀ index ∈ binders count depth, index.frees = [] ∧ index.loose ≤ outer := fun index among => by
  obtain ⟨place, less, rfl⟩ := List.mem_map.mp among
  have := List.mem_range.mp less
  exact ⟨rfl, by simp only [Term.loose]; omega⟩
/-- What a type of the block at its own indices is a variable of, given all these. -/
theorem _root_.Language.Kernel.Making.Major.row (for_ : m.For pattern block frame found) (right : m.Right world h block frame found) {place : Nat} {kin : Kin} (there : pattern.kinds[place]? = some kin) {indices : List (Int × Term)} {major : Int × Term} (majors : m.Major h block frame place indices major) :
    indices.length = kin.indices ∧ (∀ (at_ : Nat) one, indices[at_]? = some one → one.2 = (kin.index at_).standing (m.firsts ++ (indices.map (·.1)).take at_)) ∧ major.2 = (pattern.at_type place kin.indices (binders kin.indices 0)).standing (m.firsts ++ indices.map (·.1)) := by
  obtain ⟨count, _⟩ := right.first for_
  obtain ⟨low, same⟩ := List.getElem?_eq_some_iff.mp there
  obtain ⟨type, _, type_there, opens⟩ := majors.opens
  obtain ⟨_, is, header, _⟩ := for_.written place kin there
  cases type_there.symm.trans is
  have long : indices.length = kin.indices := Option.some.inj (majors.long.symm.trans (for_.indices place kin there))
  rw [header, Pattern.header, within_is count] at opens
  refine ⟨long, fun at_ one is => ?_, ?_⟩
  · have less := (List.getElem?_eq_some_iff.mp is).1
    have := (opens.standing (gathered_placed (depth := 0)) at_ one (by omega) is).2
    rw [this]
    have few : ((indices.map (·.1)).take at_).length = at_ := by simp; omega
    have := standing_both (t := kin.index at_) (one := m.firsts) (other := (indices.map (·.1)).take at_) (depth := 0)
    rwa [few] at this
  · rw [majors.is, type_is for_ low, at_type, standing_applied, kin_is low, same]
    refine congrArg (Term.applied _) (congr (congrArg HAppend.hAppend ?_) ?_)
    · have := binders_standing (first := m.firsts) (more := indices.map (·.1)) (depth := 0)
      rw [List.length_map, List.length_map, count, long] at this; exact this.symm
    · have := binders_within (front := m.firsts) (middle := indices.map (·.1)) (more := []) (depth := 0)
      rw [List.append_nil, List.length_map, long] at this
      exact Eq.trans (by rw [variables_of, List.map_map]; rfl) this.symm
/-- A type of the block and what depends on its indices and a value of it: the row of these, in functions of them. -/
def spots (pattern : Pattern) (place : Nat) (at_ : Nat) : Term := if at_ < (pattern.kin place).indices then (pattern.kin place).index at_ else (fun _ => pattern.at_type place (pattern.kin place).indices (binders (pattern.kin place).indices 0)) (at_ - (pattern.kin place).indices)
/-- A function of the indices of a type of the block and of a value of it, put back under its binders. -/
theorem _root_.Language.Kernel.Making.Major.over (for_ : m.For pattern block frame found) (said : pattern.Says) (right : m.Right world h block frame found) {place : Nat} {kin : Kin} (there : pattern.kinds[place]? = some kin) {indices : List (Int × Term)} {major : Int × Term} (majors : m.Major h block frame place indices major)
    {last : Term} (bare : last.frees = []) (low : last.loose ≤ pattern.params + kin.indices + 1) :
    Term.over false (indices ++ [major]) (last.standing (m.firsts ++ (indices ++ [major]).map (·.1))) = (Term.gathered false kin.indices kin.index (.pi (pattern.at_type place kin.indices (binders kin.indices 0)) last)).standing m.firsts := by
  obtain ⟨count, _⟩ := right.first for_
  obtain ⟨less, same⟩ := List.getElem?_eq_some_iff.mp there
  have kin_ : pattern.kin place = kin := (kin_is less).trans same
  obtain ⟨long, each, last_⟩ := majors.row for_ right there
  have size : (indices ++ [major]).length = kin.indices + 1 := by simp [long]
  have made := over_row (function := false) (entered := indices ++ [major]) (front := m.firsts) (types := pattern.spots place) (body := last) (by
      have := majors.apart
      rw [Making.shared, List.map_append, List.map_append, List.map_append, List.map_append] at this
      rw [List.map_append, ← List.append_assoc]
      refine this.sublist (List.Sublist.append (List.Sublist.append ?_ (List.Sublist.refl _)) (List.Sublist.refl _))
      rw [List.append_assoc]; exact List.sublist_append_left ..)
    (fun at_ one is => by
      by_cases low : at_ < indices.length
      · rw [List.getElem?_append_left low] at is
        rw [spots, kin_, ite_eq_left (by omega), List.map_append, List.take_append_of_le_length (by simp; omega)]; exact each at_ one is
      · obtain rfl : at_ = indices.length := by have := (List.getElem?_eq_some_iff.mp is).1; simp at this; omega
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at is
        cases is
        rw [spots, kin_, ite_eq_right (by omega), List.map_append, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]; exact last_)
    (fun at_ low => by
      rw [size] at low
      have firsts : m.firsts.length = pattern.params := by rw [List.length_map]; exact count
      rw [spots, kin_, firsts]
      split
      · next near => have := said.indices kin (List.mem_of_getElem? there) at_ near; exact ⟨this.2.1, by have := this.1; omega⟩
      · exact at_shut (by omega) (own_binders (by omega)))
    bare (by rw [size, List.length_map, count]; omega)
  rw [made, size]
  have parted : Term.gathered false (kin.indices + 1) (pattern.spots place) last = .gathered false kin.indices kin.index (.gathered false 1 (fun _ => pattern.at_type place kin.indices (binders kin.indices 0)) last) := by
    rw [gathered_both]; exact gathered_same rfl fun at_ _ => by rw [spots, kin_]
  rw [parted]; rfl
/-- What is to be shown of each type is as it is stated. -/
theorem _root_.Language.Kernel.Making.Right.shown (for_ : m.For pattern block frame found) (said : pattern.Says) (right : m.Right world h block frame found) {place : Nat} {motive : Int × Term} (is : m.motives[place]? = some motive) : motive.2 = (pattern.motive place).standing (m.firsts ++ m.goals.take place) := by
  obtain ⟨long, each⟩ := right.motives
  have less : place < pattern.kinds.length := by have := (List.getElem?_eq_some_iff.mp is).1; rw [long, for_.long] at this; exact this
  obtain ⟨_, indices, major, majors, goal_⟩ := each place motive is
  have there := List.getElem?_eq_getElem less
  have made := majors.over for_ said right there (last := .sort pattern.into) rfl (Nat.zero_le _)
  rw [goal_, for_.level]
  refine made.trans ?_
  have := between_standing (t := pattern.goal place) (front := m.firsts) (middle := m.goals.take place) (last := []) (by
    rw [goal, kin_is less, List.length_map, (right.first for_).1]
    exact gathered_loose (fun at_ low => by have := (said.indices _ (List.getElem_mem less) at_ low).1; simp; omega) (Nat.max_le.mpr ⟨(at_shut (by simp <;> omega) (own_binders (by simp <;> omega))).2, Nat.zero_le _⟩))
  rw [List.append_nil, List.append_nil, List.length_nil] at this
  rw [motive_goal]
  have few : (m.goals.take place).length = place := by have := (List.getElem?_eq_some_iff.mp is).1; simp; omega
  rw [few] at this
  rw [this, goal, kin_is less]

/-! ### What shows it at a case -/

theorem arguments_applied : ∀ {given : List Term} {f : Term}, (f.applied given).arguments = f.arguments ++ given := by
  intro given
  induction given with
  | nil => intro f; simp [Term.applied]
  | cons one rest ih => intro f; exact (ih (f := .apply f one)).trans (by simp [Term.arguments])
theorem renumbered_loose {new : Nat → Nat} {from_ to : Nat} (less : ∀ index, index < from_ → new index < to) : ∀ {t : Term} {depth : Nat}, t.loose ≤ depth + from_ → (t.renumbered new depth).loose ≤ depth + to := by
  intro t
  induction t with
  | bound index =>
    intro depth low
    simp only [Term.loose] at low
    simp only [Term.renumbered, Term.loose]
    split
    · omega
    · have := less (index - depth) (by omega); omega
  | lambda _ _ ih jh | pi _ _ ih jh => intro depth low; simp only [Term.loose, Term.renumbered] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth + 1) (by omega); omega
  | apply _ _ ih jh => intro depth low; simp only [Term.loose, Term.renumbered] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth) (by omega); omega
  | letIn _ _ _ ih jh kh => intro depth low; simp only [Term.loose, Term.renumbered] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth) (by omega); have := kh (depth := depth + 1) (by omega); omega
  | projection _ _ _ ih => intro depth low; exact ih low
  | _ => intros; simp [Term.renumbered, Term.loose]
/-- What is seen from past so many values names nothing but these, the parameters and what is said to stand between, wherever all it stands after are among the values. -/
theorem _root_.Language.Kernel.Shape.seen_shut {shape : Shape} {inner place depth gap params : Nat} {term : Term} (shut : term.frees = [] ∧ term.loose ≤ inner + (shape.before false place + params)) (some_ : 0 < shape.before false place → 0 < depth) : (shape.seen_in inner place depth gap term).frees = [] ∧ (shape.seen_in inner place depth gap term).loose ≤ inner + (depth + gap + params) :=
  ⟨by rw [Shape.seen_in, renumbered_frees]; exact shut.1, renumbered_loose (fun index less => by split <;> omega) shut.2⟩
/-- What stands at a place of a case, over the parameters and the others before it alone. -/
def alone_at (pattern : Pattern) (shape : Shape) (place : Nat) : Term := let own := shape.before true place
  if shape.turns[place]?.map Option.isSome = some true then .gathered false (shape.arms own) (shape.arm own) (pattern.at_type (shape.kin own) (shape.before false place + shape.arms own) ((List.range (pattern.kin (shape.kin own)).indices).map (shape.aim own)))
  else shape.field (shape.before false place)
section
variable {shape : Shape} {parameters middle held entered : List Int}
/-- A type of the block at indices seen from past values among which all before a place stand. -/
theorem at_among (params : parameters.length = pattern.params) (size : entered.length = shape.size) {place depth which count : Nat} (inside_ : place ≤ shape.size) (stand : ∀ at_, at_ < place → held[at_]? = entered[at_]?) {index : Nat → Term} (each : ∀ i, i < count → (index i).loose ≤ depth + (shape.before false place + parameters.length)) :
    (pattern.at_type which (held.length + middle.length + depth) ((List.range count).map fun i => shape.seen_in depth place held.length middle.length (index i))).standing (parameters ++ middle ++ held) depth =
      (pattern.at_type which (shape.before false place + depth) ((List.range count).map index)).standing (parameters ++ (shape.others entered).take (shape.before false place)) depth := by
  have others_long : (shape.others entered).length = shape.fields := List.length_map _
  have before_ : shape.before false place ≤ shape.fields := Shape.before_low
  rw [at_type, at_type, standing_applied, standing_applied]
  refine congrArg (Term.applied _) (congr (congrArg HAppend.hAppend ?_) ?_)
  · have one := binders_standing (first := parameters) (more := middle ++ held) (depth := depth)
    have other := binders_standing (first := parameters) (more := (shape.others entered).take (shape.before false place)) (depth := depth)
    rw [params, List.length_append, Nat.add_comm middle.length, ← List.append_assoc] at one
    rw [List.length_take, Nat.min_eq_left (by omega), params] at other
    exact one.trans other.symm
  · simp only [List.map_map]
    exact List.map_congr_left fun i among => Shape.seen_among size inside_ stand (each i (List.mem_range.mp among))
/-- What stands at a place of a case, seen from past values before it and more between these and the parameters, is what it is alone. -/
theorem lies_among (said : pattern.Says) {kin : Kin} (among : kin ∈ pattern.kinds) (inside : shape ∈ kin.cases) (params : parameters.length = pattern.params) (size : entered.length = shape.size) {place : Nat} (low : place < shape.size) :
    (pattern.lies shape middle.length place).standing (parameters ++ middle ++ entered.take place) = (pattern.alone_at shape place).standing (parameters ++ (shape.others entered).take (shape.before false place)) := by
  have long : (entered.take place).length = place := by rw [List.length_take]; omega
  have stand : ∀ at_, at_ < place → (entered.take place)[at_]? = entered[at_]? := fun at_ less => by rw [List.getElem?_take, ite_eq_left less]
  rw [lies, alone_at]
  split
  · next turns =>
    have few : shape.before true place < shape.holds := Shape.before_holds turns
    have own_ : shape.own_at (shape.before true place) = place := by
      obtain ⟨own, less, is⟩ := List.getElem_of_mem (Shape.places_are.mpr turns)
      have := Shape.before_at (own := true) ⟨own, less⟩
      simp only [Fin.getElem_fin] at this
      rw [is] at this; rw [this, Shape.own_at_is ⟨own, less⟩]; exact is
    rw [held, Term.standing, Term.standing, gathered_placed, gathered_placed]
    refine gathered_same ?_ fun at_ less => ?_
    · have := at_among (pattern := pattern) (middle := middle) (held := entered.take place) (entered := entered) (depth := shape.arms (shape.before true place)) (which := shape.kin (shape.before true place)) (count := (pattern.kin (shape.kin (shape.before true place))).indices) (index := shape.aim (shape.before true place)) params size (Nat.le_of_lt low) stand
        fun i less => by have := (said.aims kin among shape inside _ few i less).1; rw [own_] at this; rw [params]; omega
      rw [long] at this
      rw [Nat.zero_add, aims, own_]; exact this
    · have := Shape.seen_among (middle := middle) (depth := at_) (term := shape.arm (shape.before true place) at_) (parameters := parameters) size (Nat.le_of_lt low) stand (by have := (said.arms kin among shape inside _ few at_ less).1; rw [own_] at this; rw [params]; omega)
      rw [long] at this
      rw [Nat.zero_add, Shape.arms_seen, own_]; exact this
  · next other =>
    have turns : shape.turns[place]?.map Option.isSome = some false := by rw [List.getElem?_eq_getElem low] at other ⊢; simpa using other
    obtain ⟨field, less, is⟩ := List.getElem_of_mem (Shape.places_are.mpr turns)
    have before_ := Shape.before_at (own := false) ⟨field, less⟩
    simp only [Fin.getElem_fin] at before_
    rw [is] at before_
    have := Shape.seen_among (middle := middle) (depth := 0) (term := shape.field (shape.before false place)) (parameters := parameters) size (Nat.le_of_lt low) stand (by have := (said.fields kin among shape inside field less).1; rw [before_, params]; omega)
    rw [long] at this; exact this
end
theorem applied_more : ∀ {one other : List Term} {f : Term}, (f.applied one).applied other = f.applied (one ++ other) := by
  intro one
  induction one with
  | nil => intros; rfl
  | cons _ _ ih => intro other f; exact ih (f := .apply f _)
theorem bound_standing {index : Nat} {keys : List Int} {key : Int} (low : index < keys.length) (is : keys[keys.length - 1 - index]? = some key) : (Term.bound index).standing keys = .free key := by
  simp only [Term.standing, Term.placed, List.length_map]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), List.getElem?_map, Nat.sub_zero, is]; rfl
theorem placed_spans {keys : List Int} : ∀ {t : Term} {depth : Nat}, (t.standing keys depth).spans = t.spans := by
  intro t
  induction t with
  | bound index =>
    intro depth; simp only [Term.standing, Term.placed]
    split
    · rfl
    split
    · next low => rw [List.getElem?_map, List.getElem?_eq_getElem (by simp at low ⊢; omega)]; rfl
    · rfl
  | pi _ _ _ jh => intro depth; exact congrArg (· + 1) (jh (depth := depth + 1))
  | _ => intros; rfl
/-- A function type of a row given some first, gone into for all it takes: each variable is of the type at its place, and what is left is the last term given them all. -/
theorem _root_.Language.Kernel.Opens.row {count : Nat} {types : Nat → Term} {last rest : Term} {front : List Int} {entered : List (Int × Term)} (opens : Opens h ((Term.gathered false count types last).standing front) entered rest) (long : entered.length = count) :
    (∀ (at_ : Nat) one, entered[at_]? = some one → one.2 = (types at_).standing (front ++ (entered.map (·.1)).take at_)) ∧ rest = last.standing (front ++ entered.map (·.1)) := by
  rw [Term.standing, gathered_placed] at opens
  constructor
  · intro at_ one is
    have less := (List.getElem?_eq_some_iff.mp is).1
    rw [(opens.standing rfl at_ one (by omega) is).2]
    have few : ((entered.map (·.1)).take at_).length = at_ := by simp; omega
    have := standing_both (t := types at_) (one := front) (other := (entered.map (·.1)).take at_) (depth := 0)
    rwa [few] at this
  · have := (opens.takes (world := World.empty)).standing (left := 0) (by rw [Nat.add_zero, List.length_map, long])
    rw [gathered_none] at this
    have size : (entered.map (·.1)).length = count := by rw [List.length_map]; exact long
    have both := standing_both (t := last) (one := front) (other := entered.map (·.1)) (depth := 0)
    rw [size] at both
    exact this.trans both
/-- What is shown of a value of the block's own types at a case, for all it is a function of. -/
def hope (pattern : Pattern) (shape : Shape) (place own : Nat) : Term := .gathered false (shape.arms own) (shape.arms_seen own (shape.size + own) (place + pattern.kinds.length))
  (.apply ((Term.bound (shape.size + own + shape.arms own + place + (pattern.kinds.length - 1 - shape.kin own))).applied (pattern.aims shape own (shape.size + own) (place + pattern.kinds.length))) ((Term.bound (shape.size + own - 1 - shape.own_at own + shape.arms own)).applied (binders (shape.arms own) 0)))
theorem minor_hope {place kind : Nat} {shape : Shape} (is : pattern.shapes[place]? = some (kind, shape)) : pattern.minor place = .gathered false shape.size (pattern.lies shape (place + pattern.kinds.length)) (.gathered false shape.holds (pattern.hope shape place)
    (.apply ((Term.bound (shape.size + shape.holds + place + (pattern.kinds.length - 1 - kind))).applied (targets (pattern.kin kind).indices shape (shape.size + shape.holds) (place + pattern.kinds.length))) (pattern.at_case shape (shape.size + shape.holds + (place + pattern.kinds.length)) shape.holds))) := by
  rw [minor, is]; rfl
/-- What is said over the parameters, the others before a place and what a value there is a function of, is seen so from past values among which all before the place stand. -/
theorem seen_beyond {shape : Shape} {firsts middle held entered more : List Int} (size : entered.length = shape.size) {place inner : Nat} (inside_ : place ≤ shape.size) (stand : ∀ at_, at_ < place → held[at_]? = entered[at_]?) {term : Term} (loose : term.loose ≤ inner + (shape.before false place + firsts.length)) (few : more.length = inner) :
    (shape.seen_in inner place held.length middle.length term).standing (firsts ++ middle ++ held ++ more) = term.standing (firsts ++ (shape.others entered).take (shape.before false place) ++ more) := by
  have := Shape.seen_among (parameters := firsts) (middle := middle) (depth := inner) (term := term) size inside_ stand loose
  have one := standing_both (t := shape.seen_in inner place held.length middle.length term) (one := firsts ++ middle ++ held) (other := more) (depth := 0)
  have other := standing_both (t := term) (one := firsts ++ (shape.others entered).take (shape.before false place)) (other := more) (depth := 0)
  rw [few, Nat.zero_add] at one other
  rw [← one, this, other]
/-- What a value of the block's own types is a function of, as it is written: the binders of its type stand after the parameters and the others before it, and it is of the type stated, at the indices stated. -/
theorem opened_is (for_ : m.For pattern block frame found) (single : pattern.types.Nodup) (said : pattern.Says) (right : m.Right world h block frame found) {kin : Kin} {shape : Shape} (among : kin ∈ pattern.kinds) (inside : shape ∈ kin.cases) {fields : List (Int × Term)} (size : fields.length = shape.size)
    {own : Nat} (few : own < shape.holds) {one : Induction}
    {given : List Term} (opens : Opens h ((pattern.alone_at shape (shape.own_at own)).standing (m.firsts ++ (shape.others (fields.map (·.1))).take (shape.before false (shape.own_at own)))) one.binders ((m.types.getD one.of (.bound 0)).applied given)) (low : one.of < m.types.length) (indices : one.indices = given.drop m.parameters.length) :
    one.of = shape.kin own ∧ one.binders.length = shape.arms own ∧ (∀ (at_ : Nat) binder, one.binders[at_]? = some binder → binder.2 = (shape.arm own at_).standing (m.firsts ++ (shape.others (fields.map (·.1))).take (shape.before false (shape.own_at own)) ++ (one.binders.map (·.1)).take at_)) ∧
      one.indices = ((List.range (pattern.kin (shape.kin own)).indices).map (shape.aim own)).map (·.standing (m.firsts ++ (shape.others (fields.map (·.1))).take (shape.before false (shape.own_at own)) ++ one.binders.map (·.1))) := by
  obtain ⟨params, _⟩ := right.first for_
  have which := said.own kin among shape inside own few
  have firsts_ : m.firsts.length = pattern.params := by rw [List.length_map]; exact params
  have place_is : shape.own_at own = (shape.places true)[own] := Shape.own_at_is ⟨own, few⟩
  have place_low : shape.own_at own < shape.size := by rw [place_is]; exact Shape.places_low (own := true) ⟨own, few⟩
  have turns : shape.turns[shape.own_at own]?.map Option.isSome = some true := by rw [place_is]; exact Shape.places_are.mp (List.getElem_mem few)
  have number : shape.before true (shape.own_at own) = own := by rw [place_is]; exact Shape.before_at (own := true) ⟨own, few⟩
  have size_ : (fields.map (·.1)).length = shape.size := by rw [List.length_map]; exact size
  have others_long : (shape.others (fields.map (·.1))).length = shape.fields := List.length_map _
  have before_low : shape.before false (shape.own_at own) ≤ shape.fields := Shape.before_low
  rw [alone_at, ite_eq_left turns, number] at opens
  -- the types the value's type is a function of
  have types_low : one.of < pattern.kinds.length := by rw [for_.types, List.length_map] at low; exact low
  have head_ : m.types.getD one.of (.bound 0) = pattern.word (pattern.kin one.of).type := by rw [for_.types, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem types_low, kin_is types_low]; rfl
  rw [head_] at opens
  have long : one.binders.length = shape.arms own := by
    have := opens.spans
    rw [placed_spans, gathered_spans, at_type, word, word, applied_spans rfl, applied_spans rfl] at this; omega
  obtain ⟨each, rest_⟩ := opens.row long
  have here : (m.firsts ++ (shape.others (fields.map (·.1))).take (shape.before false (shape.own_at own))).length = pattern.params + shape.before false (shape.own_at own) := by rw [List.length_append, List.length_take, others_long, firsts_]; omega
  rw [at_type, standing_applied] at rest_
  -- so it is that type, at the indices stated
  have same : one.of = shape.kin own := by
    have heads := congrArg Term.head rest_
    rw [Term.head_applied, Term.head_applied] at heads
    have ids : (pattern.kin one.of).type = (pattern.kin (shape.kin own)).type := by simpa [word, Term.head, Term.standing, Term.placed] using heads
    have one : one.of < pattern.types.length := by rw [types, List.length_map]; exact types_low
    have other : shape.kin own < pattern.types.length := by rw [types, List.length_map]; exact which
    exact (single.getElem_inj (hi := one) (hj := other)).mp (by simpa [types, kin_is types_low, kin_is which] using ids)
  have given_ := congrArg Term.arguments rest_
  rw [arguments_applied, arguments_applied] at given_
  refine ⟨same, long, each, ?_⟩
  · rw [indices, show given = _ from given_, params]
    rw [show ((pattern.word (pattern.kin (shape.kin own)).type).standing _ _).arguments = [] from rfl, List.nil_append]
    refine List.drop_left' ?_
    simp [binders]
/-- The hypothesis for a value of the block's own types is as it is stated. -/
theorem hope_is (for_ : m.For pattern block frame found) (single : pattern.types.Nodup) (said : pattern.Says) (right : m.Right world h block frame found) {kin : Kin} {shape : Shape} (among : kin ∈ pattern.kinds) (inside : shape ∈ kin.cases) {fields : List (Int × Term)} (size : fields.length = shape.size)
    {own : Nat} (few : own < shape.holds) {one : Induction} (there : fields[shape.own_at own]? = some (one.field, (pattern.alone_at shape (shape.own_at own)).standing (m.firsts ++ (shape.others (fields.map (·.1))).take (shape.before false (shape.own_at own)))))
    (inducts : one.hypothesis.2 = Term.over false one.binders (m.motive one.of one.indices ((Term.free one.field).applied (variables_of one.binders)))) {before earlier : List Int} {place : Nat} (before_ : before.length = place) (earlier_ : earlier.length = own)
    {given : List Term} (opens : Opens h ((pattern.alone_at shape (shape.own_at own)).standing (m.firsts ++ (shape.others (fields.map (·.1))).take (shape.before false (shape.own_at own)))) one.binders ((m.types.getD one.of (.bound 0)).applied given)) (low : one.of < m.types.length) (indices : one.indices = given.drop m.parameters.length)
    (apart : (m.firsts ++ (m.goals ++ before) ++ (fields.map (·.1) ++ earlier) ++ one.binders.map (·.1)).Nodup) :
    one.hypothesis.2 = (pattern.hope shape place own).standing (m.firsts ++ (m.goals ++ before) ++ (fields.map (·.1) ++ earlier)) := by
  obtain ⟨params, _⟩ := right.first for_
  have which := said.own kin among shape inside own few
  have goals_ : m.goals.length = pattern.kinds.length := by rw [List.length_map, right.motives.1, for_.long]
  have firsts_ : m.firsts.length = pattern.params := by rw [List.length_map]; exact params
  have place_is : shape.own_at own = (shape.places true)[own] := Shape.own_at_is ⟨own, few⟩
  have place_low : shape.own_at own < shape.size := by rw [place_is]; exact Shape.places_low (own := true) ⟨own, few⟩
  have turns : shape.turns[shape.own_at own]?.map Option.isSome = some true := by rw [place_is]; exact Shape.places_are.mp (List.getElem_mem few)
  have number : shape.before true (shape.own_at own) = own := by rw [place_is]; exact Shape.before_at (own := true) ⟨own, few⟩
  have size_ : (fields.map (·.1)).length = shape.size := by rw [List.length_map]; exact size
  have others_long : (shape.others (fields.map (·.1))).length = shape.fields := List.length_map _
  have before_low : shape.before false (shape.own_at own) ≤ shape.fields := Shape.before_low
  obtain ⟨same, long, each, indices⟩ := opened_is for_ single said right among inside size few opens low indices
  have held_ : (fields.map (·.1) ++ earlier).length = shape.size + own := by rw [List.length_append, size_, earlier_]
  have middle_ : (m.goals ++ before).length = place + pattern.kinds.length := by rw [List.length_append, goals_, before_]; omega
  have stand : ∀ at_, at_ < shape.own_at own → (fields.map (·.1) ++ earlier)[at_]? = (fields.map (·.1))[at_]? := fun at_ less => List.getElem?_append_left (by omega)
  generalize front_is : m.firsts ++ (m.goals ++ before) ++ (fields.map (·.1) ++ earlier) = front at apart ⊢
  have front_long : front.length = pattern.params + (place + pattern.kinds.length) + (shape.size + own) := by rw [← front_is, List.length_append, List.length_append, firsts_, middle_, held_]
  -- what is said over the parameters and the others before the value is so said from past all these
  have seen {inner : Nat} {term : Term} (loose : term.loose ≤ inner + (shape.before false (shape.own_at own) + pattern.params)) {more : List Int} (few : more.length = inner) :
      (shape.seen_in inner (shape.own_at own) (shape.size + own) (place + pattern.kinds.length) term).standing (front ++ more) = term.standing (m.firsts ++ (shape.others (fields.map (·.1))).take (shape.before false (shape.own_at own)) ++ more) := by
    have := seen_beyond (firsts := m.firsts) (middle := m.goals ++ before) (held := fields.map (·.1) ++ earlier) (more := more) size_ (Nat.le_of_lt place_low) stand (term := term) (by rw [firsts_]; exact loose) few
    rwa [held_, middle_, front_is] at this
  have arms := said.arms kin among shape inside own few
  have aims_ := said.aims kin among shape inside own few
  have keys_long : (one.binders.map (·.1)).length = shape.arms own := by rw [List.length_map]; exact long
  have goal_ : ((variables_of m.motives).getD one.of (.bound 0)) = .free (m.goals[shape.kin own]'(goals_ ▸ which)) := by
    rw [same, List.getD_eq_getElem?_getD, variables_of, List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_map] at goals_; omega)]; simp [Making.goals]
  have body : m.motive one.of one.indices ((Term.free one.field).applied (variables_of one.binders)) =
      (Term.apply ((Term.bound (shape.size + own + shape.arms own + place + (pattern.kinds.length - 1 - shape.kin own))).applied (pattern.aims shape own (shape.size + own) (place + pattern.kinds.length))) ((Term.bound (shape.size + own - 1 - shape.own_at own + shape.arms own)).applied (binders (shape.arms own) 0))).standing (front ++ one.binders.map (·.1)) := by
    have whole : (front ++ one.binders.map (·.1)).length = pattern.params + (place + pattern.kinds.length) + (shape.size + own) + shape.arms own := by rw [List.length_append, front_long, keys_long]
    rw [Making.motive, goal_, ← applied_more, show ∀ a b : Term, (Term.apply a b).standing (front ++ one.binders.map (·.1)) = .apply (a.standing (front ++ one.binders.map (·.1))) (b.standing (front ++ one.binders.map (·.1))) from fun _ _ => rfl]
    refine congr (congrArg Term.apply ?_) ?_
    · rw [Term.standing, applied_placed]
      refine congr (congrArg Term.applied (bound_standing (by omega) ?_).symm) ?_
      · rw [whole, ← front_is, List.append_assoc, List.append_assoc, List.getElem?_append_right (by rw [firsts_]; omega), List.append_assoc, List.getElem?_append_left (by rw [firsts_, goals_]; omega), firsts_]
        rw [show pattern.params + (place + pattern.kinds.length) + (shape.size + own) + shape.arms own - 1 - (shape.size + own + shape.arms own + place + (pattern.kinds.length - 1 - shape.kin own)) - pattern.params = shape.kin own by omega]
        exact List.getElem?_eq_getElem _
      · rw [indices, aims, List.map_map, List.map_map]
        exact List.map_congr_left fun i less => (seen (by have := (aims_ i (List.mem_range.mp less)).1; omega) keys_long).symm
    · rw [Term.standing, applied_placed]
      refine congr (congrArg Term.applied (bound_standing (by omega) ?_).symm) ?_
      · rw [whole, ← front_is, List.append_assoc, List.getElem?_append_right (by rw [List.length_append, firsts_, middle_]; omega), List.append_assoc, List.getElem?_append_left (by rw [List.length_append, firsts_, middle_, size_]; omega), List.length_append, firsts_, middle_]
        rw [show pattern.params + (place + pattern.kinds.length) + (shape.size + own) + shape.arms own - 1 - (shape.size + own - 1 - shape.own_at own + shape.arms own) - (pattern.params + (place + pattern.kinds.length)) = shape.own_at own by omega]
        rw [List.getElem?_map, there]; rfl
      · have := binders_within (front := front) (middle := one.binders.map (·.1)) (more := []) (depth := 0)
        rw [List.append_nil, keys_long] at this
        exact Eq.trans (by rw [variables_of, List.map_map]; rfl) this.symm
  rw [inducts, body, hope, ← long]
  refine over_row apart (fun at_ one' is => ?_) (fun at_ less => ?_) ?_ ?_
  · have less := (List.getElem?_eq_some_iff.mp is).1
    rw [each at_ one' is, Shape.arms_seen]
    exact (seen (by have := (arms at_ (by omega)).1; omega) (by simp; omega)).symm
  · have := Shape.seen_shut (shape := shape) (inner := at_) (place := shape.own_at own) (depth := shape.size + own) (gap := place + pattern.kinds.length) (params := pattern.params) (term := shape.arm own at_) ⟨(arms at_ (by omega)).2.1, by have := (arms at_ (by omega)).1; omega⟩ (fun _ => by omega)
    rw [Shape.arms_seen, front_long]; exact ⟨this.1, by have := this.2; omega⟩
  · refine List.append_eq_nil_iff.mpr ⟨applied_shut rfl fun one among => ?_, applied_shut rfl fun one among => ((own_binders (outer := shape.arms own) (by omega)) one among).1⟩
    obtain ⟨i, less, rfl⟩ := List.mem_map.mp among
    rw [Shape.seen_in, renumbered_frees]; exact (aims_ i (List.mem_range.mp less)).2.1
  · rw [front_long, long]
    refine Nat.max_le.mpr ⟨applied_loose (by simp only [Term.loose]; omega) fun one among => ?_, applied_loose (by simp only [Term.loose]; omega) fun one among => ((own_binders (by omega)) one among).2⟩
    obtain ⟨i, less, rfl⟩ := List.mem_map.mp among
    have := (Shape.seen_shut (shape := shape) (inner := shape.arms own) (place := shape.own_at own) (depth := shape.size + own) (gap := place + pattern.kinds.length) (params := pattern.params) (term := shape.aim own i) ⟨(aims_ i (List.mem_range.mp less)).2.1, by have := (aims_ i (List.mem_range.mp less)).1; omega⟩ (fun _ => by omega)).2
    omega
/-- What stands in one of these lists taken together stands so far in one of them, and so it is in each others of the same lengths. -/
theorem flatten_at {α : Type} : ∀ {rows : List (List α)} {place : Nat} {one : α}, rows.flatten[place]? = some one → ∃ (row at_ : Nat) (these : List α), rows[row]? = some these ∧ these[at_]? = some one ∧ place = ((rows.take row).map List.length).sum + at_ := by
  intro rows
  induction rows with
  | nil => intro _ _ is; cases is
  | cons first rest ih =>
    intro place one is
    rw [List.flatten_cons] at is
    by_cases low : place < first.length
    · rw [List.getElem?_append_left low] at is; exact ⟨0, place, first, rfl, is, by simp⟩
    · rw [List.getElem?_append_right (by omega)] at is
      obtain ⟨row, at_, these, there, is, same⟩ := ih is
      exact ⟨row + 1, at_, these, there, is, by rw [List.take_succ_cons, List.map_cons, List.sum_cons]; omega⟩
theorem at_flatten {α : Type} : ∀ {rows : List (List α)} {row at_ : Nat} {these : List α} {one : α}, rows[row]? = some these → these[at_]? = some one → rows.flatten[((rows.take row).map List.length).sum + at_]? = some one := by
  intro rows
  induction rows with
  | nil => intro _ _ _ _ is; cases is
  | cons first rest ih =>
    intro row at_ these one there is
    cases row with
    | zero => cases there; rw [List.flatten_cons]; simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp is).1]; exact is
    | succ row => rw [List.flatten_cons, List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem?_append_right (by omega), show first.length + ((rest.take row).map List.length).sum + at_ - first.length = ((rest.take row).map List.length).sum + at_ by omega]; exact ih there is
theorem lies_shut (said : pattern.Says) {kin : Kin} {shape : Shape} (among : kin ∈ pattern.kinds) (inside : shape ∈ kin.cases) {gap place : Nat} (low : place < shape.size) : (pattern.lies shape gap place).frees = [] ∧ (pattern.lies shape gap place).loose ≤ pattern.params + gap + place := by
  have positive : 0 < shape.before false place → 0 < place := fun some_ => by
    rcases Nat.eq_zero_or_pos place with rfl | is
    · have : shape.before false 0 = 0 := by simp [Shape.before]
      omega
    · exact is
  unfold lies
  split
  · next turns =>
    have few : shape.before true place < shape.holds := Shape.before_holds turns
    have own_ : shape.own_at (shape.before true place) = place := by
      obtain ⟨own, less, is⟩ := List.getElem_of_mem (Shape.places_are.mpr turns)
      have := Shape.before_at (own := true) ⟨own, less⟩
      simp only [Fin.getElem_fin] at this
      rw [is] at this; rw [this, Shape.own_at_is ⟨own, less⟩]; exact is
    have arms := said.arms kin among shape inside _ few
    have aims := said.aims kin among shape inside _ few
    rw [own_] at arms aims
    have arm (at_ : Nat) (less : at_ < shape.arms (shape.before true place)) := Shape.seen_shut (shape := shape) (inner := at_) (place := place) (depth := place) (gap := gap) (params := pattern.params) (term := shape.arm (shape.before true place) at_) ⟨(arms at_ less).2.1, by have := (arms at_ less).1; omega⟩ positive
    have aim (i : Nat) (less : i < (pattern.kin (shape.kin (shape.before true place))).indices) := Shape.seen_shut (shape := shape) (inner := shape.arms (shape.before true place)) (place := place) (depth := place) (gap := gap) (params := pattern.params) (term := shape.aim (shape.before true place) i) ⟨(aims i less).2.1, by have := (aims i less).1; omega⟩ positive
    have last := at_shut (pattern := pattern) (place := shape.kin (shape.before true place)) (depth := place + gap + shape.arms (shape.before true place)) (indices := pattern.aims shape (shape.before true place) place gap) (outer := pattern.params + gap + place + shape.arms (shape.before true place)) (by omega) fun index among => by
      obtain ⟨i, less, rfl⟩ := List.mem_map.mp among
      rw [own_]; have := aim i (List.mem_range.mp less); exact ⟨this.1, by have := this.2; omega⟩
    exact ⟨gathered_frees (fun at_ less => by rw [Shape.arms_seen, own_]; exact (arm at_ less).1) last.1, gathered_loose (fun at_ less => by rw [Shape.arms_seen, own_]; have := (arm at_ less).2; omega) last.2⟩
  · next other =>
    have turns : shape.turns[place]?.map Option.isSome = some false := by rw [List.getElem?_eq_getElem low] at other ⊢; simpa using other
    obtain ⟨field, less, is⟩ := List.getElem_of_mem (Shape.places_are.mpr turns)
    have before_ := Shape.before_at (own := false) ⟨field, less⟩
    simp only [Fin.getElem_fin] at before_
    rw [is] at before_
    have field_ := said.fields kin among shape inside field less
    have := Shape.seen_shut (shape := shape) (inner := 0) (place := place) (depth := place) (gap := gap) (params := pattern.params) (term := shape.field (shape.before false place)) (by rw [before_]; exact ⟨field_.2.1, by have := field_.1; omega⟩) positive
    exact ⟨this.1, Nat.le_trans this.2 (by omega)⟩
theorem hope_shut (said : pattern.Says) {kin : Kin} {shape : Shape} (among : kin ∈ pattern.kinds) (inside : shape ∈ kin.cases) {place own : Nat} (few : own < shape.holds) : (pattern.hope shape place own).frees = [] ∧ (pattern.hope shape place own).loose ≤ pattern.params + (place + pattern.kinds.length) + (shape.size + own) := by
  have which := said.own kin among shape inside own few
  have place_low : shape.own_at own < shape.size := by rw [Shape.own_at_is ⟨own, few⟩]; exact Shape.places_low (own := true) ⟨own, few⟩
  have arms := said.arms kin among shape inside own few
  have aims := said.aims kin among shape inside own few
  have arm (at_ : Nat) (less : at_ < shape.arms own) := Shape.seen_shut (shape := shape) (inner := at_) (place := shape.own_at own) (depth := shape.size + own) (gap := place + pattern.kinds.length) (params := pattern.params) (term := shape.arm own at_) ⟨(arms at_ less).2.1, by have := (arms at_ less).1; omega⟩ (fun _ => by omega)
  have aim (i : Nat) (less : i < (pattern.kin (shape.kin own)).indices) := Shape.seen_shut (shape := shape) (inner := shape.arms own) (place := shape.own_at own) (depth := shape.size + own) (gap := place + pattern.kinds.length) (params := pattern.params) (term := shape.aim own i) ⟨(aims i less).2.1, by have := (aims i less).1; omega⟩ (fun _ => by omega)
  constructor
  · refine gathered_frees (fun at_ less => (arm at_ less).1) (List.append_eq_nil_iff.mpr ⟨applied_shut rfl fun one among => ?_, applied_shut rfl fun one among => ((own_binders (outer := shape.arms own) (by omega)) one among).1⟩)
    obtain ⟨i, less, rfl⟩ := List.mem_map.mp among; exact (aim i (List.mem_range.mp less)).1
  · refine gathered_loose (fun at_ less => by have := (arm at_ less).2; rw [Shape.arms_seen]; omega) (Nat.max_le.mpr ⟨applied_loose (by simp only [Term.loose]; omega) fun one among => ?_, applied_loose (by simp only [Term.loose]; omega) fun one among => ((own_binders (by omega)) one among).2⟩)
    obtain ⟨i, less, rfl⟩ := List.mem_map.mp among; have := (aim i (List.mem_range.mp less)).2; omega
theorem made_shut (said : pattern.Says) {kind place : Nat} {kin : Kin} {shape : Shape} (there : pattern.kinds[kind]? = some kin) (inside : shape ∈ kin.cases) :
    let last : Term := .apply ((Term.bound (shape.size + shape.holds + place + (pattern.kinds.length - 1 - kind))).applied (targets (pattern.kin kind).indices shape (shape.size + shape.holds) (place + pattern.kinds.length))) (pattern.at_case shape (shape.size + shape.holds + (place + pattern.kinds.length)) shape.holds)
    last.frees = [] ∧ last.loose ≤ pattern.params + (place + pattern.kinds.length) + (shape.size + shape.holds) := by
  have low := (List.getElem?_eq_some_iff.mp there).1
  have kin_ : pattern.kin kind = kin := (kin_is low).trans (List.getElem?_eq_some_iff.mp there).2
  have target : ∀ one ∈ targets (pattern.kin kind).indices shape (shape.size + shape.holds) (place + pattern.kinds.length), one.frees = [] ∧ one.loose ≤ pattern.params + (place + pattern.kinds.length) + (shape.size + shape.holds) := fun one among => by
    obtain ⟨i, less, rfl⟩ := List.mem_map.mp among
    have there := said.targets kin (List.mem_of_getElem? there) shape inside i (kin_ ▸ List.mem_range.mp less)
    have some_ : 0 < shape.before false shape.size → 0 < shape.size + shape.holds := fun is => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le is (Nat.le_trans Shape.before_low (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)))) (Nat.le_add_right _ _)
    have := Shape.seen_shut (shape := shape) (inner := 0) (place := shape.size) (depth := shape.size + shape.holds) (gap := place + pattern.kinds.length) (params := pattern.params) (term := shape.target i) ⟨there.2.1, by rw [Shape.before_end]; exact Nat.le_trans there.1 (Nat.le_of_eq (Nat.zero_add _).symm)⟩ some_
    exact ⟨this.1, Nat.le_trans this.2 (by omega)⟩
  have case_ : ∀ one ∈ binders pattern.params (shape.size + shape.holds + (place + pattern.kinds.length)) ++ binders shape.size shape.holds, one.frees = [] ∧ one.loose ≤ pattern.params + (place + pattern.kinds.length) + (shape.size + shape.holds) := fun one among => (List.mem_append.mp among).elim (own_binders (by omega) one) (own_binders (by omega) one)
  exact ⟨List.append_eq_nil_iff.mpr ⟨applied_shut rfl fun one among => (target one among).1, applied_shut rfl fun one among => (case_ one among).1⟩,
    Nat.max_le.mpr ⟨applied_loose (by simp only [Term.loose]; omega) fun one among => (target one among).2, applied_loose (Nat.zero_le _) fun one among => (case_ one among).2⟩⟩
theorem minor_shut (said : pattern.Says) {kind place : Nat} {kin : Kin} {shape : Shape} (there : pattern.kinds[kind]? = some kin) (inside : shape ∈ kin.cases) (is : pattern.shapes[place]? = some (kind, shape)) : (pattern.minor place).frees = [] ∧ (pattern.minor place).loose ≤ pattern.params + (place + pattern.kinds.length) := by
  have among := List.mem_of_getElem? there
  have last := made_shut (place := place) said there inside
  rw [minor_hope is]
  exact ⟨gathered_frees (fun at_ less => (lies_shut said among inside less).1) (gathered_frees (fun own few => (hope_shut said among inside few).1) last.1),
    gathered_loose (fun at_ less => (lies_shut said among inside less).2) (gathered_loose (fun own few => by have := (hope_shut (place := place) said among inside few).2; omega) (by have := last.2; omega))⟩
theorem goal_shut (said : pattern.Says) {place : Nat} (low : place < pattern.kinds.length) : (pattern.goal place).frees = [] ∧ (pattern.goal place).loose ≤ pattern.params := by
  have among := kin_is low ▸ List.getElem_mem low
  have last := at_shut (pattern := pattern) (place := place) (depth := (pattern.kin place).indices) (indices := binders (pattern.kin place).indices 0) (outer := pattern.params + (pattern.kin place).indices) (by omega) (own_binders (by omega))
  exact ⟨gathered_frees (fun at_ less => (said.indices _ among at_ less).2.1) (List.append_eq_nil_iff.mpr ⟨last.1, rfl⟩), gathered_loose (fun at_ less => by have := (said.indices _ among at_ less).1; omega) (Nat.max_le.mpr ⟨last.2, Nat.zero_le _⟩)⟩
theorem motive_shut (said : pattern.Says) {place : Nat} (low : place < pattern.kinds.length) : (pattern.motive place).frees = [] ∧ (pattern.motive place).loose ≤ pattern.params + place := by
  have := goal_shut said low
  rw [motive_goal]
  exact ⟨renumbered_frees.trans this.1, by have := renumbered_loose (new := (· + place)) (from_ := pattern.params) (to := pattern.params + place) (fun index less => Nat.add_lt_add_right less place) (t := pattern.goal place) (depth := 0) (Nat.le_trans this.2 (Nat.le_of_eq (Nat.zero_add _).symm)); rw [Nat.zero_add] at this; exact this⟩
/-- The variables of what shows it at each case. -/
abbrev _root_.Language.Kernel.Making.shows (m : Making) : List Int := m.minors.flatten.map (·.premise.1)
theorem _root_.Language.Kernel.Making.shared_keys (m : Making) : m.shared.map (·.1) = m.firsts ++ m.goals ++ m.shows := by simp only [Making.shared, Making.shows, Making.firsts, Making.goals, List.map_append, List.map_map]; rfl
/-- What the rules make at each case of the block: the case, its fields as they stand, and the hypothesis for each value of the block's own types. -/
structure Stood (m : Making) (pattern : Pattern) (kind : Nat) (kin : Kin) (shape : Shape) (minor : Minor) (place : Nat) : Prop where
  kin_is : pattern.kinds[kind]? = some kin
  among : shape ∈ kin.cases
  shapes : pattern.shapes[place]? = some (kind, shape)
  size : minor.fields.length = shape.size
  holds : minor.inductions.length = shape.holds
  field : ∀ (at_ : Nat) one, minor.fields[at_]? = some one → one.2 = (pattern.alone_at shape at_).standing (m.firsts ++ (shape.others (minor.fields.map (·.1))).take (shape.before false at_))
  indices : minor.indices = ((List.range kin.indices).map shape.target).map (·.standing (m.firsts ++ shape.others (minor.fields.map (·.1))))
  own : ∀ (own : Nat) one, minor.inductions[own]? = some one → ∀ before : List Int, before.length = place → before = m.shows.take place → one.hypothesis.2 = (pattern.hope shape place own).standing (m.firsts ++ (m.goals ++ before) ++ (minor.fields.map (·.1) ++ (minor.inductions.map (·.hypothesis.1)).take own))
  opened : ∀ (own : Nat) one, minor.inductions[own]? = some one → one.of = shape.kin own ∧ one.binders.length = shape.arms own ∧ (∀ (at_ : Nat) binder, one.binders[at_]? = some binder → binder.2 = (shape.arm own at_).standing (m.firsts ++ (shape.others (minor.fields.map (·.1))).take (shape.before false (shape.own_at own)) ++ (one.binders.map (·.1)).take at_)) ∧
    one.indices = ((List.range (pattern.kin (shape.kin own)).indices).map (shape.aim own)).map (·.standing (m.firsts ++ (shape.others (minor.fields.map (·.1))).take (shape.before false (shape.own_at own)) ++ one.binders.map (·.1)))
  fields : (m.firsts ++ m.goals ++ m.shows ++ minor.fields.map (·.1)).Nodup
  apart : ∀ (own : Nat) one, minor.inductions[own]? = some one → (m.firsts ++ m.goals ++ m.shows ++ minor.fields.map (·.1) ++ one.binders.map (·.1)).Nodup
  binder : ∀ (own : Nat) one, minor.inductions[own]? = some one → minor.fields[shape.own_at own]?.map (·.1) = some one.field
theorem _root_.Language.Kernel.Making.Right.stood (for_ : m.For pattern block frame found) (single : pattern.types.Nodup) (said : pattern.Says) (right : m.Right world h block frame found) (written : m.Written h) {place : Nat} {minor : Minor} (there : m.minors.flatten[place]? = some minor) :
    ∃ (kind : Nat) (kin : Kin) (shape : Shape) (at_ : Nat) (facts : CaseFound), Stood m pattern kind kin shape minor place ∧ kin.cases[at_]? = some shape ∧ m.Asks world h kind (pattern.case_type kind shape) (pattern.word shape.id) facts minor := by
  obtain ⟨kind, at_, row, row_is, minor_is, place_is⟩ := flatten_at there
  have params := (right.first for_).1
  have firsts_ : m.firsts.length = pattern.params := by rw [List.length_map]; exact params
  have low : kind < pattern.kinds.length := by have := (List.getElem?_eq_some_iff.mp row_is).1; rw [right.minors.1, for_.long] at this; exact this
  have kin_there := List.getElem?_eq_getElem low
  -- the rows of what shows it are as long as the cases are many
  have each : ∀ (kind : Nat) kin row, pattern.kinds[kind]? = some kin → m.minors[kind]? = some row → row.length = kin.cases.length := fun kind kin row there row_is => by
    obtain ⟨type, type_is, _, cases_⟩ := for_.written kind kin there
    have := (right.minors.2 kind type row type_is row_is).1; rw [cases_, List.length_map] at this; exact this
  obtain ⟨type, type_is, _, cases_⟩ := for_.written kind _ kin_there
  obtain ⟨count, asks⟩ := right.minors.2 kind type row type_is row_is
  rw [cases_, List.length_map] at count
  have at_low : at_ < pattern.kinds[kind].cases.length := count ▸ (List.getElem?_eq_some_iff.mp minor_is).1
  have shape_is := List.getElem?_eq_getElem at_low
  have among := List.getElem_mem low
  have inside := List.getElem_mem at_low
  obtain ⟨facts, facts_is, fields_is, recursive_is⟩ := for_.found kind _ kin_there at_ _ shape_is
  have asks := asks at_ (pattern.case_type kind pattern.kinds[kind].cases[at_]) facts (pattern.word pattern.kinds[kind].cases[at_].id) minor (by rw [cases_, List.getElem?_map, shape_is]; rfl) facts_is (by rw [for_.cases, List.getD_eq_getElem?_getD, List.getElem?_map, kin_there]; simp [shape_is]) minor_is
  refine ⟨kind, _, _, at_, facts, ?_, shape_is, asks⟩
  generalize shape_eq : pattern.kinds[kind].cases[at_] = shape at *
  generalize kin_eq : pattern.kinds[kind] = kin at *
  have size : minor.fields.length = shape.size := asks.long.trans fields_is
  have size_ : (minor.fields.map (·.1)).length = shape.size := by rw [List.length_map]; exact size
  have kin_ : pattern.kin kind = kin := (kin_is low).trans kin_eq
  obtain ⟨rest, opens, indices_⟩ := asks.opens
  rw [case_type, within_is params] at opens
  obtain ⟨field_, rest_⟩ := opens.row size
  have field : ∀ (at_ : Nat) one, minor.fields[at_]? = some one → one.2 = (pattern.alone_at shape at_).standing (m.firsts ++ (shape.others (minor.fields.map (·.1))).take (shape.before false at_)) := fun at_ one is => by
    have := lies_among (middle := []) said among inside firsts_ size_ (size ▸ (List.getElem?_eq_some_iff.mp is).1)
    rw [List.append_nil] at this
    exact (field_ at_ one is).trans this
  have hyps : minor.inductions.length = shape.holds := by rw [asks.inductions.1, recursive_is, List.length_map]
  have shapes_ : pattern.shapes[place]? = some (kind, shape) := by
    have lengths : ((pattern.kinds.mapIdx fun place kin => kin.cases.map (place, ·)).take kind).map List.length = (m.minors.take kind).map List.length := by
      refine List.ext_getElem? fun at_ => ?_
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_take, List.getElem?_take, List.getElem?_mapIdx]
      split
      · next less =>
        have one := List.getElem?_eq_getElem (l := pattern.kinds) (by omega : at_ < _)
        have other := List.getElem?_eq_getElem (l := m.minors) (by rw [right.minors.1, for_.long]; omega : at_ < _)
        rw [one, other]; simp [each at_ _ _ one other]
      · rfl
    rw [shapes, place_is, ← lengths]
    exact at_flatten (by rw [List.getElem?_mapIdx, kin_there]; rfl) (by rw [List.getElem?_map, shape_is]; rfl)
  have induced : ∀ (own : Nat) one, minor.inductions[own]? = some one → own < shape.holds ∧ minor.fields[shape.own_at own]? = some (one.field, (pattern.alone_at shape (shape.own_at own)).standing (m.firsts ++ (shape.others (minor.fields.map (·.1))).take (shape.before false (shape.own_at own)))) ∧ m.Inducts world h minor.fields one := fun own one is => by
    have few : own < shape.holds := hyps ▸ (List.getElem?_eq_some_iff.mp is).1
    obtain ⟨_, ⟨type, there⟩, inducts⟩ := asks.inductions.2 own one (shape.own_at own + 1) is (by rw [recursive_is, List.getElem?_map, List.getElem?_eq_getElem few, Shape.own_at_is ⟨own, few⟩]; rfl)
    rw [Nat.add_sub_cancel] at there
    refine ⟨few, ?_, inducts⟩
    rw [there, ← field _ _ there]
  refine ⟨kin_there, inside, shapes_, size, hyps, field, ?_, fun own one is before before_ before_is => ?_, fun own one is => ?_, ?_, fun own one is => ?_, fun own one is => by rw [(induced own one is).2.1]; rfl⟩
  · rw [indices_, rest_, at_type, standing_applied, arguments_applied, params, show ((pattern.word (pattern.kin kind).type).standing _ _).arguments = [] from rfl, List.nil_append]
    refine (List.drop_left' (by simp [binders])).trans ?_
    rw [kin_, targets, List.map_map, List.map_map]
    refine List.map_congr_left fun i less => ?_
    have := Shape.seen_among (shape := shape) (parameters := m.firsts) (middle := []) (held := minor.fields.map (·.1)) (entered := minor.fields.map (·.1)) (place := shape.size) (depth := 0) (term := shape.target i) size_ (Nat.le_refl _) (fun _ _ => rfl)
      (by rw [Shape.before_end, firsts_]; exact Nat.le_trans (said.targets kin among shape inside i (List.mem_range.mp less)).1 (Nat.le_of_eq (Nat.zero_add _).symm))
    rw [size_, List.append_nil, Shape.before_end, List.take_of_length_le (l := shape.others (minor.fields.map (·.1))) (Nat.le_of_eq (List.length_map _))] at this
    exact this
  · obtain ⟨few, there', inducts⟩ := induced own one is
    obtain ⟨⟨given, opens, low_, indices⟩, apart⟩ := written row (List.mem_of_getElem? row_is) minor (List.mem_of_getElem? minor_is) one (List.mem_of_getElem? is) _ (List.mem_of_getElem? there')
    refine hope_is for_ single said right among inside size few there' inducts.is before_ (by rw [List.length_take, List.length_map]; omega) opens low_ indices ?_
    rw [List.map_append, List.map_append, Making.shared_keys] at apart
    refine apart.sublist (List.Sublist.append ?_ (List.Sublist.refl _))
    rw [before_is, ← List.append_assoc m.firsts, ← List.append_assoc _ (minor.fields.map _), List.map_map]
    exact List.Sublist.append (List.Sublist.append (List.Sublist.append (List.Sublist.refl _) (List.take_sublist ..)) (List.Sublist.refl _)) (List.take_sublist ..)
  · obtain ⟨few, there', _⟩ := induced own one is
    obtain ⟨⟨given, opens, low_, indices⟩, _⟩ := written row (List.mem_of_getElem? row_is) minor (List.mem_of_getElem? minor_is) one (List.mem_of_getElem? is) _ (List.mem_of_getElem? there')
    exact opened_is for_ single said right among inside size few opens low_ indices
  · have := asks.apart
    rw [List.map_append, List.map_append, Making.shared_keys] at this
    exact this.sublist (List.sublist_append_left ..)
  · obtain ⟨_, there', _⟩ := induced own one is
    obtain ⟨_, apart⟩ := written row (List.mem_of_getElem? row_is) minor (List.mem_of_getElem? minor_is) one (List.mem_of_getElem? is) _ (List.mem_of_getElem? there')
    rw [List.map_append, List.map_append, Making.shared_keys] at apart
    exact apart.sublist (List.Sublist.append (List.sublist_append_left ..) (List.Sublist.refl _))
/-- The variables of what a recursor asks for before the case of this place, given all it holds and what is shown of it: the rows they stand in. -/
structure Rows (m : Making) (pattern : Pattern) (shape : Shape) (minor : Minor) (place : Nat) : Prop where
  firsts : m.firsts.length = pattern.params
  middle : (m.goals ++ m.shows.take place).length = place + pattern.kinds.length
  goals : m.goals.length = pattern.kinds.length
  held : (minor.fields.map (·.1) ++ minor.inductions.map (·.hypothesis.1)).length = shape.size + shape.holds
/-- What shows it at each case is asked for as it is stated. -/
theorem _root_.Language.Kernel.Making.Right.premise (for_ : m.For pattern block frame found) (single : pattern.types.Nodup) (said : pattern.Says) (right : m.Right world h block frame found) (written : m.Written h) {place : Nat} {minor : Minor} (there : m.minors.flatten[place]? = some minor) :
    minor.premise.2 = (pattern.minor place).standing (m.firsts ++ (m.goals ++ m.shows.take place)) := by
  obtain ⟨kind, kin, shape, at_, facts, stood, shape_is, asks⟩ := right.stood for_ single said written there
  have low := (List.getElem?_eq_some_iff.mp stood.kin_is).1
  have among := List.mem_of_getElem? stood.kin_is
  have kin_ : pattern.kin kind = kin := (kin_is low).trans (List.getElem?_eq_some_iff.mp stood.kin_is).2
  have params := (right.first for_).1
  have firsts_ : m.firsts.length = pattern.params := by rw [List.length_map]; exact params
  have goals_ : m.goals.length = pattern.kinds.length := by rw [List.length_map, right.motives.1, for_.long]
  have before_ : (m.shows.take place).length = place := by have := (List.getElem?_eq_some_iff.mp there).1; rw [List.length_take, List.length_map]; omega
  have middle_ : (m.goals ++ m.shows.take place).length = place + pattern.kinds.length := by rw [List.length_append, goals_, before_]; omega
  have size_ : (minor.fields.map (·.1)).length = shape.size := by rw [List.length_map]; exact stood.size
  have hyps_ : (minor.inductions.map (·.hypothesis.1)).length = shape.holds := by rw [List.length_map]; exact stood.holds
  have keys_ : (minor.fields ++ minor.inductions.map (·.hypothesis)).map (·.1) = minor.fields.map (·.1) ++ minor.inductions.map (·.hypothesis.1) := by rw [List.map_append, List.map_map]; rfl
  have held_ : (minor.fields.map (·.1) ++ minor.inductions.map (·.hypothesis.1)).length = shape.size + shape.holds := by rw [List.length_append, size_, hyps_]
  have targets_ := said.targets kin among shape stood.among
  generalize front_is : m.firsts ++ (m.goals ++ m.shows.take place) = front
  have front_long : front.length = pattern.params + (place + pattern.kinds.length) := by rw [← front_is, List.length_append, firsts_, middle_]
  let last : Term := .apply ((Term.bound (shape.size + shape.holds + place + (pattern.kinds.length - 1 - kind))).applied (targets (pattern.kin kind).indices shape (shape.size + shape.holds) (place + pattern.kinds.length))) (pattern.at_case shape (shape.size + shape.holds + (place + pattern.kinds.length)) shape.holds)
  have whole : (front ++ (minor.fields ++ minor.inductions.map (·.hypothesis)).map (·.1)).length = pattern.params + (place + pattern.kinds.length) + (shape.size + shape.holds) := by rw [List.length_append, front_long, keys_, held_]
  have body : m.motive kind minor.indices ((pattern.word shape.id).applied (variables_of m.parameters ++ variables_of minor.fields)) = last.standing (front ++ (minor.fields ++ minor.inductions.map (·.hypothesis)).map (·.1)) := by
    have goal_ : ((variables_of m.motives).getD kind (.bound 0)) = .free (m.goals[kind]'(goals_ ▸ low)) := by
      rw [List.getD_eq_getElem?_getD, variables_of, List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_map] at goals_; omega)]; simp [Making.goals]
    rw [Making.motive, goal_, ← applied_more, show ∀ a b : Term, (Term.apply a b).standing (front ++ (minor.fields ++ minor.inductions.map (·.hypothesis)).map (·.1)) = .apply (a.standing _) (b.standing _) from fun _ _ => rfl]
    refine congr (congrArg Term.apply ?_) ?_
    · rw [Term.standing, applied_placed]
      refine congr (congrArg Term.applied (bound_standing (by omega) ?_).symm) ?_
      · rw [whole, ← front_is, List.append_assoc, List.getElem?_append_right (by rw [firsts_]; omega), List.append_assoc, List.getElem?_append_left (by rw [firsts_, goals_]; omega), firsts_]
        rw [show pattern.params + (place + pattern.kinds.length) + (shape.size + shape.holds) - 1 - (shape.size + shape.holds + place + (pattern.kinds.length - 1 - kind)) - pattern.params = kind by omega]
        exact List.getElem?_eq_getElem _
      · rw [stood.indices, targets, kin_, List.map_map, List.map_map]
        refine List.map_congr_left fun i less => ?_
        have := Shape.seen_among (shape := shape) (parameters := m.firsts) (middle := m.goals ++ m.shows.take place) (held := minor.fields.map (·.1) ++ minor.inductions.map (·.hypothesis.1)) (entered := minor.fields.map (·.1)) (place := shape.size) (depth := 0) (term := shape.target i) size_ (Nat.le_refl _)
          (fun at_ less => List.getElem?_append_left (by omega)) (by rw [Shape.before_end, firsts_]; exact Nat.le_trans (targets_ i (List.mem_range.mp less)).1 (Nat.le_of_eq (Nat.zero_add _).symm))
        rw [held_, middle_, front_is, Shape.before_end, List.take_of_length_le (l := shape.others (minor.fields.map (·.1))) (Nat.le_of_eq (List.length_map _)), ← keys_] at this
        exact this.symm
    · rw [at_case, standing_applied]
      refine congrArg (Term.applied _) (congr (congrArg HAppend.hAppend ?_) ?_)
      · have := binders_standing (first := m.firsts) (more := (m.goals ++ m.shows.take place) ++ (minor.fields.map (·.1) ++ minor.inductions.map (·.hypothesis.1))) (depth := 0)
        rw [firsts_, List.length_append, middle_, held_, ← List.append_assoc, front_is, ← keys_, Nat.add_zero, Nat.add_comm (place + _)] at this
        exact Eq.trans (by rw [variables_of, List.map_map]; rfl) this.symm
      · have := binders_within (front := front) (middle := minor.fields.map (·.1)) (more := minor.inductions.map (·.hypothesis.1)) (depth := 0)
        rw [size_, hyps_, List.append_assoc, ← keys_, Nat.add_zero] at this
        exact Eq.trans (by rw [variables_of, List.map_map]; rfl) this.symm
  have made := over_row (function := false) (entered := minor.fields ++ minor.inductions.map (·.hypothesis)) (front := front) (types := fun at_ => if at_ < shape.size then pattern.lies shape (place + pattern.kinds.length) at_ else pattern.hope shape place (at_ - shape.size)) (body := last) (by
      have := asks.apart
      rw [List.append_assoc, List.map_append, Making.shared_keys] at this
      refine this.sublist (List.Sublist.append ?_ (List.Sublist.refl _))
      rw [← front_is, ← List.append_assoc]; exact List.Sublist.append (List.Sublist.refl _) (List.take_sublist ..))
    (fun at_ one is => by
      by_cases less : at_ < shape.size
      · rw [List.getElem?_append_left (by rw [stood.size]; exact less)] at is
        rw [ite_eq_left less, keys_, List.take_append_of_le_length (by omega), stood.field at_ one is, ← front_is, ← middle_]
        exact (lies_among said among stood.among firsts_ size_ less).symm
      · have most := (List.getElem?_eq_some_iff.mp is).1
        rw [List.length_append, List.length_map, stood.size, stood.holds] at most
        rw [List.getElem?_append_right (by rw [stood.size]; omega), stood.size, List.getElem?_map] at is
        obtain ⟨induction_, own, rfl⟩ := Option.map_eq_some_iff.mp is
        rw [ite_eq_right less, stood.own _ _ own _ before_ rfl, keys_, List.take_append, List.take_of_length_le (l := minor.fields.map (·.1)) (by omega), size_, ← front_is])
    (fun at_ less => by
      rw [List.length_append, List.length_map, stood.size, stood.holds] at less
      split
      · next near => have := lies_shut said among stood.among (gap := place + pattern.kinds.length) near; exact ⟨this.1, by rw [front_long]; exact this.2⟩
      · have := hope_shut said among stood.among (place := place) (own := at_ - shape.size) (by omega); exact ⟨this.1, by have := this.2; omega⟩)
    (made_shut said stood.kin_is stood.among).1 (by rw [List.length_append, List.length_map, stood.size, stood.holds, front_long]; exact (made_shut said stood.kin_is stood.among).2)
  rw [asks.is, body, made, List.length_append, List.length_map, stood.size, stood.holds, minor_hope stood.shapes, gathered_both]

/-! ### The recursors -/

/-- What every recursor of the block takes first, put back under its binders, leaves a function of the parameters, of what is to be shown and of what shows it at each case. -/
theorem _root_.Language.Kernel.Making.Right.shares (for_ : m.For pattern block frame found) (single : pattern.types.Nodup) (said : pattern.Says) (right : m.Right world h block frame found) (written : m.Written h) {function : Bool} {last : Term} (bare : last.frees = []) (low : last.loose ≤ pattern.shared) :
    m.shared.length = pattern.shared ∧ Term.over function m.shared (last.standing (m.firsts ++ m.goals ++ m.shows)) = pattern.over function last ∧ (pattern.over function last).loose = 0 ∧ (m.firsts ++ m.goals ++ m.shows).length = pattern.shared ∧ m.goals.length = pattern.kinds.length ∧ m.shows.length = pattern.total := by
  obtain ⟨params, param⟩ := right.first for_
  have firsts_ : m.firsts.length = pattern.params := by rw [List.length_map]; exact params
  have goals_ : m.motives.length = pattern.kinds.length := by rw [right.motives.1, for_.long]
  have shows_ : m.minors.flatten.length = pattern.total := by
    have lengths : m.minors.map List.length = (pattern.kinds.mapIdx fun place kin => kin.cases.map (place, ·)).map List.length := by
      refine List.ext_getElem? fun at_ => ?_
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_mapIdx]
      by_cases less : at_ < pattern.kinds.length
      · have one := List.getElem?_eq_getElem less
        have other := List.getElem?_eq_getElem (l := m.minors) (by rw [right.minors.1, for_.long]; exact less : at_ < _)
        obtain ⟨type, type_is, _, cases_⟩ := for_.written at_ _ one
        have := (right.minors.2 at_ type _ type_is other).1
        rw [one, other]; simp [this, cases_]
      · rw [List.getElem?_eq_none (l := m.minors) (by rw [right.minors.1, for_.long]; omega), List.getElem?_eq_none (l := pattern.kinds) (by omega)]; rfl
    rw [total, shapes, List.length_flatten, List.length_flatten, lengths]
  let types : Nat → Term := fun at_ => if at_ < pattern.params + pattern.kinds.length then (if at_ < pattern.params then pattern.param at_ else pattern.motive (at_ - pattern.params)) else pattern.minor (at_ - (pattern.params + pattern.kinds.length))
  have size : m.shared.length = pattern.shared := by rw [Making.shared, List.length_append, List.length_append, List.length_map, params, goals_, shows_, shared]
  have keys : m.shared.map (·.1) = m.firsts ++ m.goals ++ m.shows := m.shared_keys
  have shut : ∀ at_, at_ < pattern.shared → (types at_).frees = [] ∧ (types at_).loose ≤ at_ := fun at_ less => by
    rw [shared] at less
    simp only [types]
    split
    · split
      · next near => exact ⟨(said.params at_ near).2.1, (said.params at_ near).1⟩
      · have := motive_shut said (place := at_ - pattern.params) (by omega); exact ⟨this.1, by have := this.2; omega⟩
    · obtain ⟨_, _, _, _, _, stood, _⟩ := right.stood for_ single said written (List.getElem?_eq_getElem (l := m.minors.flatten) (by omega : at_ - (pattern.params + pattern.kinds.length) < _))
      have := minor_shut said stood.kin_is stood.among stood.shapes; exact ⟨this.1, by have := this.2; omega⟩
  have made := over_row (function := function) (entered := m.shared) (front := []) (types := types) (body := last) (by rw [List.nil_append]; exact right.apart)
    (fun at_ one is => by
      rw [keys, List.nil_append]
      by_cases near : at_ < pattern.params
      · rw [Making.shared, List.append_assoc, List.getElem?_append_left (by omega)] at is
        rw [show types at_ = pattern.param at_ from (ite_eq_left (by omega)).trans (ite_eq_left near), List.append_assoc, List.take_append_of_le_length (by omega)]; exact param at_ one is
      by_cases middle : at_ < pattern.params + pattern.kinds.length
      · rw [Making.shared, List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), params] at is
        rw [show types at_ = pattern.motive (at_ - pattern.params) from (ite_eq_left middle).trans (ite_eq_right near), List.append_assoc, List.take_append, List.take_of_length_le (l := m.firsts) (by omega), firsts_, List.take_append_of_le_length (by rw [List.length_map]; omega)]
        exact right.shown for_ said is
      · have most := (List.getElem?_eq_some_iff.mp is).1
        rw [Making.shared, List.getElem?_append_right (by rw [List.length_append]; omega), List.length_append, params, goals_, List.getElem?_map] at is
        obtain ⟨minor, there, rfl⟩ := Option.map_eq_some_iff.mp is
        rw [show types at_ = pattern.minor (at_ - (pattern.params + pattern.kinds.length)) from ite_eq_right middle, List.take_append, List.take_of_length_le (l := m.firsts ++ m.goals) (by rw [List.length_append, firsts_, List.length_map]; omega), List.length_append, firsts_, List.length_map, goals_, List.append_assoc]
        exact right.premise for_ single said written there)
    (fun at_ less => by have := shut at_ (size ▸ less); exact ⟨this.1, by simpa using this.2⟩)
    bare (by rw [size]; simpa using low)
  have whole : pattern.over function last = .gathered function pattern.shared types last := by rw [over, gathered_both, gathered_both, shared]
  refine ⟨size, ?_, ?_, by rw [← keys, List.length_map, size], by rw [List.length_map]; exact goals_, by rw [List.length_map]; exact shows_⟩
  · rw [keys, List.nil_append] at made
    rw [made, size, Term.standing, List.map_nil, Term.placed_empty, whole]
  · rw [whole]; exact Nat.le_zero.mp (gathered_loose (fun at_ less => by have := (shut at_ less).2; omega) (by omega))
theorem _root_.Language.Kernel.over_append {function : Bool} {body : Term} : ∀ {one other : List (Int × Term)}, Term.over function (one ++ other) body = .over function one (.over function other body)
  | [], _ => rfl
  | _ :: rest, _ => by simp only [List.cons_append, Term.over, over_append (one := rest)]
/-- The type of a recursor after what all take: for its indices and a value of its type, what is to be shown of that value. -/
def taken_type (pattern : Pattern) (place : Nat) : Term := let kin := pattern.kin place
  .gathered false kin.indices (fun i => (kin.index i).raised pattern.gap i) (.pi (pattern.at_type place (kin.indices + pattern.gap) (binders kin.indices 0)) (.apply ((Term.bound (kin.indices + (pattern.total + (pattern.kinds.length - 1 - place)) + 1)).applied (binders kin.indices 1)) (.bound 0)))
/-- The type the rules license a recursor with is the one it is stated with. -/
theorem _root_.Language.Kernel.Making.Licenses.type_is {taken : Taken} {ids : List Int} {names : List String} (for_ : m.For pattern block frame found) (single : pattern.types.Nodup) (said : pattern.Says) (right : m.Right world h block frame found) (written : m.Written h) {place : Nat} {kin : Kin} (there : pattern.kinds[place]? = some kin) {type : Term} {facts : Recursor}
    (licensed : m.Licenses world h block frame taken ids names place type facts) : type = pattern.recursor_type place ∧ facts.of = kin.type := by
  obtain ⟨indices, major, majors, turns, made, levels, turned, head_⟩ := licensed.type
  obtain ⟨low, same⟩ := List.getElem?_eq_some_iff.mp there
  have kin_ : pattern.kin place = kin := (kin_is low).trans same
  obtain ⟨long, each, last_⟩ := majors.row for_ right there
  have firsts_ : m.firsts.length = pattern.params := by rw [List.length_map]; exact (right.first for_).1
  have own := said.indices kin (List.mem_of_getElem? there)
  let types : Nat → Term := fun at_ => if at_ < kin.indices then (kin.index at_).raised pattern.gap at_ else (fun _ => pattern.at_type place (kin.indices + pattern.gap) (binders kin.indices 0)) (at_ - kin.indices)
  let last : Term := .apply ((Term.bound (kin.indices + (pattern.total + (pattern.kinds.length - 1 - place)) + 1)).applied (binders kin.indices 1)) (.bound 0)
  have parted : Term.gathered false (kin.indices + 1) types last = pattern.taken_type place := by rw [taken_type, kin_]; exact (gathered_both (others := fun _ => _)).symm
  have last_shut : last.frees = [] ∧ last.loose ≤ pattern.shared + (kin.indices + 1) := by
    have each := own_binders (count := kin.indices) (depth := 1) (outer := pattern.shared + (kin.indices + 1)) (by omega)
    exact ⟨List.append_eq_nil_iff.mpr ⟨applied_shut rfl fun one among => (each one among).1, rfl⟩, Nat.max_le.mpr ⟨applied_loose (by simp only [Term.loose, shared]; omega) fun one among => (each one among).2, by simp only [Term.loose]; omega⟩⟩
  have shut : ∀ at_, at_ < kin.indices + 1 → (types at_).frees = [] ∧ (types at_).loose ≤ pattern.shared + at_ := fun at_ less => by
    simp only [types]
    split
    · next near =>
      have := own at_ near
      refine ⟨renumbered_frees.trans this.2.1, ?_⟩
      have := renumbered_loose (new := (· + pattern.gap)) (from_ := pattern.params) (to := pattern.shared) (fun index less => by simp only [shared, gap]; omega) (t := kin.index at_) (depth := at_) this.1
      simp only [Term.raised]; omega
    · exact at_shut (by simp only [shared, gap]; omega) (own_binders (by omega))
  have taken_shut : (pattern.taken_type place).frees = [] ∧ (pattern.taken_type place).loose ≤ pattern.shared := parted ▸ ⟨gathered_frees (fun at_ less => (shut at_ less).1) last_shut.1, gathered_loose (fun at_ less => (shut at_ less).2) last_shut.2⟩
  obtain ⟨_, shares, whole, front_long, goals_, shows_⟩ := right.shares for_ single said written (function := false) taken_shut.1 taken_shut.2
  have gap_ : (m.goals ++ m.shows).length = pattern.gap := by rw [List.length_append, goals_, shows_, gap]; omega
  have size : (indices ++ [major]).length = kin.indices + 1 := by simp [long]
  have made_ := over_row (function := false) (entered := indices ++ [major]) (front := m.firsts ++ m.goals ++ m.shows) (types := types) (body := last)
    (by rw [← m.shared_keys, ← List.map_append, ← List.append_assoc]; exact majors.apart)
    (fun at_ one is => by
      have between {t : Term} {more : List Int} (low : t.loose ≤ pattern.params + more.length) : (t.raised pattern.gap more.length).standing (m.firsts ++ m.goals ++ m.shows ++ more) = t.standing (m.firsts ++ more) := by
        have := between_standing (t := t) (front := m.firsts) (middle := m.goals ++ m.shows) (last := more) (by omega)
        rwa [gap_, ← List.append_assoc] at this
      by_cases less : at_ < indices.length
      · rw [List.getElem?_append_left less] at is
        have few : ((indices.map (·.1)).take at_).length = at_ := by simp; omega
        have := between (t := kin.index at_) (more := (indices.map (·.1)).take at_) (by have := (own at_ (by omega)).1; omega)
        rw [few] at this
        rw [show types at_ = _ from ite_eq_left (by omega), List.map_append, List.take_append_of_le_length (by simp; omega), this]; exact each at_ one is
      · obtain rfl : at_ = indices.length := by have := (List.getElem?_eq_some_iff.mp is).1; simp at this; omega
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at is
        cases is
        have few : (indices.map (·.1)).length = kin.indices := by rw [List.length_map]; exact long
        have := between (t := pattern.at_type place kin.indices (binders kin.indices 0)) (more := indices.map (·.1)) (by rw [few]; exact (at_shut (by omega) (own_binders (by omega))).2)
        rw [few] at this
        have raised : (pattern.at_type place kin.indices (binders kin.indices 0)).raised pattern.gap kin.indices = pattern.at_type place (kin.indices + pattern.gap) (binders kin.indices 0) := by
          have one := binders_raised (count := pattern.params) (by_ := pattern.gap) (depth := kin.indices)
          have other := binders_kept (count := kin.indices) (by_ := pattern.gap) (Nat.le_refl _)
          simp only [Term.raised] at one other
          rw [Term.raised, at_type, renumbered_applied, List.map_append, one, other]; rfl
        rw [show types indices.length = _ from ite_eq_right (by omega), List.map_append, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), ← raised, this]; exact last_)
    (fun at_ less => by rw [front_long]; exact shut at_ (size ▸ less)) last_shut.1 (by rw [front_long, size]; exact last_shut.2)
  have body : m.motive place (variables_of indices) (.free major.1) = last.standing (m.firsts ++ m.goals ++ m.shows ++ (indices ++ [major]).map (·.1)) := by
    have full : (m.firsts ++ m.goals ++ m.shows ++ (indices ++ [major]).map (·.1)).length = pattern.shared + (kin.indices + 1) := by rw [List.length_append, front_long, List.length_map, size]
    have goal_ : ((variables_of m.motives).getD place (.bound 0)) = .free (m.goals[place]'(goals_ ▸ low)) := by
      rw [List.getD_eq_getElem?_getD, variables_of, List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_map] at goals_; omega)]; simp [Making.goals]
    rw [Making.motive, goal_, ← applied_more, show ∀ a b : Term, (Term.apply a b).standing (m.firsts ++ m.goals ++ m.shows ++ (indices ++ [major]).map (·.1)) = .apply (a.standing _) (b.standing _) from fun _ _ => rfl]
    refine congr (congrArg Term.apply ?_) ?_
    · rw [Term.standing, applied_placed]
      refine congr (congrArg Term.applied (bound_standing (by rw [full, shared]; omega) ?_).symm) ?_
      · rw [full, List.append_assoc, List.append_assoc, List.getElem?_append_right (by rw [firsts_, shared]; omega), List.getElem?_append_left (by rw [firsts_, goals_, shared]; omega), firsts_]
        rw [show pattern.shared + (kin.indices + 1) - 1 - (kin.indices + (pattern.total + (pattern.kinds.length - 1 - place)) + 1) - pattern.params = place by rw [shared]; omega]
        exact List.getElem?_eq_getElem _
      · have := binders_within (front := m.firsts ++ m.goals ++ m.shows) (middle := indices.map (·.1)) (more := [major.1]) (depth := 0)
        rw [List.length_map, long, List.append_assoc _ _ [major.1]] at this
        show variables_of indices = (binders kin.indices 1).map (·.standing (m.firsts ++ m.goals ++ m.shows ++ (indices ++ [major]).map (·.1)))
        rw [List.map_append]
        refine Eq.trans ?_ this.symm
        rw [variables_of, List.map_map]; rfl
    · refine (bound_standing (by omega) ?_).symm
      rw [full, List.map_append, ← List.append_assoc, List.getElem?_append_right (by rw [List.length_append, front_long, List.length_map]; omega), List.length_append, front_long, List.length_map, long]
      rw [show pattern.shared + (kin.indices + 1) - 1 - 0 - (pattern.shared + kin.indices) = 0 by omega]; rfl
  rw [List.append_assoc, over_append, body, made_, size, parted, shares] at turns
  refine ⟨turns.nothing for_.containers whole, ?_⟩
  have still := turned.nothing for_.containers (by rw [last_]; exact Nat.le_zero.mp (Term.placed_loose free_closed (by have := (at_shut (pattern := pattern) (place := place) (depth := kin.indices) (indices := binders kin.indices 0) (outer := pattern.params + kin.indices) (by omega) (own_binders (by omega))).2; simp only [List.length_map, List.length_append]; have := (right.first for_).1; omega)))
  rw [still, last_, at_type, standing_applied, Term.head_applied] at head_
  have both : facts.of = kin.type ∧ levels = pattern.names.map .parameter := by simpa [word, Term.head, Term.standing, Term.placed, kin_] using head_.symm
  exact both.1
/-- What a recursor gives for a value of the block's own types at a case, for all it is a function of. -/
def again (pattern : Pattern) (shape : Shape) (own : Nat) : Term := .gathered true (shape.arms own) (shape.arms_seen own shape.size pattern.gap)
  (.apply ((Term.constant (pattern.kin (shape.kin own)).recursor (pattern.levels.map .parameter)).applied (binders pattern.shared (shape.size + shape.arms own) ++ pattern.aims shape own shape.size pattern.gap)) ((Term.bound (shape.size - 1 - shape.own_at own + shape.arms own)).applied (binders (shape.arms own) 0)))
theorem again_shut (said : pattern.Says) {kin : Kin} {shape : Shape} (among : kin ∈ pattern.kinds) (inside : shape ∈ kin.cases) {own : Nat} (few : own < shape.holds) :
    (∀ at_, at_ < shape.arms own → (shape.arms_seen own shape.size pattern.gap at_).frees = [] ∧ (shape.arms_seen own shape.size pattern.gap at_).loose ≤ pattern.shared + shape.size + at_) ∧
    let last : Term := .apply ((Term.constant (pattern.kin (shape.kin own)).recursor (pattern.levels.map .parameter)).applied (binders pattern.shared (shape.size + shape.arms own) ++ pattern.aims shape own shape.size pattern.gap)) ((Term.bound (shape.size - 1 - shape.own_at own + shape.arms own)).applied (binders (shape.arms own) 0))
    last.frees = [] ∧ last.loose ≤ pattern.shared + shape.size + shape.arms own := by
  have place_low : shape.own_at own < shape.size := by rw [Shape.own_at_is ⟨own, few⟩]; exact Shape.places_low (own := true) ⟨own, few⟩
  have all : pattern.shared = pattern.params + pattern.gap := by rw [shared, gap]; omega
  have arms := said.arms kin among shape inside own few
  have aims := said.aims kin among shape inside own few
  have each : ∀ one ∈ binders pattern.shared (shape.size + shape.arms own) ++ pattern.aims shape own shape.size pattern.gap, one.frees = [] ∧ one.loose ≤ pattern.shared + shape.size + shape.arms own := fun one among => (List.mem_append.mp among).elim (own_binders (by omega) one) fun among => by
    obtain ⟨i, less, rfl⟩ := List.mem_map.mp among
    have := Shape.seen_shut (shape := shape) (inner := shape.arms own) (place := shape.own_at own) (depth := shape.size) (gap := pattern.gap) (params := pattern.params) (term := shape.aim own i) ⟨(aims i (List.mem_range.mp less)).2.1, by have := (aims i (List.mem_range.mp less)).1; omega⟩ (fun _ => by omega)
    exact ⟨this.1, by have := this.2; omega⟩
  have last := own_binders (count := shape.arms own) (depth := 0) (outer := pattern.shared + shape.size + shape.arms own) (by omega)
  refine ⟨fun at_ less => ?_, List.append_eq_nil_iff.mpr ⟨applied_shut rfl fun one among => (each one among).1, applied_shut rfl fun one among => (last one among).1⟩, Nat.max_le.mpr ⟨applied_loose (Nat.zero_le _) fun one among => (each one among).2, applied_loose (by simp only [Term.loose]; omega) fun one among => (last one among).2⟩⟩
  have := Shape.seen_shut (shape := shape) (inner := at_) (place := shape.own_at own) (depth := shape.size) (gap := pattern.gap) (params := pattern.params) (term := shape.arm own at_) ⟨(arms at_ less).2.1, by have := (arms at_ less).1; omega⟩ (fun _ => by omega)
  exact ⟨this.1, by have := this.2; rw [Shape.arms_seen]; omega⟩
/-- What the rules make a recursor compute to at a case is what it is stated with. -/
theorem _root_.Language.Kernel.Making.Right.rule (for_ : m.For pattern block frame found) (single : pattern.types.Nodup) (said : pattern.Says) (right : m.Right world h block frame found) (written : m.Written h) {ids : List Int} (ids_ : ids = pattern.kinds.map (·.recursor)) {place : Nat} {minor : Minor} (there : m.minors.flatten[place]? = some minor)
    {kind : Nat} {kin : Kin} {shape : Shape} (stood : Stood m pattern kind kin shape minor place) : m.rule ids pattern.levels minor = pattern.rule place shape ∧ (pattern.rule place shape).loose = 0 := by
  have among := List.mem_of_getElem? stood.kin_is
  let last : Term := (Term.bound (shape.size + (pattern.total - 1 - place))).applied (binders shape.size 0 ++ (List.range shape.holds).map (pattern.again shape))
  have low : place < pattern.total := (List.getElem?_eq_some_iff.mp stood.shapes).1
  have total_ : pattern.total ≤ pattern.shared := by rw [shared]; omega
  have all : pattern.shared = pattern.params + pattern.gap := by rw [shared, gap]; omega
  have again_ : ∀ own, own < shape.holds → (pattern.again shape own).frees = [] ∧ (pattern.again shape own).loose ≤ pattern.shared + shape.size := fun own few => by
    obtain ⟨arms, last⟩ := again_shut said among stood.among few
    exact ⟨gathered_frees (fun at_ less => (arms at_ less).1) last.1, gathered_loose (fun at_ less => (arms at_ less).2) last.2⟩
  have each : ∀ one ∈ binders shape.size 0 ++ (List.range shape.holds).map (pattern.again shape), one.frees = [] ∧ one.loose ≤ pattern.shared + shape.size := fun one among => (List.mem_append.mp among).elim (own_binders (by omega) one) fun among => by
    obtain ⟨own, few, rfl⟩ := List.mem_map.mp among; exact again_ own (List.mem_range.mp few)
  have last_ : last.frees = [] ∧ last.loose ≤ pattern.shared + shape.size := ⟨applied_shut rfl fun one among => (each one among).1, applied_loose (f := .bound _) (show _ + 1 ≤ _ by omega) fun one among => (each one among).2⟩
  have lies_ : ∀ at_, at_ < shape.size → (pattern.lies shape pattern.gap at_).frees = [] ∧ (pattern.lies shape pattern.gap at_).loose ≤ pattern.shared + at_ := fun at_ less => all ▸ lies_shut said among stood.among less
  obtain ⟨_, shares, whole, front_long, goals_, shows_⟩ := right.shares for_ single said written (function := true) (last := .gathered true shape.size (pattern.lies shape pattern.gap) last) (gathered_frees (fun at_ less => (lies_ at_ less).1) last_.1) (gathered_loose (fun at_ less => (lies_ at_ less).2) last_.2)
  have firsts_ : m.firsts.length = pattern.params := by rw [List.length_map]; exact (right.first for_).1
  have gap_ : (m.goals ++ m.shows).length = pattern.gap := by rw [List.length_append, goals_, shows_, gap]; omega
  have size_ : (minor.fields.map (·.1)).length = shape.size := by rw [List.length_map]; exact stood.size
  have full : (m.firsts ++ m.goals ++ m.shows ++ minor.fields.map (·.1)).length = pattern.shared + shape.size := by rw [List.length_append, front_long, size_]
  -- what is given for each value of the block's own types
  have built : ∀ (own : Nat) one, minor.inductions[own]? = some one → m.built ids pattern.levels one = (pattern.again shape own).standing (m.firsts ++ m.goals ++ m.shows ++ minor.fields.map (·.1)) := fun own one is => by
    have few : own < shape.holds := stood.holds ▸ (List.getElem?_eq_some_iff.mp is).1
    have place_low : shape.own_at own < shape.size := by rw [Shape.own_at_is ⟨own, few⟩]; exact Shape.places_low (own := true) ⟨own, few⟩
    obtain ⟨same, long, binder, indices⟩ := stood.opened own one is
    obtain ⟨arms_shut, last_shut⟩ := again_shut said among stood.among few
    have which := said.own kin among shape stood.among own few
    have arms := said.arms kin among shape stood.among own few
    have aims := said.aims kin among shape stood.among own few
    have keys_long : (one.binders.map (·.1)).length = shape.arms own := by rw [List.length_map]; exact long
    have seen {inner : Nat} {term : Term} (loose : term.loose ≤ inner + (shape.before false (shape.own_at own) + pattern.params)) {more : List Int} (few : more.length = inner) :
        (shape.seen_in inner (shape.own_at own) shape.size pattern.gap term).standing (m.firsts ++ m.goals ++ m.shows ++ minor.fields.map (·.1) ++ more) = term.standing (m.firsts ++ (shape.others (minor.fields.map (·.1))).take (shape.before false (shape.own_at own)) ++ more) := by
      have := seen_beyond (firsts := m.firsts) (middle := m.goals ++ m.shows) (held := minor.fields.map (·.1)) (more := more) size_ (Nat.le_of_lt place_low) (fun _ _ => rfl) (term := term) (by rw [firsts_]; exact loose) few
      rwa [size_, gap_, ← List.append_assoc] at this
    have made := over_row (function := true) (entered := one.binders) (front := m.firsts ++ m.goals ++ m.shows ++ minor.fields.map (·.1)) (types := shape.arms_seen own shape.size pattern.gap)
      (body := .apply ((Term.constant (pattern.kin (shape.kin own)).recursor (pattern.levels.map .parameter)).applied (binders pattern.shared (shape.size + shape.arms own) ++ pattern.aims shape own shape.size pattern.gap)) ((Term.bound (shape.size - 1 - shape.own_at own + shape.arms own)).applied (binders (shape.arms own) 0)))
      (stood.apart own one is) (fun at_ one' is => by
        have less := (List.getElem?_eq_some_iff.mp is).1
        rw [binder at_ one' is, Shape.arms_seen]
        exact (seen (by have := (arms at_ (by omega)).1; omega) (by simp; omega)).symm)
      (fun at_ less => by rw [full]; exact arms_shut at_ (long ▸ less)) last_shut.1 (by rw [full, long]; exact last_shut.2)
    rw [long] at made
    rw [again, ← made, Making.built]
    congr 1
    have constant : recursor_constant ids pattern.levels one.of = .constant (pattern.kin (shape.kin own)).recursor (pattern.levels.map .parameter) := by
      rw [recursor_constant, ids_, same, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem which, kin_is which]; rfl
    rw [constant, ← applied_more, show ∀ a b : Term, (Term.apply a b).standing (m.firsts ++ m.goals ++ m.shows ++ minor.fields.map (·.1) ++ one.binders.map (·.1)) = .apply (a.standing _) (b.standing _) from fun _ _ => rfl, standing_applied]
    refine congr (congrArg Term.apply (congrArg (Term.applied _) (congr (congrArg HAppend.hAppend ?_) ?_))) ?_
    · have := binders_standing (first := m.firsts ++ m.goals ++ m.shows) (more := minor.fields.map (·.1) ++ one.binders.map (·.1)) (depth := 0)
      rw [front_long, List.length_append, size_, keys_long, ← List.append_assoc _ (minor.fields.map _)] at this
      refine Eq.trans ?_ this.symm
      rw [← m.shared_keys, variables_of, List.map_map]; rfl
    · rw [indices, Pattern.aims, List.map_map, List.map_map]
      exact List.map_congr_left fun i less => (seen (by have := (aims i (List.mem_range.mp less)).1; omega) keys_long).symm
    · have whole : (m.firsts ++ m.goals ++ m.shows ++ minor.fields.map (·.1) ++ one.binders.map (·.1)).length = pattern.shared + shape.size + shape.arms own := by rw [List.length_append, full, keys_long]
      rw [Term.standing, applied_placed]
      refine congr (congrArg Term.applied (bound_standing (by omega) ?_).symm) ?_
      · rw [whole, List.append_assoc, List.getElem?_append_right (by omega), front_long, List.getElem?_append_left (by omega)]
        rw [show pattern.shared + shape.size + shape.arms own - 1 - (shape.size - 1 - shape.own_at own + shape.arms own) - pattern.shared = shape.own_at own by omega, List.getElem?_map]
        exact stood.binder own one is
      · have := binders_within (front := m.firsts ++ m.goals ++ m.shows ++ minor.fields.map (·.1)) (middle := one.binders.map (·.1)) (more := []) (depth := 0)
        rw [List.append_nil, keys_long] at this
        refine Eq.trans ?_ this.symm
        rw [variables_of, List.map_map]; rfl
  have made := over_row (function := true) (entered := minor.fields) (front := m.firsts ++ m.goals ++ m.shows) (types := pattern.lies shape pattern.gap) (body := last)
    stood.fields
    (fun at_ one is => by
      have less : at_ < shape.size := stood.size ▸ (List.getElem?_eq_some_iff.mp is).1
      have := lies_among (middle := m.goals ++ m.shows) said among stood.among firsts_ size_ less
      rw [gap_, ← List.append_assoc] at this
      rw [this]; exact stood.field at_ one is)
    (fun at_ less => by rw [front_long]; exact lies_ at_ (stood.size ▸ less)) last_.1 (by rw [front_long, stood.size]; exact last_.2)
  have body : (Term.free minor.premise.1).applied (variables_of minor.fields ++ minor.inductions.map (m.built ids pattern.levels)) = last.standing (m.firsts ++ m.goals ++ m.shows ++ minor.fields.map (·.1)) := by
    rw [standing_applied]
    refine congr (congrArg Term.applied (bound_standing (by omega) ?_).symm) (congr (congrArg HAppend.hAppend ?_) ?_)
    · have less : pattern.params + pattern.kinds.length + place < pattern.shared := by rw [shared]; omega
      rw [full, List.getElem?_append_left (by rw [front_long]; have := pattern.shared.zero_le; omega), List.getElem?_append_right (by rw [List.length_append, firsts_, goals_]; rw [shared]; omega), List.length_append, firsts_, goals_]
      rw [show pattern.shared + shape.size - 1 - (shape.size + (pattern.total - 1 - place)) - (pattern.params + pattern.kinds.length) = place by rw [shared]; omega, List.getElem?_map, there]; rfl
    · have := binders_within (front := m.firsts ++ m.goals ++ m.shows) (middle := minor.fields.map (·.1)) (more := []) (depth := 0)
      rw [List.append_nil, size_] at this
      refine Eq.trans ?_ this.symm
      rw [variables_of, List.map_map]; rfl
    · refine List.ext_getElem? fun own => ?_
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_map]
      by_cases few : own < shape.holds
      · have is := List.getElem?_eq_getElem (l := minor.inductions) (stood.holds ▸ few : own < _)
        rw [is, List.getElem?_range few]; exact congrArg some (built own _ is)
      · rw [List.getElem?_eq_none (l := minor.inductions) (by rw [stood.holds]; omega), List.getElem?_eq_none (l := List.range _) (by simp; omega)]; rfl
  rw [stood.size] at made
  exact ⟨by rw [Making.rule, over_append, body, made, shares]; rfl, whole⟩
#print axioms Making.Right.rule
/-- A recursor the rules license is as it is stated: its type, and what the rules know of it. -/
theorem _root_.Language.Kernel.Making.Licenses.facts_are {taken : Taken} (for_ : m.For pattern block frame found) (single : pattern.types.Nodup) (said : pattern.Says) (right : m.Right world h block frame found) (written : m.Written h) (far : taken.k = pattern.k) {place : Nat} {kin : Kin} (there : pattern.kinds[place]? = some kin)
    {type : Term} {facts : Recursor} (licensed : m.Licenses world h block frame taken (pattern.kinds.map (·.recursor)) pattern.levels place type facts) : type = pattern.recursor_type place ∧ facts = pattern.facts place kin := by
  obtain ⟨type_, of_⟩ := licensed.type_is for_ single said right written there
  refine ⟨type_, ?_⟩
  obtain ⟨minors, standing, minors_is, standing_is, fields_, rules_long, rules_, cases_long, cases_⟩ := licensed.cases
  obtain ⟨size, _⟩ := right.shares for_ single said written (function := true) (last := .sort .zero) rfl (Nat.zero_le _)
  obtain ⟨type', type_is', _, written_⟩ := for_.written place kin there
  have long : minors.length = kin.cases.length := by have := (right.minors.2 place type' minors type_is' minors_is).1; rwa [written_, List.length_map] at this
  have standing_ : standing = kin.cases.map fun shape => pattern.word shape.id := by
    rw [for_.cases, List.getElem?_map, there] at standing_is; exact (Option.some.inj standing_is).symm
  -- each case of the type as it stands in the making
  have each : ∀ (at_ : Nat) minor, minors[at_]? = some minor → ∃ shape, kin.cases[at_]? = some shape ∧ Stood m pattern place kin shape minor (pattern.first place + at_) ∧ m.minors.flatten[pattern.first place + at_]? = some minor := fun at_ minor is => by
    have first_ : ((m.minors.take place).map List.length).sum = pattern.first place := by
      rw [first]
      congr 1
      refine List.ext_getElem? fun at_ => ?_
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_take, List.getElem?_take]
      split
      · next less =>
        have low := (List.getElem?_eq_some_iff.mp there).1
        have one := List.getElem?_eq_getElem (l := pattern.kinds) (by omega : at_ < _)
        have other := List.getElem?_eq_getElem (l := m.minors) (by rw [right.minors.1, for_.long]; omega : at_ < _)
        obtain ⟨type, type_is, _, cases_⟩ := for_.written at_ _ one
        have := (right.minors.2 at_ type _ type_is other).1
        rw [one, other]; simp [this, cases_]
      · rfl
    have flat := first_ ▸ at_flatten minors_is is
    obtain ⟨kind, kin', shape, at', _, stood, shape_is, _⟩ := right.stood for_ single said written flat
    have less : at_ < kin.cases.length := long ▸ (List.getElem?_eq_some_iff.mp is).1
    -- the place among all cases is of this type's own
    have here : pattern.shapes[pattern.first place + at_]? = some (place, kin.cases[at_]) := by
      have firsts : (((pattern.kinds.mapIdx fun place kin => kin.cases.map (place, ·)).take place).map List.length).sum = pattern.first place := by
        rw [first]; congr 1
        refine List.ext_getElem? fun at_ => ?_
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_take, List.getElem?_take, List.getElem?_mapIdx]
        split
        · cases pattern.kinds[at_]? <;> simp
        · rfl
      rw [shapes, ← firsts]
      exact at_flatten (by rw [List.getElem?_mapIdx, there]; rfl) (by rw [List.getElem?_map, List.getElem?_eq_getElem less]; rfl)
    have same := stood.shapes.symm.trans here
    cases Option.some.inj same
    cases stood.kin_is.symm.trans there
    exact ⟨_, List.getElem?_eq_getElem less, stood, flat⟩
  obtain ⟨of, cases, fields, shared, indices, rules, k⟩ := facts
  simp only at of_ fields_ rules_long rules_ cases_long cases_
  have shared_ := licensed.shared
  have indices_ := licensed.indices
  have k_ := licensed.k
  simp only at shared_ indices_ k_
  rw [for_.indices place kin there] at indices_
  cases Option.some.inj indices_
  rw [Pattern.facts, of_, shared_, size, k_, far]
  have cases_are : cases = kin.cases.map (·.id) := List.ext_getElem? fun at_ => by
    rw [List.getElem?_map]
    by_cases less : at_ < kin.cases.length
    · have within_ : at_ < cases.length := by rw [cases_long, standing_, List.length_map]; exact less
      have one := List.getElem?_eq_getElem within_
      have other := List.getElem?_eq_getElem (l := minors) (by omega : at_ < _)
      obtain ⟨shape, shape_is, stood, _⟩ := each at_ _ other
      obtain ⟨made, levels, turned, head_⟩ := cases_ at_ _ (pattern.word shape.id) _ one (by rw [standing_, List.getElem?_map, shape_is]; rfl) other
      have still := turned.nothing for_.containers (Term.applied_whole.mpr ⟨rfl, fun one among => by rcases List.mem_append.mp among with among | among <;> (obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; rfl)⟩)
      rw [still, Term.head_applied] at head_
      have both : shape.id = cases[at_] := by have := head_; simp only [word, Term.head, Term.constant.injEq] at this; exact this.1
      rw [one, shape_is]; exact congrArg some both.symm
    · rw [List.getElem?_eq_none (l := cases) (by rw [cases_long, standing_, List.length_map]; omega), List.getElem?_eq_none (l := kin.cases) (by omega)]; rfl
  have fields_are : fields = kin.cases.map (·.size) := List.ext_getElem? fun at_ => by
    rw [fields_, List.getElem?_map, List.getElem?_map]
    by_cases less : at_ < kin.cases.length
    · have other := List.getElem?_eq_getElem (l := minors) (by omega : at_ < _)
      obtain ⟨shape, shape_is, stood, _⟩ := each at_ _ other
      rw [other, shape_is]; exact congrArg some stood.size
    · rw [List.getElem?_eq_none (l := minors) (by omega), List.getElem?_eq_none (l := kin.cases) (by omega)]; rfl
  have rules_are : rules = kin.cases.mapIdx fun at_ => pattern.rule (pattern.first place + at_) := List.ext_getElem? fun at_ => by
    rw [List.getElem?_mapIdx]
    by_cases less : at_ < kin.cases.length
    · have one := List.getElem?_eq_getElem (l := rules) (by omega : at_ < _)
      have other := List.getElem?_eq_getElem (l := minors) (by omega : at_ < _)
      obtain ⟨shape, shape_is, stood, flat⟩ := each at_ _ other
      obtain ⟨rule, whole⟩ := right.rule for_ single said written rfl flat stood
      have := (rules_ at_ _ _ one other).nothing for_.containers (rule ▸ whole)
      rw [one, shape_is]; exact congrArg some (this.trans rule)
    · rw [List.getElem?_eq_none (l := rules) (by omega), List.getElem?_eq_none (l := kin.cases) (by omega)]; rfl
  rw [cases_are, fields_are, rules_are]
#print axioms Making.Licenses.facts_are
#print axioms Making.Licenses.type_is
end Pattern
end Language.Kernel
