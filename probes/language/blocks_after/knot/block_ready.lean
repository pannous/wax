/- The block made plain, in the world its types are declared in: what the making of its recursors asks of it. -/
import plain_closed
import recursors_all
import spanning
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world larger : World} {types : List Term} {written : WrittenBlock} {names : List String} {ids : List Int} {nesting : Nesting} {made plain : List WrittenType} {frame : Frame} {found : List (List CaseFound)} {taken : Taken}

/-! ### Terms given for variables -/

/-- A term that names no variable is whole beside any. -/
theorem Fit.alone {other : List Term} {term : Term} : ∀ {depth}, Fit world types depth term → term.frees = [] → Fit world other depth term := by
  induction term with
  | free => exact fun _ bare => by simp [Term.frees] at bare
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ bare => by simp only [Term.frees, List.append_eq_nil_iff] at bare; exact ⟨ih a bare.1, jh b bare.2⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ bare => by simp only [Term.frees, List.append_eq_nil_iff] at bare; exact ⟨ih a bare.1.1, jh b bare.1.2, kh c bare.2⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ bare => ⟨one, ih a bare⟩
  | _ => exact fun h _ => h
theorem Solid.alone {other : List Term} {term : Term} {depth : Nat} (h : Solid world types depth term) (bare : term.frees = []) : Solid world other depth term := Fit.solid h.founded (h.fit.alone bare)
/-- What is whole and declared is so in a larger world. -/
theorem Solid.across (within : world.Within larger) {term : Term} {depth : Nat} (h : Solid world types depth term) : Solid larger types depth term := Fit.solid (h.founded.wider within) (h.wider within)
theorem Solid.anywhere {term : Term} (h : Solid world [] 0 term) : Solid world types 0 term := Fit.solid h.founded (h.fit.anywhere types)
theorem Solid.replaced {key : Int} {value : Term} (value_fits : Solid world types 0 value) {term : Term} : ∀ {depth}, Solid world types depth term → Solid world types depth (Term.replaced key value term) := by
  induction term with
  | free held =>
    intro depth h
    simp only [Term.replaced]
    split
    · exact value_fits.deeper (Nat.zero_le _)
    · exact h
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ => ⟨ih a, jh b⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ => ⟨ih a, jh b, kh c⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ => ⟨one, ih a⟩
  | _ => exact fun h => h
theorem frees_replaced {key id : Int} {value term : Term} (bare : value.frees = []) (at_ : id ∈ (Term.replaced key value term).frees) : id ∈ term.frees ∧ id ≠ key := by
  induction term with
  | free held =>
    simp only [Term.replaced] at at_
    split at at_
    · rw [bare] at at_; cases at_
    · next apart => simp only [Term.frees, List.mem_singleton] at at_ ⊢; subst at_; exact ⟨rfl, apart⟩
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh | letIn _ _ _ ih jh => simp only [Term.replaced, Term.frees, List.mem_append] at at_ ⊢; grind
  | projection _ _ _ ih => exact ih at_
  | _ => simp [Term.replaced, Term.frees] at at_
theorem Solid.instead {standing : List (Int × Term)} : ∀ {term : Term}, (∀ one ∈ standing, Solid world types 0 one.2) → Solid world types 0 term → Solid world types 0 (term.instead standing) := by
  induction standing with
  | nil => exact fun _ h => h
  | cons one rest ih => exact fun all h => ih (fun other among => all other (List.mem_cons_of_mem _ among)) (.replaced (all one List.mem_cons_self) h)
theorem frees_instead {standing : List (Int × Term)} {id : Int} : ∀ {term : Term}, (∀ one ∈ standing, one.2.frees = []) → id ∈ (term.instead standing).frees → id ∈ term.frees ∧ ∀ one ∈ standing, id ≠ one.1 := by
  induction standing with
  | nil => exact fun _ h => ⟨h, by simp⟩
  | cons one rest ih =>
    intro term all at_
    obtain ⟨at_, apart⟩ := ih (fun other among => all other (List.mem_cons_of_mem _ among)) at_
    obtain ⟨at_, no⟩ := frees_replaced (all one List.mem_cons_self) at_
    exact ⟨at_, fun other among => (List.mem_cons.mp among).elim (fun is => is ▸ no) (apart other)⟩
rests_on Solid.instead
rests_on frees_instead

/-! ### A function whose body applies a constant -/

/-- Under so many binders stands this constant with its arguments. -/
def Term.Headed (id : Int) (levels : List Level) : Nat → Term → Prop
  | 0, term => term.head = .constant id levels
  | count + 1, .lambda _ body => body.Headed id levels count
  | _, _ => False
theorem head_placed {term : Term} {id : Int} {levels : List Level} {values : List Term} {depth : Nat} (is : term.head = .constant id levels) : (term.placed values depth).head = .constant id levels := by
  induction term with
  | apply _ _ ih => exact ih is
  | constant => simpa [Term.placed, Term.head] using is
  | _ => simp [Term.head] at is
section
variable {id : Int} {levels : List Level}
theorem Term.Headed.enclosed {key : Int} : ∀ {count : Nat} {term : Term} {depth : Nat}, term.Headed id levels count → (term.enclosed key false depth).Headed id levels count
  | 0, term, depth, is => by
    simp only [Term.Headed] at is ⊢
    induction term with
    | apply _ _ ih => exact ih is
    | constant => simpa [Term.enclosed, Term.head] using is
    | _ => simp [Term.head] at is
  | count + 1, .lambda _ body, depth, h => Term.Headed.enclosed (count := count) (term := body) h
theorem Term.Headed.replaced {key : Int} {value : Term} : ∀ {count : Nat} {term : Term}, term.Headed id levels count → (Term.replaced key value term).Headed id levels count
  | 0, term, is => by
    simp only [Term.Headed] at is ⊢
    induction term with
    | apply _ _ ih => exact ih is
    | constant => simpa [Term.replaced, Term.head] using is
    | _ => simp [Term.head] at is
  | count + 1, .lambda _ body, h => Term.Headed.replaced (count := count) (term := body) h
theorem Term.Headed.instead {standing : List (Int × Term)} {count : Nat} : ∀ {term : Term}, term.Headed id levels count → (term.instead standing).Headed id levels count := by
  induction standing with
  | nil => exact fun h => h
  | cons one rest ih => exact fun h => ih h.replaced
theorem Term.Headed.over {term : Term} (h : term.head = .constant id levels) : ∀ {entered : List (Int × Term)}, (Term.over true entered term).Headed id levels entered.length
  | [] => h
  | _ :: rest => (Term.Headed.over h (entered := rest)).enclosed
theorem Term.Headed.binders : ∀ {count : Nat} {term : Term}, term.Headed id levels count → term.binders = count ∧ (term.within count).head = .constant id levels
  | 0, term, is => ⟨by cases term <;> first | rfl | simp [Term.Headed, Term.head] at is, by rw [Term.within_none]; exact is⟩
  | count + 1, .lambda _ body, h => let ⟨long, is⟩ := Term.Headed.binders (count := count) (term := body) h; ⟨by simp [Term.binders, long], is⟩
theorem Term.Headed.given {term : Term} {given : List Term} (h : term.Headed id levels given.length) : (term.given_all given).head = .constant id levels := by
  obtain ⟨long, is⟩ := h.binders
  simp only [Term.given_all, long, Nat.min_self, List.drop_length, List.take_length]
  exact head_placed is
end
rests_on Term.Headed.given

/-! ### The block's own constants -/

variable (h : Inducted world names written types nesting made plain frame found taken) (enough : ids.length = written.first written.types.length) (within : world.Within larger) (added : world.Added (written.added names ids frame.indices found taken.plain) larger)
include added in
theorem WrittenBlock.declared_there {place : Nat} {type : WrittenType} (is : written.types[place]? = some type) :
    larger.declared (ids.getD (written.first place) 0) = some ⟨names, type.type, .postulate⟩ ∧ larger.block (ids.getD (written.first place) 0) = some (written.block names ids frame.indices found taken.plain) :=
  added.here _ (WrittenBlock.added_among.mpr ⟨place, type, is, List.mem_cons_self⟩)
include added in
theorem WrittenBlock.constants_fit : ∀ constant ∈ written.constants names ids, Solid larger [] 0 constant := by
  intro constant among
  obtain ⟨place, low, rfl⟩ := List.mem_map.mp among
  exact ⟨_, (WrittenBlock.declared_there added (List.getElem?_eq_getElem (List.mem_range.mp low))).1, by simp⟩
include added in
theorem WrittenBlock.families_fit : ∀ family ∈ (written.block names ids frame.indices found taken.plain).families, Solid larger [] 0 (.constant family.id (names.map .parameter)) ∧ ∀ case ∈ family.cases, Solid larger [] 0 (.constant case.id (names.map .parameter)) := by
  intro family among
  obtain ⟨place, at_⟩ := List.getElem?_of_mem among
  obtain ⟨type, type_is, rfl⟩ := WrittenBlock.family_at at_
  exact ⟨⟨_, (WrittenBlock.declared_there added type_is).1, by simp⟩, fun case case_in => ⟨_, (added.here _ (WrittenBlock.added_among.mpr ⟨place, type, type_is, List.mem_cons_of_mem _ (List.mem_map_of_mem case_in)⟩)).1, by simp⟩⟩
include added enough in
/-- Each type's id is one, and its alone. -/
theorem WrittenBlock.apart : (written.block names ids frame.indices found taken.plain).Apart := by
  have apart : ids.Nodup := by have := added.apart; rwa [WrittenBlock.added_ids enough] at this
  intro place family at_
  obtain ⟨type, type_is, rfl⟩ := WrittenBlock.family_at at_
  refine ⟨added.nonzero _ (WrittenBlock.added_among.mpr ⟨place, type, type_is, List.mem_cons_self⟩), fun before less other at_' same => ?_⟩
  obtain ⟨type', type_is', rfl⟩ := WrittenBlock.family_at at_'
  exact absurd (WrittenBlock.first_apart enough apart type_is' type_is same) (by omega)
rests_on WrittenBlock.families_fit
rests_on WrittenBlock.apart

/-! ### The block made plain -/

theorem frees_closed {function : Bool} {body : Term} {id : Int} {entered : List (Int × Term)} (at_ : id ∈ (Term.over function entered body).frees) : (id ∈ body.frees ∧ id ∉ entered.map (·.1)) ∨ ∃ one ∈ entered, id ∈ one.2.frees := by
  induction entered with
  | nil => exact .inl ⟨at_, by simp⟩
  | cons one rest ih =>
    have : id ∈ one.2.frees ∨ id ∈ ((Term.over function rest body).enclosed one.1 false 0).frees := by cases function <;> simpa [Term.over, Term.frees] using at_
    rcases this with is | is
    · exact .inr ⟨one, List.mem_cons_self, is⟩
    · obtain ⟨is, apart⟩ := frees_enclosed is
      exact (ih is).imp (fun ⟨is, no⟩ => ⟨is, by simpa using ⟨apart, by simpa using no⟩⟩) fun ⟨other, among, is⟩ => ⟨other, List.mem_cons_of_mem _ among, is⟩
theorem Inducted.solid : Inducted world names written types nesting made plain frame found taken → ∀ type ∈ made ++ plain, Solid world types 0 type.type ∧ ∀ case ∈ type.cases, Solid world types 0 case := fun h type among =>
  let ⟨_, unwound⟩ := h.unwound; (List.mem_append.mp among).elim (unwound.fits type) (unwound.stood.fits type)
theorem Inducted.closing_type (h : Inducted world names written types nesting made plain frame found taken) {type : WrittenType} (among : type ∈ (nesting.closing written.parameters (made ++ plain)).types) :
    ∃ type' ∈ made ++ plain, type.type = type'.type ∧ ∀ case ∈ type.cases, ∃ case' ∈ type'.cases, case = Term.over false ((WrittenBlock.mk written.parameters (made ++ plain)).entered nesting.keys) case' := by
  obtain ⟨type', here, rfl⟩ := List.mem_map.mp among
  exact ⟨type', here, rfl, fun case among => let ⟨case', here, is⟩ := List.mem_map.mp among; ⟨case', here, is.symm⟩⟩
include within in
theorem Inducted.plain_fits (whole : world.Whole) (h : Inducted world names written types nesting made plain frame found taken) :
    ∀ type ∈ (nesting.closing written.parameters (made ++ plain)).types, Solid larger [] 0 type.type ∧ ∀ case ∈ type.cases, Solid larger [] 0 case := by
  intro type among
  obtain ⟨type', here, same, cases_⟩ := h.closing_type among
  obtain ⟨_, unwound⟩ := h.unwound
  have headers : ∀ one ∈ (WrittenBlock.mk written.parameters (made ++ plain)).entered nesting.keys, Solid world types 0 one.2 ∧ one.2.frees = [] := fun one among => by
    obtain ⟨place, other, -, other_is, is⟩ := WrittenBlock.entered_at among
    rw [is]; exact ⟨(h.solid other (List.mem_of_getElem? other_is)).1, (h.inside whole other (List.mem_of_getElem? other_is)).1⟩
  refine ⟨by rw [same]; exact ((h.solid type' here).1.across within).alone (h.inside whole type' here).1, fun case case_in => ?_⟩
  obtain ⟨case', case_here, rfl⟩ := cases_ case case_in
  refine ((Solid.over (fun one among => (headers one among).1) ((h.solid type' here).2 case' case_here)).across within).alone (List.eq_nil_iff_forall_not_mem.mpr fun id at_ => ?_)
  rcases frees_closed at_ with ⟨named, no⟩ | ⟨one, among, named⟩
  · exact no (by rw [WrittenBlock.entered_keys unwound.keys_long]; exact (h.inside whole type' here).2 case' case_here id named)
  · rw [(headers one among).2] at named; cases named
rests_on Inducted.plain_fits

/-! ### The containers -/

/-- What stands for a type added, as a function of the parameters, at the block's constants. -/
def Nesting.nested (nesting : Nesting) (constants : List Term) : List Term := (nesting.added.map fun one => Term.over true nesting.parameters one.2).map (Term.instead (nesting.keys.zip constants))
theorem Inducted.types_long (h : Inducted world names written types nesting made plain frame found taken) : nesting.types.length = written.types.length := by
  obtain ⟨_, unwound⟩ := h.unwound; simpa [WrittenBlock.over, WrittenBlock.turned] using unwound.stood.long
include within added in
theorem Inducted.nested_fits (h : Inducted world names written types nesting made plain frame found taken) : ∀ one ∈ nesting.nested (written.constants names ids), Solid larger [] 0 one := by
  intro term among
  obtain ⟨_, there, rfl⟩ := List.mem_map.mp among
  obtain ⟨one, one_in, rfl⟩ := List.mem_map.mp there
  obtain ⟨_, unwound⟩ := h.unwound
  have constants : ∀ one ∈ nesting.keys.zip (written.constants names ids), one.2 ∈ written.constants names ids := fun one among => (List.of_mem_zip among).2
  have fits := (Solid.over (function := true) (fun one among => (unwound.stood.parameters one among).2) (unwound.stood.contains one one_in).1).across within
  refine (Solid.instead (fun one among => (WrittenBlock.constants_fit added _ (constants one among)).anywhere) fits).alone (List.eq_nil_iff_forall_not_mem.mpr fun id at_ => ?_)
  obtain ⟨named, apart⟩ := frees_instead (fun one among => (WrittenBlock.constants_fit added _ (constants one among)).fit.names_none) at_
  have written_ : id ∈ nesting.types := by
    refine (h.stays.leading (rest := .bound 0) (some_ := (· ∈ nesting.types)) (other := one.2) fun key at_ => ?_).over (function := true) id named
    obtain ⟨_, _, args, _, is, -, -, all⟩ := (unwound.stood.contains one one_in).2
    have raw := unwound.stood.raw one (List.mem_append_right _ one_in) key at_
    rw [is] at at_
    rcases frees_applied.mp at_ with at_ | ⟨arg, arg_in, at_⟩
    · simp [Term.frees] at at_
    · have := all arg arg_in key at_
      simp only [Nesting.scope, Nesting.keys, List.mem_append] at this
      rcases this with is | is | is
      · exact .inl is
      · exact .inr is
      · exact .inl (raw is)
  obtain ⟨place, low, rfl⟩ := List.mem_iff_getElem.mp written_
  refine apart (nesting.types[place], written.constant names ids place) (List.mem_of_getElem? (i := place) ?_) rfl
  have low' : place < written.types.length := by rw [← h.types_long]; exact low
  rw [List.getElem?_zip_eq_some]
  exact ⟨by rw [Nesting.keys, List.getElem?_append_left low, List.getElem?_eq_getElem low], by simp [WrittenBlock.constants, List.getElem?_range low']⟩
theorem Inducted.parameters_long (h : Inducted world names written types nesting made plain frame found taken) : nesting.parameters.length = written.parameters := by
  obtain ⟨_, _, _, _, -, -, -, -, -, same, long, -⟩ := h.licensed.right
  have := congrArg List.length (h.framed.2.symm.trans same)
  simp only [List.length_map] at this
  exact this.trans long
/-- A container at the block's parameters is what it is written as, given its own arguments. -/
theorem Inducted.container_head (h : Inducted world names written types nesting made plain frame found taken) {constants given : List Term} {one : Int × Term} {id : Int} {levels : List Level} {args : List Term} (is : one.2 = (Term.constant id levels).applied args) (long : given.length = written.parameters) :
    (((Term.over true nesting.parameters one.2).instead (nesting.keys.zip constants)).given_all given).head = .constant id levels := by
  refine Term.Headed.given (Term.Headed.instead ?_)
  rw [long, ← h.parameters_long]
  exact Term.Headed.over (by rw [is]; simp [Term.head_applied, Term.head])
theorem Inducted.contained (h : Inducted world names written types nesting made plain frame found taken) {constants : List Term} : Contained_all (nesting.nested constants) written.parameters := by
  intro term among given long
  obtain ⟨_, there, rfl⟩ := List.mem_map.mp among
  obtain ⟨one, one_in, rfl⟩ := List.mem_map.mp there
  obtain ⟨_, unwound⟩ := h.unwound
  obtain ⟨id, levels, args, _, is, -⟩ := (unwound.stood.contains one one_in).2
  exact ⟨id, levels, h.container_head is long⟩
theorem Inducted.roomy (h : Inducted world names written types nesting made plain frame found taken) {first : WrittenType} (is : (nesting.closing written.parameters (made ++ plain)).types[0]? = some first) : written.parameters ≤ first.type.spans := by
  obtain ⟨count, -, low⟩ := h.licensed.spans.headers 0 first is
  exact Nat.le_trans (Nat.le_add_right _ _) low
theorem Inducted.long (h : Inducted world names written types nesting made plain frame found taken) {indices : List Nat} {plain_ : Bool} {constants : List Term} : (nesting.closing written.parameters (made ++ plain)).types.length = (written.block names ids indices found plain_).families.length + (nesting.nested constants).length := by
  obtain ⟨_, unwound⟩ := h.unwound
  have := unwound.long
  simp only [WrittenBlock.over, WrittenBlock.turned, List.length_map] at this
  simp [Nesting.closing, WrittenBlock.turned, WrittenBlock.block, Nesting.nested, this, unwound.stood.count]
rests_on Inducted.nested_fits
rests_on Inducted.contained
rests_on Inducted.roomy
rests_on Inducted.long
end Language.Kernel
