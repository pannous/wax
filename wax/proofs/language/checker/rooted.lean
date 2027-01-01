/- What the environment's lists say of the world it tells of: exactly the axioms each declaration comes to, through what it names, and no declaration comes back to itself. -/
import licensing
import together
import dependence_notes
import found_names
namespace Language.Kernel
open Language.Forms
variable {world : World} {r : Roll}

/-! ### What a typed term uses is declared -/

theorem Term.placed_uses {values : List Term} {used : Int} : ∀ {term : Term} {depth : Nat}, term.uses used → (term.placed values depth).uses used := by
  intro term
  induction term with
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro depth h; simp only [Term.placed, Term.uses] at h ⊢; exact h.imp ih jh
  | letIn _ _ _ ih jh kh => intro depth h; simp only [Term.placed, Term.uses] at h ⊢; exact h.imp ih (·.imp jh kh)
  | projection _ _ _ ih => intro depth h; exact h.imp (fun is => is) ih
  | constant => intro depth h; exact h
  | _ => intro depth h; simp [Term.uses] at h
theorem Term.uses_applied {used : Int} : ∀ {given : List Term} {function : Term}, function.uses used → (function.applied given).uses used
  | [], _, is => is
  | one :: rest, function, is => Term.uses_applied (given := rest) (function := .apply function one) (.inl is)
/-- A term that has a type uses only what is declared. -/
theorem Typed.uses {hypotheses : Hypotheses} {term type : Term} {used : Int} : Typed world hypotheses term type → term.uses used → world.declared used ≠ none
  | .free _, is | .sort, is | .text _, is => by simp [Term.uses] at is
  | .constant known _, is => by simp only [Term.uses] at is; subst is; simp [known]
  | .apply function _ _ argument _, is => is.elim function.uses argument.uses
  | .lambda domain _ _ body, is | .pi domain _ _ body _ _, is => is.elim domain.uses fun is => body.uses (Term.placed_uses is)
  | .letIn type _ value _ body, is => is.elim type.uses (·.elim value.uses fun is => body.uses (Term.placed_uses is))
  | .number (literal := literal) is _, named => by cases literal <;> simp [Term.uses, Term.count] at named is
  | .field of _ _ _ _ lies _ _, is => is.elim (fun is => lies.uses (Term.uses_applied is)) of.uses
rests_on Typed.uses
/-- What a licensed declaration's type and value use is declared. -/
theorem Licensed.uses {declared : Declared} {hypotheses : Hypotheses} {law : Bool} {offered : Option Term} (h : Licensed world hypotheses declared law offered) {used : Int} (is : Uses (declared.type :: offered.toList) used) : world.declared used ≠ none := by
  obtain ⟨term, among, is⟩ := is
  rcases List.mem_cons.mp among with rfl | among
  · obtain ⟨_, _, typed, -⟩ := h.typed; exact typed.uses is
  · obtain ⟨_, typed, -⟩ := h.valued term (by simpa using among); exact typed.uses is

/-! ### The lists and the world -/

/-- The lists say of every declaration exactly the axioms it comes to through what it names; what is named is declared, and what waits for a declaration rests on itself and names what its type uses. No declaration comes back to itself (`Rests.Exact.founded`). -/
structure Rooted (world : World) (waits : Int → Prop) (kept : Rests) (all : Dependences) : Prop where
  exact_ : kept.Exact all
  told : ∀ id, all id = none ↔ world.declared id = none
  names : ∀ id used, all.Names id used → world.declared used ≠ none
  waits : ∀ id, waits id → all.Own id ∧ ∀ declared, world.declared id = some declared → ∀ used, all.Names id used → declared.type.uses used
theorem Rooted.start (none : ∀ id, world.declared id = .none) : Rooted world (fun _ => False) (fun _ => []) (fun _ => .none) := ⟨.none, fun id => by simp [none id], fun _ _ ⟨_, is, _⟩ => (by cases is), fun _ => False.elim⟩
/-- What comes from a declaration is declared. -/
theorem Rooted.reached {waits : Int → Prop} {kept : Rests} {all : Dependences} {start last : Int} (h : Rooted world waits kept all) (reaches : all.Reaches start last) (is : world.declared start ≠ none) : world.declared last ≠ none := by
  induction reaches with
  | here => exact is
  | through step _ ih => exact ih (h.names _ _ step)
/-- What the lists say anything of is declared. -/
theorem Rooted.found {waits : Int → Prop} {kept : Rests} {all : Dependences} {start last : Int} (h : Rooted world waits kept all) (finds : kept.Finds start last) : world.declared start ≠ none := by
  obtain ⟨reaches, _, own, _⟩ := (h.exact_.finds _ _).mp finds
  intro is
  have absent := (h.told _).mpr is
  cases reaches with
  | here => rw [absent] at own; cases own
  | through step _ => obtain ⟨_, is, _⟩ := step; rw [absent] at is; cases is

/-- A promise kept, or a declaration that is new, is noted: the lists are exact again. -/
theorem Rooted.noted {waits : Int → Prop} {kept now : Rests} {all : Dependences} {id : Int} {declared : Declared} {block : Option Block} {one : Dependence} (h : Rooted world waits kept all) (names : ∀ used, one.names used → world.declared used ≠ none) (noted : kept.Noted id one now)
    (room : world.declared id ≠ none → waits id ∧ (∀ used, one.names used → ¬ kept.Finds used id) ∧ ∀ used, all.Names id used → one.names used) : Rooted (world.with id declared block) (fun other => waits other ∧ other ≠ id) now (all.with id one) := by
  have declared_ (used : Int) (is : world.declared used ≠ none) : (world.with id declared block).declared used ≠ none := by
    by_cases same : used = id
    · subst same; simp [World.with_here]
    · rwa [World.with_apart same]
  refine ⟨?_, fun other => ?_, fun other used is => ?_, fun other ⟨waits_, apart⟩ => ?_⟩
  · by_cases known : world.declared id = none
    · have absent := (h.told id).mpr known
      refine h.exact_.noted noted (fun used is reaches => h.reached reaches (names used is) known) (fun used ⟨_, is, _⟩ => by rw [absent] at is; cases is) (.inr fun other reaches => ?_)
      cases reaches with
      | here => rfl
      | through step rest => exact absurd known (h.reached rest (h.names _ _ step))
    · obtain ⟨waits_, apart, more⟩ := room known
      have own := (h.waits id waits_).1
      exact h.exact_.noted noted (fun used is reaches => apart used is ((h.exact_.finds _ _).mpr ⟨reaches, own⟩)) more (.inl own)
  · by_cases same : other = id
    · subst same; simp [Dependences.with, World.with_here]
    · rw [World.with_apart same, ← h.told other]; simp [Dependences.with, same]
  · by_cases same : other = id
    · subst same; exact declared_ _ (names _ (Dependences.names_here.mp is))
    · exact declared_ _ (h.names _ _ ((Dependences.names_with same).mp is))
  · obtain ⟨own, bare⟩ := h.waits other waits_
    refine ⟨(Dependences.own_with apart).mpr own, fun before known used is => bare before ?_ used ((Dependences.names_with apart).mp is)⟩
    rwa [World.with_apart apart] at known
rests_on Rooted.noted
/-- What is declared may wait for its declaration where it rests on itself and names no more than its type uses. -/
theorem Rooted.promised {waits : Int → Prop} {kept : Rests} {all : Dependences} {id : Int} {declared : Declared} (h : Rooted world (fun other => waits other ∧ other ≠ id) kept all) (known : world.declared id = some declared) (own : all.Own id) (bare : ∀ used, all.Names id used → declared.type.uses used) :
    Rooted world (fun other => waits other ∨ other = id) kept all :=
  ⟨h.exact_, h.told, h.names, fun other is => by
    by_cases same : other = id
    · subst same; exact ⟨own, fun now known' => by rw [known] at known'; cases known'; exact bare⟩
    · exact h.waits other ⟨is.resolve_right same, same⟩⟩

/-- Declarations have joined the dependences: what is none of them depends on what it did, and each of them on what is told of it, of which it names all that was declared before. -/
def Dependences.Joined (all : Dependences) (world : World) (on : Entry → Dependence → Prop) (added : List (Int × Entry)) (larger : Dependences) : Prop :=
  (∀ id, (∀ one ∈ added, one.1 ≠ id) → larger id = all id) ∧ ∀ one ∈ added, ∃ told now, on one.2 told ∧ larger one.1 = some now ∧ now.own = told.own ∧ (∀ used, now.names used → told.names used) ∧ ∀ used, told.names used → world.declared used ≠ none → now.names used
/-- These declarations may be noted together: nothing they name comes back to one that was declared before, which is a promise now kept, and what keeps a promise names all that its type uses. -/
def Dependences.Apart (all : Dependences) (world : World) (on : Entry → Dependence → Prop) (added : List (Int × Entry)) : Prop :=
  ∀ one ∈ added, ∀ told, on one.2 told → (∀ used, told.names used → ∀ other ∈ added, world.declared other.1 ≠ none → ¬ all.Reaches used other.1) ∧ (world.declared one.1 ≠ none → ∀ used, one.2.1.type.uses used → told.names used)
theorem Dependences.Reaches.before {all : Dependences} {id start last : Int} {one : Dependence} (h : (all.with id one).Reaches start last) : all.Reaches start last ∨ ∃ used, one.names used ∧ all.Reaches used last := by
  induction h with
  | here => exact .inl .here
  | @through start used last step _ ih =>
    refine ih.elim (fun rest => ?_) .inr
    by_cases same : start = id
    · subst same; exact .inr ⟨used, Dependences.names_here.mp step, rest⟩
    · exact .inl (.through ((Dependences.names_with same).mp step) rest)
/-- Declarations noted together, each of them new or in the place of its promise. -/
theorem Rooted.notes {waits : Int → Prop} {kept now : Rests} {all : Dependences} {on : Entry → Dependence → Prop} {added : List (Int × Entry)} (h : Rooted world waits kept all) (notes : kept.Notes on added now) (opens : world.Opens added) (vacant : world.Vacant waits added) (apart : all.Apart world on added) :
    ∃ larger, Rooted (world.grown added) (Unkept waits added) now larger ∧ all.Joined world on added larger ∧ (∀ one ∈ added, (world.grown added).declared one.1 ≠ none) := by
  let Clear (used : Int) : Prop := ∀ other ∈ added, world.declared other.1 ≠ none → ¬ all.Reaches used other.1
  suffices ∀ (some_ : List (Int × Entry)), kept.Notes on some_ now → some_ <+: added → ∃ larger, Rooted (world.grown some_) (Unkept waits some_) now larger ∧ all.Joined world on some_ larger ∧ (∀ one ∈ some_, (world.grown some_).declared one.1 ≠ none) ∧ ∀ used, Clear used → ∀ other ∈ added, world.declared other.1 ≠ none → ¬ larger.Reaches used other.1 by
    obtain ⟨larger, a, b, c, -⟩ := this added notes (List.prefix_refl _); exact ⟨larger, a, b, c⟩
  clear notes
  intro some_ notes
  induction notes with
  | none => exact fun _ => ⟨all, by rw [Unkept.none]; exact h, ⟨fun _ _ => rfl, by simp⟩, by simp, fun _ is => is⟩
  | @next some_ id what on_ now after before told noted ih =>
    intro front
    obtain ⟨larger, rooted, ⟨same, joined⟩, there, clear⟩ := ih ((List.prefix_append _ _).trans front)
    obtain ⟨rest, all_is⟩ := front
    have here : added[some_.length]? = some (id, what) := by simp [← all_is]
    have among_ : (id, what) ∈ added := List.mem_of_getElem? here
    have first : added.take some_.length = some_ := by simp [← all_is]
    have room := vacant _ _ here
    have opens := (opens _ _ here).2
    rw [first] at room opens
    have noted' : now.Noted id ⟨fun used => on_.names used ∧ (world.grown some_).declared used ≠ none, on_.own⟩ after :=
      ⟨noted.apart, fun last => (noted.here last).trans (or_congr_right ⟨fun ⟨used, names, finds⟩ => ⟨used, ⟨names, rooted.found finds⟩, finds⟩, fun ⟨used, names, finds⟩ => ⟨used, names.1, finds⟩⟩)⟩
    have more := rooted.noted (declared := what.1) (block := what.2) (one := ⟨fun used => on_.names used ∧ (world.grown some_).declared used ≠ none, on_.own⟩) (fun used is => is.2) noted' fun known => by
      obtain ⟨waited, new⟩ := room.resolve_left known
      have declared_ : world.declared id ≠ none := fun none => by obtain ⟨⟨_, own, _⟩, _⟩ := h.waits id waited; rw [(h.told _).mpr none] at own; cases own
      obtain ⟨far, all_⟩ := apart _ among_ _ told
      refine ⟨⟨waited, new⟩, fun used is finds => clear used (far used is.1) _ among_ declared_ ((rooted.exact_.finds _ _).mp finds).1, fun used is => ⟨all_ declared_ used ?_, rooted.names _ _ is⟩⟩
      obtain ⟨before_, known_⟩ := Option.ne_none_iff_exists'.mp known
      have := (rooted.waits id ⟨waited, new⟩).2 before_ known_ used is
      rwa [(opens.1 before_ known_).1] at this
    have apart_ : ∀ one ∈ some_, one.1 ≠ id := fun one among same => room.elim (fun none => there one among (same ▸ none)) fun is => is.2 one among same
    have kept_ {other : Int} (is : other ≠ id) : (larger.with id ⟨fun used => on_.names used ∧ (world.grown some_).declared used ≠ none, on_.own⟩) other = larger other := by simp [Dependences.with, is]
    rw [World.grown_one, ← Unkept.one]
    refine ⟨_, more, ⟨fun other is => (kept_ fun same => is (id, what) (by simp) same.symm).trans (same other fun one among => is one (List.mem_append_left _ among)), fun one among => ?_⟩, fun one among => ?_, fun used is other among known reaches => reaches.before.elim (clear used is other among known) fun ⟨used', names, rest⟩ => clear used' ((apart _ among_ _ told).1 used' names.1) other among known rest⟩
    · rcases List.mem_append.mp among with among | among
      · obtain ⟨told, now, a, b, c⟩ := joined one among
        exact ⟨told, now, a, (kept_ (apart_ one among)).trans b, c⟩
      · obtain rfl := List.mem_singleton.mp among
        exact ⟨on_, ⟨fun used => on_.names used ∧ (world.grown some_).declared used ≠ none, on_.own⟩, told, by simp [Dependences.with], rfl, fun _ is => is.1, fun used is known => ⟨is, World.grown_declared known⟩⟩
    · rcases List.mem_append.mp among with among | among
      · rw [World.with_apart (apart_ one among)]; exact there one among
      · obtain rfl := List.mem_singleton.mp among
        simp [World.with_here]
rests_on Rooted.notes
theorem World.Fresh.start {added : List (Int × Entry)} (fresh : world.Fresh added) : ∀ one ∈ added, world.declared one.1 = none := fun one among => by
  obtain ⟨place, at_⟩ := List.getElem?_of_mem among
  exact Classical.byContradiction fun known => World.grown_declared (added := added.take place) known (fresh place one at_)
/-- What is new keeps no promise. -/
theorem Rooted.unkept {waits : Int → Prop} {kept : Rests} {all : Dependences} {added : List (Int × Entry)} (h : Rooted world waits kept all) (fresh : world.Fresh added) : ∀ one ∈ added, ¬ waits one.1 := fun one among is => by
  have none := fresh.start one among
  obtain ⟨⟨_, own, _⟩, _⟩ := h.waits _ is
  rw [(h.told _).mpr none] at own; cases own
theorem Unkept.fresh {waits : Int → Prop} {added : List (Int × Entry)} (none : ∀ one ∈ added, ¬ waits one.1) : Unkept waits added = waits := funext fun id => propext ⟨fun is => is.1, fun is => ⟨is, fun one among same => none one among (same ▸ is)⟩⟩
/-- Declarations noted together, each of them new. -/
theorem Rooted.notes_fresh {waits : Int → Prop} {kept now : Rests} {all : Dependences} {on : Entry → Dependence → Prop} {added : List (Int × Entry)} (h : Rooted world waits kept all) (notes : kept.Notes on added now) (opens : world.Opens added) (fresh : world.Fresh added) :
    ∃ larger, Rooted (world.grown added) waits now larger ∧ all.Joined world on added larger ∧ (∀ one ∈ added, (world.grown added).declared one.1 ≠ none) := by
  have none_ := h.unkept fresh
  have := h.notes notes opens (fun place one is => .inl (fresh place one is)) fun one among told _ => ⟨fun _ _ other among' known => absurd (fresh.start other among') known, fun known => absurd (fresh.start one among) known⟩
  rwa [Unkept.fresh none_] at this
rests_on Rooted.notes_fresh

def Quotients.names : List String := ["quotient", "quotient.of", "quotient.lift", "quotient.induct"]
/-- A name that may be promised: no recursor has it, and none of the quotients. -/
def Promisable (name : String) : Prop := (∀ type, name ≠ type ++ ".recursor") ∧ name ∉ Quotients.names
/-- The same places, where the lists are exact of what this world's declarations depend on. What waits is found under names that may be promised. -/
abbrev Roll.rooted (r : Roll) (world : World) (waits : Int → Prop) (all : Dependences) : Roll := { r with waits, means := fun name id => waits id → Promisable name, keeps := fun kept => Rooted world waits kept all }
/-- The same, where what is not declared is found under such names too: a promise is about to be made. -/
abbrev Roll.promising (r : Roll) (world : World) (waits : Int → Prop) (all : Dependences) : Roll := { r.rooted world waits all with means := fun name id => waits id ∨ world.declared id = none → Promisable name }
/-- Nothing waits that is not declared. -/
theorem Rooted.awaited {waits : Int → Prop} {kept : Rests} {all : Dependences} {id : Int} (h : Rooted world waits kept all) (is : waits id) : world.declared id ≠ none := fun none => by
  obtain ⟨⟨_, own, _⟩, _⟩ := h.waits _ is
  rw [(h.told _).mpr none] at own; cases own
theorem Enrolled.unmet {waits : Int → Prop} {all : Dependences} {objects : List Object} (h : Enrolled world (r.rooted world waits all) objects) (name : String) (id : Int) (none : world.declared id = .none) : (r.rooted world waits all).means name id := fun is =>
  let ⟨_, rooted, _⟩ := h.exactly; absurd none (rooted.awaited is)
/-- Before a promise nothing has a name that is not declared. -/
theorem Enrolled.promising {waits : Int → Prop} {all : Dependences} {objects : List Object} (h : Enrolled world (r.rooted world waits all) objects) : Enrolled world (r.promising world waits all) objects :=
  Enrolled.fits (r := r.promising world waits all) (means := fun name id => waits id → Promisable name) h fun _ _ known means is => means (is.resolve_right known)
variable {id : Int} {d : Value} {declared : Declared} {law : Bool} {offered : Option Term} {waits : Int → Prop} {all : Dependences} {state after : State}
/-- What is let in depends on what its type and its value use, and on itself where it is written as an axiom or named Fail. -/
theorem LetIn.rooted (h : LetIn world (r.rooted world waits all) id d declared law offered state after) :
    Goes (world.with id declared) (r.rooted (world.with id declared) (fun other => waits other ∧ other ≠ id) (all.with id ⟨Uses (declared.type :: offered.toList), Axiomatic (r.seen state.objects) d ∨ r.Fails after.objects id⟩)) state after := by
  obtain ⟨free, licensed, -, goes⟩ := h
  refine (goes.meaning (means := fun name other => waits other ∧ other ≠ id → Promisable name) fun _ _ _ means is => means is.1).known fun now ⟨kept, wide, rooted, own, room, noted⟩ => ?_
  have := rooted.noted (declared := declared) (block := none) (fun used => licensed.uses) noted fun known => ⟨(room known).1, (room known).2, fun used is => ?_⟩
  · rwa [show (wide = true) = _ from propext own] at this
  · obtain ⟨before, known_⟩ := Option.ne_none_iff_exists'.mp known
    have names := (rooted.waits id (room known).1).2 before known_ used is
    rw [(free.1 before known_).1] at names
    exact ⟨_, List.mem_cons_self, names⟩
rests_on LetIn.rooted
/-- A promise depends on what its type uses and on itself, until its declaration comes. -/
theorem PromisedIn.rooted (axiomatic : Axiomatic (r.seen state.objects) d) (bare : offered = none) (h : PromisedIn world (r.promising world waits all) id d declared law offered state after) :
    Goes (world.with id declared) (r.rooted (world.with id declared) (fun other => waits other ∨ other = id) (all.with id ⟨Uses [declared.type], True⟩)) state after := by
  obtain ⟨free, licensed, -, goes⟩ := h
  subst bare
  obtain ⟨_, ⟨_, _, _, _, waited, _⟩, _⟩ := goes.enrolled.exactly
  refine (goes.meaning (means := fun name other => waits other ∨ other = id → Promisable name) fun _ other _ means is => means (is.elim .inl fun same => ?_)).known fun now ⟨kept, wide, rooted, own, room, noted⟩ => ?_
  · exact (Classical.em (world.declared id = none)).elim (fun none => .inr (same ▸ none)) fun known => .inl (same ▸ (waited known).1)
  have own : wide = true := own.mpr (.inl axiomatic)
  subst own
  have := rooted.noted (declared := declared) (block := none) (fun used => licensed.uses) noted fun known => ⟨(room known).1, (room known).2, fun used is => ?_⟩
  · refine Rooted.promised (by simpa using this) World.with_here (Dependences.own_here.mpr trivial) fun used is => ?_
    obtain ⟨term, among, uses⟩ := Dependences.names_here.mp is
    obtain rfl := List.mem_singleton.mp among
    exact uses
  · obtain ⟨before, known_⟩ := Option.ne_none_iff_exists'.mp known
    have names := (rooted.waits id (room known).1).2 before known_ used is
    rw [(free.1 before known_).1] at names
    exact ⟨_, List.mem_cons_self, names⟩
rests_on PromisedIn.rooted
/-- Declarations made together have joined the dependences, where none of them keeps a promise. -/
theorem Goes.rooted {on : Entry → Dependence → Prop} {added : List (Int × Entry)} (opens : world.Opens added) (fresh : world.Fresh added) (h : Goes (world.grown added) (((r.rooted world waits all).noting on added).having added) state after) :
    ∃ larger, all.Joined world on added larger ∧ Goes (world.grown added) (r.rooted (world.grown added) waits larger) state after := by
  obtain ⟨now, ⟨kept, rooted, notes⟩, enrolled⟩ := h.enrolled.exactly
  obtain ⟨larger, rooted', joined, -⟩ := rooted.notes_fresh notes opens fresh
  exact ⟨larger, joined, h.globals, h.output, h.sees, Enrolled.same_waits (r := r.rooted (world.grown added) waits larger) (Unkept.fresh (rooted.unkept fresh)) (enrolled.known fun _ is => is ▸ rooted')⟩
rests_on Goes.rooted
/-- The same where they may keep promises, and new ones are made of those. -/
theorem Goes.rooted_twice {on on' : Entry → Dependence → Prop} {added others : List (Int × Entry)} (opens : world.Opens added) (vacant : world.Vacant waits added) (apart : all.Apart world on added) (opens' : (world.grown added).Opens others) (fresh : (world.grown added).Fresh others)
    (h : Goes ((world.grown added).grown others) ((((((r.rooted world waits all).noting on added).having added).noting on' others)).having others) state after) :
    ∃ between larger, all.Joined world on added between ∧ between.Joined (world.grown added) on' others larger ∧ Goes ((world.grown added).grown others) (r.rooted ((world.grown added).grown others) (Unkept waits added) larger) state after := by
  obtain ⟨now, ⟨middle, ⟨kept, rooted, notes⟩, notes'⟩, enrolled⟩ := (h.meaning (means := fun name id => Unkept waits added id → Promisable name) fun _ _ _ means is => means is.1).enrolled.exactly
  obtain ⟨between, rooted1, joined, -⟩ := rooted.notes notes opens vacant apart
  obtain ⟨larger, rooted2, joined', -⟩ := rooted1.notes_fresh notes' opens' fresh
  exact ⟨between, larger, joined, joined', h.globals, h.output, h.sees, Enrolled.same_waits (r := r.rooted ((world.grown added).grown others) (Unkept waits added) larger) (Unkept.fresh (rooted1.unkept fresh)) (enrolled.known fun _ is => is ▸ rooted2)⟩
rests_on Goes.rooted_twice
end Language.Kernel
