/- A nested block made plain, step by step: what a type added for a container is made of (wax/kernel/nested.wax). -/
import unnesting
import projecting
import cased
import solid
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)} {nesting : Nesting} {u : Nat} {w p : Value} {T C A : Nat} {state : State}

/-- Closed over the block's parameters, each binder of its parameter's type. -/
theorem over_parameters_goes {function : Bool} {body : Term} {x : Value} (h : Beside world types s held state.objects) (undoing : Undoing nesting s held ((s.by held).seen state.objects) u w p T C A) (known : ∀ one ∈ nesting.parameters, typedBy types one.1 = some one.2)
    (hx : Held ((s.by held).seen state.objects) body x) : Calls exported (key% "over_parameters (Unnesting, Term, bool) -> Term") [.object u, x, .truth function] state (ComesBeside world types s held state fun _ objects value => Held objects (Term.over function nesting.parameters body) value) := by
  have reads := fun locals name => undoing.reads h (State.mk locals state.globals state.objects state.world) name rfl
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [reads, List.lookup]
  refine (closed_over_goes (function := function) (state := State.mk _ _ _ _) (by exact h) (by exact hx) (by exact undoing.parameters) known).ends_so ?_
  rintro value _ ⟨types1, objects1, rfl, since1, h1, is⟩
  exact ⟨types1, objects1, rfl, since1, h1, is⟩
rests_on over_parameters_goes

/-- `at_container`: what is declared, at the container's levels and arguments, closed over the block's parameters. -/
theorem at_container_goes (depth : Nat) {id container_id : Int} {own levels : List Level} {args : List Term} {d x : Value} (h : Beside world types s held state.objects) (undoing : Undoing nesting s held ((s.by held).seen state.objects) u w p T C A)
    (known : ∀ one ∈ nesting.parameters, typedBy types one.1 = some one.2) (hd : Held ((s.by held).seen state.objects) (.constant id own) d) (hx : Held ((s.by held).seen state.objects) ((Term.constant container_id levels).applied args) x) (closed : ∀ arg ∈ args, arg.loose = 0)
    (long : ∀ made, world.declared id = some made → levels.length = made.levels.length) : Calls (checking depth) (key% "at_container (Unnesting, Term, Term) -> Term") [.object u, d, x] state
      (ComesBeside world types s held state fun _ objects value => ∃ made, world.declared id = some made ∧ Held objects (nesting.at levels args made) value) := by
  obtain ⟨steps, budget, depth_, fields, there, is⟩ := h.stands.checking.recorded
  have reads := fun locals name => undoing.reads h (State.mk locals state.globals state.objects state.world) name rfl
  have environment_ : ∀ locals, (State.mk locals state.globals state.objects state.world).part "environment" (.object s.checker) = some s.environment := fun locals => (part_is there _ _ rfl).trans (is _)
  have head_ : ((Term.constant container_id levels).applied args).head = .constant container_id levels := by simp [Term.head_applied, Term.head]
  have arguments_ : ((Term.constant container_id levels).applied args).arguments = args := by simp [Term.arguments_applied, Term.arguments]
  refine Calls.right (function := function% "at_container (Unnesting, Term, Term) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [reads, environment_, List.lookup]
  onward declaration_of_is depth (State.mk _ _ _ _) (by exact h.stands.shows) h.stands.tells hd
  rintro _ _ ⟨rfl, made, declares, address, name, names, type, kind, rfl, there_, names_, type_, -⟩
  have parts := fun locals name => part_is (hide_sees there_ (by nofun)) (State.mk locals state.globals state.objects state.world) name rfl
  straight [parts, List.lookup]
  onward head_is _ x (State.mk _ _ _ _) (by exact hide_sees) hx
  rintro head _ ⟨rfl, given⟩
  rw [head_] at given
  straight []
  onward constant_levels_is (State.mk _ _ _ _) (by exact hide_sees) given
  rintro list _ ⟨rfl, listed⟩
  straight []
  onward Beside.goes (state := State.mk _ _ _ _) (by exact h) fun places stands sees => levels_comes stands (long made declares) (type_.seen sees) (names_.seen sees) (listed.seen sees)
  rintro levelled _ ⟨types1, objects1, rfl, since1, h1, levelled_⟩
  straight []
  onward Beside.goes (state := State.mk _ _ _ _) (by exact h1) fun places stands sees => arguments_comes stands ((hx.seen since1.sees).seen sees)
  rintro given _ ⟨types2, objects2, rfl, since2, h2, given_⟩
  rw [arguments_] at given_
  straight []
  onward Beside.given_all (state := State.mk _ _ _ _) (by exact h2) closed (by exact levelled_.seen since2.sees) (by exact given_)
  rintro body _ ⟨types3, objects3, rfl, since3, h3, body_⟩
  have since := since1.then (since2.then since3)
  straight []
  ending (over_parameters_goes (function := false) (state := State.mk _ _ _ _) (by exact h3) (by exact undoing.seen since.sees) (fun one among => since.extends (known one among)) (by exact body_)).followed
  rintro value _ ⟨types4, objects4, rfl, since4, h4, is⟩
  exact ⟨types4, objects4, rfl, since.then since4, h4, made, declares, is⟩
rests_on at_container_goes

/-- The type of a block that an id names: the first of that id. -/
def Block.Owns (block : Block) (id : Int) (family : Family) : Prop := ∃ place : Nat, block.families[place]? = some family ∧ family.id = id ∧ ∀ before < place, ∀ other, block.families[before]? = some other → other.id ≠ id
theorem Block.Owns.among {block : Block} {id : Int} {family : Family} (owns : block.Owns id family) : family ∈ block.families ∧ family.id = id := let ⟨_, at_, is, _⟩ := owns; ⟨List.mem_of_getElem? at_, is⟩
theorem Block.Owns.one {block : Block} {id : Int} {family other : Family} (owns : block.Owns id family) (owns' : block.Owns id other) : family = other := by
  obtain ⟨place, at_, is, first⟩ := owns
  obtain ⟨place', at_', is', first'⟩ := owns'
  obtain rfl : place = place' := by
    rcases Nat.lt_trichotomy place place' with low | same | low
    · exact absurd is (first' place low _ at_)
    · exact same
    · exact absurd is' (first place' low _ at_')
  exact Option.some.inj (at_.symm.trans at_')

taken_word container_facts "InductiveFacts"
/-- A block an id names has a type of that id, and all that a declaration's type names is declared. -/
structure World.Owned (world : World) : Prop where
  owner : ∀ id block, world.block id = some block → ∃ family ∈ block.families, family.id = id
  founded : ∀ id declared, world.declared id = some declared → declared.type.Founded world
/-- `container_cases`: the cases the container's type was declared with. -/
theorem container_cases_goes (whole : world.Whole) (owned : world.Owned) (depth : Nat) {id : Int} {levels : List Level} {x : Value} (h : Beside world types s held state.objects) (hx : Held ((s.by held).seen state.objects) (.constant id levels) x) :
    Calls (checking depth) (key% "container_cases (Checker, Term) -> list<WrittenCase>") [.object s.checker, x] state
      (Right fun value after => after = state ∧ ∃ block family, world.block id = some block ∧ block.Owns id family ∧ Each ((s.by held).seen state.objects) (Cased ((s.by held).seen state.objects)) family.cases value) := by
  obtain ⟨steps, budget, depth_, fields, there, is⟩ := h.stands.checking.recorded
  have environment_ : ∀ locals, (State.mk locals state.globals state.objects state.world).part "environment" (.object s.checker) = some s.environment := fun locals => (part_is there _ _ rfl).trans (is _)
  refine Calls.right (function := function% "container_cases (Checker, Term) -> list<WrittenCase>") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [environment_]
  onward inductive_facts_is depth (State.mk _ _ _ _) (by exact h.stands.shows) h.stands.tells hx
  rintro facts _ ⟨rfl, (rfl | ⟨⟨declared, declares⟩, block, known, says⟩)⟩
  · straight []
    onward (container_facts_taken (State.mk _ _ _ _) (.inl rfl))
    rintro _ _ ⟨-, rfl, _, no⟩; cases no
  have real : id ≠ 0 := fun none => by rw [show (Term.constant id levels).id = id from rfl, none, whole.unnamed] at declares; cases declares
  obtain ⟨address, record, written, block_levels, families, constants, indices, counts, ids, rfl, there_, block_is, block_there, -, families_there, -⟩ := _root_.id says
  obtain ⟨list, items, rfl, listed, -, each⟩ := families_there.item
  straight []
  onward (container_facts_taken (State.mk _ _ _ _) (.inr ⟨_, rfl⟩))
  rintro _ _ ⟨rfl, rfl, -⟩
  straight [part_is (hide_sees there_ (by nofun)), block_is, part_is (hide_sees block_there (by nofun)), List.lookup]
  onward type_place_is (State.mk _ _ _ _) (by exact hide_sees) says (Named.is.mpr ⟨levels, hx⟩)
  rintro _ _ ⟨rfl, place, rfl, placed⟩
  straight [part_is (hide_sees there_ (by nofun)), block_is, part_is (hide_sees block_there (by nofun)), List.lookup]
  onward family_list_item _ (State.mk _ _ _ _) (by exact hide_sees listed (by nofun))
  rintro item _ ⟨rfl, low, item_at⟩
  rcases placed with ⟨rfl, none_of⟩ | ⟨index, family, rfl, -, at_, is, first⟩
  · obtain ⟨family, among, is⟩ := owned.owner _ _ known
    obtain ⟨index, at_⟩ := List.getElem?_of_mem among
    exact absurd is (none_of real index family at_)
  have item_at := item_at (by omega)
  rw [show ((index : Int) + 1 - 1).toNat = index by omega] at item_at
  obtain ⟨other, at', address5, name5, type5, cases5, rfl, there5, -, cases_there⟩ := each _ _ item_at
  cases at_.symm.trans at'
  straight [part_is (hide_sees there5 (by nofun)), List.lookup]
  exact ⟨block, known, family, ⟨index, at_, is, first⟩, cases_there⟩
rests_on container_cases_goes

/-- `case_constant`: the case at this place of a declared type, at that type's levels. -/
theorem case_constant_goes (whole : world.Whole) (depth : Nat) {id : Int} {levels : List Level} {x : Value} {at_case : Nat} {block : Block} {family : Family} {case : Case} (h : Beside world types s held state.objects) (hx : Held ((s.by held).seen state.objects) (.constant id levels) x)
    (known : world.block id = some block) (owns : block.Owns id family) (case_at : family.cases[at_case]? = some case) : Calls (checking depth) (key% "case_constant (Checker, Term, int) -> Term") [.object s.checker, x, .int (at_case + 1)] state
      (ComesBeside world types s held state fun _ objects value => Held objects (.constant case.id levels) value) := by
  obtain ⟨steps, budget, depth_, fields, there, is⟩ := h.stands.checking.recorded
  have environment_ : ∀ locals, (State.mk locals state.globals state.objects state.world).part "environment" (.object s.checker) = some s.environment := fun locals => (part_is there _ _ rfl).trans (is _)
  refine Calls.right (function := function% "case_constant (Checker, Term, int) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [environment_]
  onward inductive_facts_is depth (State.mk _ _ _ _) (by exact h.stands.shows) h.stands.tells hx
  rintro facts _ ⟨rfl, rfl | ⟨⟨declared, declares⟩, block', known', says⟩⟩
  · straight []
    onward (container_facts_taken (State.mk _ _ _ _) (.inl rfl))
    rintro _ _ ⟨-, rfl, _, no⟩; cases no
  cases known.symm.trans known'
  obtain ⟨place, at_, is, first⟩ := owns
  have real : id ≠ 0 := fun none => by rw [show (Term.constant id levels).id = id from rfl, none, whole.unnamed] at declares; cases declares
  obtain ⟨address, _, _, _, _, _, _, _, _, rfl, -⟩ := _root_.id says
  straight []
  onward (container_facts_taken (State.mk _ _ _ _) (.inr ⟨_, rfl⟩))
  rintro _ _ ⟨rfl, rfl, -⟩
  straight []
  ending Beside.goes (state := State.mk _ _ _ _) (by exact h) fun places stands sees => block_case_at stands (says.seen sees) at_ is case_at first real (hx.seen sees)
  rintro value _ ⟨types1, objects1, rfl, since1, h1, is⟩
  exact ⟨types1, objects1, rfl, since1, h1, is⟩
rests_on case_constant_goes
end Language.Kernel
