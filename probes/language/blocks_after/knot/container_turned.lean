/- What stands for a container turned back into it, given its arguments: `turned_back` (wax/kernel/recursors.wax). -/
import making_all
import unwinding
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)} {m : Making}

/-- The first so many terms of a list, or all it has. -/
theorem taken_any {terms : List Term} {list : Value} {state : State} (count : Nat) (all : AllHeld state.objects terms list) :
    Calls exported (key% "take (list<Term>, int) -> list<Term>") [list, .int count] state (New state (AllHeld · (terms.take count))) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does [↓(subtracted _ _).calls]
  refine (ranged _ _ _ _).mpr ?_
  body_does
  refine Calls.new (cut_is (terms := terms) (from_ := 0) (last := count - 1) (all.later _) (by simp) (min count terms.length) (by omega) (by omega)) ?_
  intro value more is
  body_does
  exact ⟨_, _, rfl, by simp only [List.append_assoc]; rfl, by rw [List.drop_zero, ← List.take_eq_take_min] at is; exact is⟩
rests_on taken_any

/-! ### A case of a type by its place -/

/-- `block_case`: the case at a place of a type of the block, where it has one. -/
theorem block_case_any {block : Block} {at_case : Nat} {levels : List Level} {value x : Value} {id : Int} {state : State} (h : Stands world types s state.objects) (says : Blocks (s.seen state.objects) block value)
    (among_ : ∃ family ∈ block.families, family.id = id) (real : id ≠ 0) (hx : Held (s.seen state.objects) (.constant id levels) x) :
    Calls exported (key% "block_case (InductiveFacts, Term, int) -> Term") [value, x, .int (at_case + 1)] state (Comes world types s state fun _ objects value => ∃ family case, block.Owns id family ∧ family.cases[at_case]? = some case ∧ Held objects (.constant case.id levels) value) := by
  have own := fun locals => type_place_is (id := id) (x := x) (State.mk locals state.globals state.objects state.world) (by exact hide_sees) says (Named.is.mpr ⟨levels, hx⟩)
  obtain ⟨address, fields, written, block_levels, families, constants, indices, counts, ids, rfl, there, block_is, block_there, -, families_there, -, -, -, -, -, -, ids_is, ids_there, -⟩ := _root_.id says
  obtain ⟨list, items, rfl, listed, -, each⟩ := families_there.item
  obtain ⟨list2, items2, rfl, listed2, -, each2⟩ := ids_there.item
  obtain ⟨shape, ⟨name, list3, rfl, listed3⟩, reads⟩ := hx.sight hide_sees
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward own _
  rintro _ _ ⟨rfl, own_place, rfl, placed⟩
  obtain ⟨place, family, rfl, at_, is, first⟩ : ∃ (place : Nat) (family : Family), own_place = place + 1 ∧ block.families[place]? = some family ∧ family.id = id ∧ ∀ before < place, ∀ other, block.families[before]? = some other → other.id ≠ id := by
    rcases placed with ⟨rfl, none_of⟩ | ⟨place, family, rfl, -, at_, is, first⟩
    · obtain ⟨family, inside, is⟩ := among_
      obtain ⟨index, at_⟩ := List.getElem?_of_mem inside
      exact absurd is (none_of real index family at_)
    · exact ⟨place, family, rfl, at_, is, first⟩
  straight [part_is (hide_sees there (by nofun)), ids_is]
  onward places_list_item (place + 1) (State.mk _ _ _ _) (by exact hide_sees listed2 (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((place : Int) + 1 - 1).toNat = place by omega] at item_at
  obtain ⟨other, at', cases_there⟩ := each2 _ _ item_at
  cases at_.symm.trans at'
  obtain ⟨list4, items4, rfl, listed4, -, each4⟩ := cases_there.item
  straight []
  onward int_list_item (at_case + 1) (State.mk _ _ _ _) (by exact hide_sees listed4 (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  obtain ⟨case, case_at, rfl⟩ := each4 _ _ (item_at (by omega))
  rw [show ((at_case : Int) + 1 - 1).toNat = at_case by omega] at case_at
  straight [part_is (hide_sees there (by nofun)), block_is, part_is (hide_sees block_there (by nofun)), List.lookup]
  onward family_list_item (place + 1) (State.mk _ _ _ _) (by exact hide_sees listed (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((place : Int) + 1 - 1).toNat = place by omega] at item_at
  obtain ⟨other, at', address5, name5, type5, cases5, rfl, there5, -, cases_there⟩ := each _ _ item_at
  cases at_.symm.trans at'
  obtain ⟨list6, items6, rfl, listed6, -, each6⟩ := cases_there.item
  straight [part_is (hide_sees there5 (by nofun)), List.lookup]
  onward written_list_item (at_case + 1) (State.mk _ _ _ _) (by exact hide_sees listed6 (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  obtain ⟨other, at', address7, name7, type7, rfl, there7, -⟩ := each6 _ _ (item_at (by omega))
  rw [show ((at_case : Int) + 1 - 1).toNat = at_case by omega] at at'
  cases case_at.symm.trans at'
  have levels_is : ∀ locals, Calls exported (key% "constant_levels (Term) -> list<Level>") [x] ⟨locals, state.globals, state.objects, state.world⟩ (Right fun value after => after = ⟨locals, state.globals, state.objects, state.world⟩ ∧ value = .object list3) := fun locals => by
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [reads]
  straight [part_is (hide_sees there7 (by nofun)), List.lookup]
  onward levels_is _
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  ending Stands.makes (state := State.mk _ _ _ _) (by exact h) (constant_made (levels := levels) case.id name7 _ ⟨_, rfl, by exact listed3⟩) fun sees held => held.seen sees
  rintro value _ ⟨types1, objects1, rfl, since1, held1⟩
  exact ⟨types1, _, rfl, since1, family, case, ⟨place, at_, is, first⟩, case_at, held1⟩
rests_on block_case_any
theorem find_owned {id : Int} {family : Family} : ∀ {families : List Family} {place : Nat}, families[place]? = some family → family.id = id → (∀ before < place, ∀ other, families[before]? = some other → other.id ≠ id) → families.find? (·.id = id) = some family :=
  fun at_ is first => find_first at_ (by simpa using is) fun before low other other_at => by simpa using first before low other other_at
/-- `case_constant`: the case at a place of the type a constant names. -/
theorem case_constant_any (whole : world.Whole) (owned : world.Owned) (depth : Nat) {term : Term} {x : Value} {place : Nat} {state : State} (h : Beside world types s held state.objects) (hx : Held ((s.by held).seen state.objects) term x) (fits : Fit world types 0 term) :
    Calls (checking depth) (key% "case_constant (Checker, Term, int) -> Term") [.object s.checker, x, .int (place + 1)] state
      (ComesBeside world types s held state fun types' objects value => ∃ made, term.case_of world place = some made ∧ Held objects made value ∧ Fit world types' 0 made) := by
  obtain ⟨steps, budget, depth_, fields, there, is⟩ := h.stands.checking.recorded
  have environment_ : ∀ locals, (State.mk locals state.globals state.objects state.world).part "environment" (.object s.checker) = some s.environment := fun locals => (part_is there _ _ rfl).trans (is _)
  refine Calls.right (function := function% "case_constant (Checker, Term, int) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [environment_]
  onward inductive_facts_is depth (State.mk _ _ _ _) (by exact h.stands.shows) h.stands.tells hx
  rintro facts _ ⟨rfl, rfl | ⟨⟨declared, declares⟩, block, known, says⟩⟩
  · straight []
    onward (container_facts_taken (State.mk _ _ _ _) (.inl rfl))
    rintro _ _ ⟨-, rfl, _, no⟩; cases no
  have real : term.id ≠ 0 := fun none => by rw [none, whole.unnamed] at declares; cases declares
  obtain ⟨levels, constant, -⟩ := Term.is_id.mp ⟨real, rfl⟩
  generalize term.id = id at constant declares known real
  subst constant
  obtain ⟨address, _, _, _, _, _, _, _, _, rfl, -⟩ := _root_.id says
  straight []
  onward (container_facts_taken (State.mk _ _ _ _) (.inr ⟨_, rfl⟩))
  rintro _ _ ⟨rfl, rfl, -⟩
  straight []
  ending Beside.goes (state := State.mk _ _ _ _) (by exact h) fun places stands sees => block_case_any stands (says.seen sees) (owned.owner _ _ known) real (hx.seen sees)
  rintro value _ ⟨types1, objects1, rfl, since1, h1, family, case, owns, case_at, is⟩
  refine ⟨types1, objects1, rfl, since1, h1, _, ?_, is, ?_⟩
  · obtain ⟨at_, found, own, first⟩ := owns
    simp only [Term.case_of, known, find_owned found own first, case_at, Option.bind_eq_bind, Option.bind_some]
  · obtain ⟨owner, made, owner_is, made_is, long⟩ := whole.families _ _ _ _ known owns.among.1 owns.among.2 (List.mem_of_getElem? case_at)
    intro declared' is'
    cases made_is.symm.trans is'
    exact (fits _ owner_is).trans long.symm
rests_on case_constant_any

/-! ### The container, given its arguments -/
macro "turn% " name:str : term => `(variable% $name ∈ "turned_back (Making, Turned, list<Term>) -> Term")
macro "turn_statement% " place:num : term => `(statement% $place ∈ "turned_back (Making, Turned, list<Term>) -> Term")
theorem taken_beside {given : List Term} {list : Value} (count : Nat) {state : State} (h : Beside world types s held state.objects) (hg : AllHeld ((s.by held).seen state.objects) given list) :
    Calls exported (key% "take (list<Term>, int) -> list<Term>") [list, .int count] state (ComesBeside world types s held state fun _ objects value => AllHeld objects (given.take count) value) :=
  h.goes fun places stands sees => stands.makes (taken_any (state := state.hiding (s.with places).own) count (hg.seen sees)) fun sees held => held.seen sees
theorem dropped_beside {given : List Term} {list : Value} (count : Nat) {state : State} (h : Beside world types s held state.objects) (hg : AllHeld ((s.by held).seen state.objects) given list) :
    Calls exported (key% "drop (list<Term>, int) -> list<Term>") [list, .int count] state (ComesBeside world types s held state fun _ objects value => AllHeld objects (given.drop count) value) :=
  h.goes fun places stands sees => stands.makes (dropped_any (state := state.hiding (s.with places).own) count (hg.seen sees)) fun sees held => held.seen sees
/-- What leads, applied to the container's own arguments and the rest of these. -/
theorem turned_applies {depth R P : Nat} {fields : List (String × Value)} {bound : List Value} {whole_ list l : Value} {container leading : Term} {given : List Term} {state : State} {post : Post} (easy : post.easy) (h : Beside world types s held state.objects)
    (there : (R, .record "Making" fields) ∈ held) (parameters_is : fields.lookup "parameters" = some (.object P)) (P_there : ((s.by held).seen state.objects)[P]? = some (.list bound))
    (m_is : state.read (turn% "m") = some (.object R)) (container_is : state.read (turn% "container") = some whole_) (leading_is : state.read (turn% "leading") = some l) (given_is : state.read (turn% "given") = some list)
    (hc : Held ((s.by held).seen state.objects) container whole_) (hl : Held ((s.by held).seen state.objects) leading l) (hg : AllHeld ((s.by held).seen state.objects) given list)
    (goes : ∀ types' objects' value, Since world types (s.by held) state.objects types' objects' → Beside world types' s held objects' → Held ((s.by held).seen objects') (leading.applied (container.arguments ++ given.drop bound.length)) value → post (.value value) { state with objects := objects' }) :
    does (checking depth) (turn_statement% 2) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  replace m_is := fun objects => (show (State.mk locals globals objects world').read (turn% "m") = some (.object R) from m_is)
  replace container_is := fun objects => (show (State.mk locals globals objects world').read (turn% "container") = some whole_ from container_is)
  replace leading_is := fun objects => (show (State.mk locals globals objects world').read (turn% "leading") = some l from leading_is)
  replace given_is := fun objects => (show (State.mk locals globals objects world').read (turn% "given") = some list from given_is)
  turning [container_is, leading_is, given_is, m_is]
  onward Beside.goes (state := State.mk _ _ _ _) (by exact h) fun places stands sees => arguments_comes stands (hc.seen sees)
  rintro own _ ⟨types1, objects1, rfl, since1, h1, own_⟩
  have part := fun locals => (part_is (h1.is there) (State.mk locals globals objects1 world') "parameters" rfl).trans parameters_is
  turning [container_is, leading_is, given_is, m_is, part]
  refine (local_list_count (State.mk _ _ objects1 _) (by exact hide_sees (since1.sees P_there (by nofun)) (by nofun)) _).mpr ?_
  turning [container_is, leading_is, given_is, m_is, part]
  onward dropped_beside bound.length (state := State.mk _ _ _ _) (by exact h1) (by exact hg.seen since1.sees)
  rintro rest _ ⟨types2, objects2, rfl, since2, h2, rest_⟩
  turning [container_is, leading_is, given_is, m_is]
  onward Beside.goes (state := State.mk _ _ _ _) (by exact h2) fun places stands sees => joined_comes stands ((own_.seen since2.sees).seen sees) (rest_.seen sees)
  rintro all _ ⟨types3, objects3, rfl, since3, h3, all_⟩
  turning [container_is, leading_is, given_is, m_is]
  have to3 := since1.then (since2.then since3)
  refine (Beside.goes (state := State.mk _ _ _ _) (by exact h3) fun places stands sees => apply_comes stands ((hl.seen to3.sees).seen sees) (all_.seen sees)).passes easy ?_
  rintro value _ ⟨types4, objects4, rfl, since4, h4, value_⟩
  exact goes types4 objects4 value (to3.then since4) h4 value_
rests_on turned_applies
/-- `turned_back`. -/
theorem turned_back_goes (whole : world.Whole) (owned : world.Owned) (depth : Nat) {R : Nat} {fields : List (String × Value)} {parameters list v : Value} {container : Container} {given : List Term} {state : State} (h : Beside world types s held state.objects)
    (there : (R, .record "Making" fields) ∈ held) (checker : fields.lookup "c" = some (.object s.checker)) (parameters_is : fields.lookup "parameters" = some parameters) (parameters_ : Each ((s.by held).seen state.objects) (Binding ((s.by held).seen state.objects)) m.parameters parameters)
    (turned : TurnedHeld ((s.by held).seen state.objects) container v) (container_fits : Fit world [] 0 container.is) (hg : AllHeld ((s.by held).seen state.objects) given list) (fits : ∀ value ∈ given, Fit world types 0 value) :
    Calls (checking depth) (key% "turned_back (Making, Turned, list<Term>) -> Term") [.object R, v, list] state
      (ComesBeside world types s held state fun types' objects value => ∃ made, container.Gives world m.parameters.length given made ∧ Held objects made value ∧ Fit world types' 0 made) := by
  obtain ⟨P, bound, rfl, P_there, P_long, -⟩ := parameters_
  obtain ⟨address, x, rfl, turned_there, hx⟩ := turned
  have m_parameters {types : List Term} {objects : List Object} (h : Beside world types s held objects) (locals : List (String × Value)) : (State.mk locals state.globals objects state.world).part "parameters" (.object R) = some (.object P) := (part_is (h.is there) _ _ rfl).trans parameters_is
  have m_checker {types : List Term} {objects : List Object} (h : Beside world types s held objects) (locals : List (String × Value)) : (State.mk locals state.globals objects state.world).part "c" (.object R) = some (.object s.checker) := (part_is (h.is there) _ _ rfl).trans checker
  refine Calls.right (function := function% "turned_back (Making, Turned, list<Term>) -> Term") (by known) (by known) (by rfl) fun depth _ => block_starts ?_
  refine statement_first ?_
  straight [part_is (hide_sees turned_there (by nofun)), m_parameters h, List.lookup]
  refine (local_list_count _ (by exact hide_sees P_there (by nofun)) _).mpr ?_
  straight []
  rw [P_long]
  onward taken_beside m.parameters.length (state := State.mk _ _ _ _) (by exact h) (by exact hg)
  rintro taken _ ⟨types1, objects1, rfl, since1, h1, taken_⟩
  straight []
  onward Beside.goes (state := State.mk _ _ _ _) (by exact h1) fun places stands sees => beta_comes stands (Fit.all_closed fun value among => since1.fits (fits value (List.mem_of_mem_take among))) ((hx.seen since1.sees).seen sees) (taken_.seen sees)
  rintro whole_ _ ⟨types2, objects2, rfl, since2, h2, whole_is⟩
  have to2 : Since world types (s.by held) state.objects types2 objects2 := since1.then since2
  have whole_fits : Fit world types2 0 (container.is.given_all (given.take m.parameters.length)) := Fit.given_all (container_fits.anywhere _) fun value among => to2.fits (fits value (List.mem_of_mem_take among))
  have apart := whole_fits
  rw [← Term.taken_apart (container.is.given_all (given.take m.parameters.length))] at apart
  obtain ⟨head_fits, own_fit⟩ := Fit.parts apart
  have gives {types3 : List Term} {objects3 : List Object} {leading : Term} (since3 : Since world types2 (s.by held) objects2 types3 objects3) (leading_fits : Fit world types3 0 leading)
      (is : match container.place with | none => leading = (container.is.given_all (given.take m.parameters.length)).head | some place => (container.is.given_all (given.take m.parameters.length)).head.case_of world place = some leading) (types' : List Term) (objects' : List Object) (value : Value)
      (since' : Since world types3 (s.by held) objects3 types' objects') (h' : Beside world types' s held objects') (value_ : Held ((s.by held).seen objects') (leading.applied ((container.is.given_all (given.take m.parameters.length)).arguments ++ given.drop bound.length)) value) :
      ∃ types'' objects'', State.mk state.locals state.globals objects' state.world = State.mk state.locals state.globals objects'' state.world ∧ Since world types (s.by held) state.objects types'' objects'' ∧ Beside world types'' s held objects'' ∧
        ∃ made, container.Gives world m.parameters.length given made ∧ Held ((s.by held).seen objects'') made value ∧ Fit world types'' 0 made := by
    refine ⟨types', objects', rfl, (to2.then since3).then since', h', _, ⟨leading, is, rfl⟩, by rw [P_long] at value_; exact value_, Fit.applied (fun value among => ?_) (since'.fits leading_fits)⟩
    rcases List.mem_append.mp among with among | among
    · exact since'.fits (since3.fits (own_fit value among))
    · exact ((to2.then since3).then since').fits (fits value (List.mem_of_mem_drop among))
  have there2 := to2.sees turned_there (by nofun)
  have heads := fun locals => head_is (container.is.given_all (given.take m.parameters.length)) whole_ (State.mk locals state.globals objects2 state.world) hide_sees whole_is
  rcases at_ : container.place with _ | place
  · rw [at_] at there2 gives
    straight [part_is (hide_sees there2 (by nofun)), List.lookup, ↓(same_ints _ _).calls]
    onward heads _
    rintro leading _ ⟨rfl, leading_⟩
    exact statement_next (turned_applies (Post.onValue_easy (Ending.easy _ _)) h2 there parameters_is (to2.sees P_there (by nofun)) rfl rfl rfl rfl whole_is (by exact leading_) (hg.seen to2.sees) (gives (.here h2.stands) head_fits rfl))
  · rw [at_] at there2 gives
    straight [part_is (hide_sees there2 (by nofun)), List.lookup, ↓(same_ints _ _).calls, show ((place : Int) + 1 = 0) = False from eq_false (by omega), m_checker h2]
    onward heads _
    rintro leading _ ⟨rfl, leading_⟩
    straight [m_checker h2, part_is (hide_sees there2 (by nofun)), List.lookup]
    onward case_constant_any whole owned _ (state := State.mk _ _ _ _) (by exact h2) (by exact leading_) head_fits
    rintro case _ ⟨types3, objects3, rfl, since3, h3, made, is, made_, made_fits⟩
    exact statement_next (turned_applies (Post.onValue_easy (Ending.easy _ _)) h3 there parameters_is ((to2.then since3).sees P_there (by nofun)) rfl rfl rfl rfl (whole_is.seen since3.sees) (by exact made_) (hg.seen (to2.then since3).sees) (gives since3 made_fits is))
rests_on turned_back_goes
end Language.Kernel
