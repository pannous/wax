/- What the check of an equality lets through: the type the constant names is alone in its block, of one level parameter and two parameters, and its one case makes a value equal to itself: `equality_checked`. -/
import equality_shape
import projecting
import given_types
import declaring
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {environment : Value} {roll : List (Nat × Object)} {seen : List Object}

theorem last_there {objects : List Object} {object : Object} {place : Nat} (is : place = objects.length) : (objects ++ [object])[place]? = some object := by rw [is]; exact List.getElem?_concat_length
list_news case_types case_list "WrittenCase" term_list "Term"

/-- The block has one type, of this many levels and parameters, whose cases make values of these types. -/
theorem block_shaped_told {block : Block} {facts header cases : Value} {relates : Term} {makes : List Term} {levels parameters : Int} (state : State) (told : Blocks state.objects block facts) (hx : Held state.objects relates header) (hy : AllHeld state.objects makes cases) :
    Calls exported (key% "block_shaped (InductiveFacts, int, int, Term, list<Term>) -> bool") [facts, .int levels, .int parameters, header, cases] state
      (Right fun value after => ∃ more, after = { state with objects := state.objects ++ more } ∧ ∃ truth, value = .truth truth ∧ (truth = true → block.levels.length = levels ∧ block.parameters = parameters ∧ ∃ family, block.families = [family] ∧ family.cases.map (·.type) = makes)) := by
  obtain ⟨locals, globals, objects, output⟩ := state
  obtain ⟨address, fields, written, _, _, constants, indices, counts, ids, rfl, there, block_is, block_there, ⟨l, rfl, names⟩, ⟨f, items, rfl, families, long, each⟩, -⟩ := told
  have facts_part := fun name locals => part_is there (State.mk locals globals objects output) name rfl
  have block_part := fun name locals => part_is block_there (State.mk locals globals objects output) name rfl
  have types_count := fun locals post => family_list_count (State.mk locals globals objects output) families post
  have levels_count := fun locals post => text_list_count (State.mk locals globals objects output) names post
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [facts_part, block_part, List.lookup, block_is]
  onward family_list_item 1 (State.mk _ _ _ _) (by exact families)
  rintro one _ ⟨rfl, among, is⟩
  have is := is (by omega)
  simp only [show ((1 : Int) - 1).toNat = 0 by omega] at is
  obtain ⟨family, first⟩ : ∃ family, block.families[0]? = some family := ⟨_, List.getElem?_eq_getElem (by rw [← long]; exact (List.getElem?_eq_some_iff.mp is).1)⟩
  obtain ⟨_, same, a, name, x, _, rfl, one_there, ⟨own_type, hx'⟩, c, cases_, rfl, cases_there, cases_long, cases_each⟩ := each 0 family first
  cases is.symm.trans same
  have one_part := fun name locals => part_is one_there (State.mk locals globals objects output) name rfl
  straight [facts_part, block_part, one_part, List.lookup, ↓types_count, ↓levels_count, ↓(same_ints _ _).calls]
  intro one_type one_level two
  refine (same_is _ _ _ _ (State.mk _ _ _ _) (by exact hx') (by exact hx)).new ?_
  rintro _ more ⟨truth, rfl, -, -⟩
  cases truth
  · straight []
  straight [one_part, part_is (kept more one_there), List.lookup]
  onward case_types (own := fun _ => false) (state := State.mk _ _ _ _) (by nofun) (fun place objects value => ∀ case, family.cases[place]? = some case → Held objects case.type value) (fun sees is case at_ => (is case at_).seen sees) (by exact kept more cases_there) (by
    intro place item is now own' _ _ _ sees
    rw [hide_none] at sees
    obtain ⟨case, case_is⟩ : ∃ case, family.cases[place]? = some case := ⟨_, List.getElem?_eq_getElem (by rw [← cases_long]; exact (List.getElem?_eq_some_iff.mp is).1)⟩
    obtain ⟨_, same, c_at, c_name, c_type, rfl, case_there, held⟩ := cases_each place case case_is
    cases is.symm.trans same
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is (hide_sees (sees (kept more case_there) (by nofun)) (by nofun)), List.lookup]
    intro other at_
    cases case_is.symm.trans at_
    exact held.seen (Sees.then (Sees.more more) sees))
  rintro _ _ ⟨more', rfl, made⟩
  rw [hide_none] at made
  obtain ⟨out, results, rfl, out_there, count, told⟩ := made
  have lefts : AllHeld (objects ++ more ++ more') (family.cases.map (·.type)) (.object out) := by
    refine ⟨out, results, rfl, out_there, by rw [count, cases_long, List.length_map], fun place term at_ => ?_⟩
    obtain ⟨case, case_is, rfl⟩ := by simpa using at_
    have low : place < results.length := by rw [count, cases_long]; exact (List.getElem?_eq_some_iff.mp case_is).1
    exact ⟨_, List.getElem?_eq_getElem low, told place _ (List.getElem?_eq_getElem low) case case_is⟩
  straight []
  refine (pairwise_same (State.mk _ _ _ _) (by exact lefts) (by exact (hy.later more).later more')).new ?_
  rintro _ more'' ⟨truth, rfl, alike, -⟩
  straight []
  refine ⟨⟨_, by simp only [List.append_assoc]; rfl⟩, fun yes => ⟨by omega, by omega, ?_⟩⟩
  refine ⟨family, ?_, alike yes⟩
  match all : block.families, first, (show block.families.length = 1 by omega) with
  | [_], rfl, _ => rfl
rests_on block_shaped_told

/-- A declaration found is the world's, a type's with its block. -/
theorem declaration_of_founds (depth : Nat) {x : Value} {id : Int} {levels : List Level} (state : State) (shows : Shows roll seen state.objects) (h : Tells world roll seen environment) (hx : Held seen (.constant id levels) x) :
    Calls (checking depth) (key% "declaration_of (Environment, Term) -> Declaration") [environment, x] state (Right fun value after => after = state ∧ Founds world seen id value ∧ ∃ declared, world.declared id = some declared ∧ Declares seen declared value) := by
  obtain ⟨shape, ⟨name, list, rfl, listed⟩, reads⟩ := hx.sight shows.sees
  refine Calls.right (function := function% "declaration_of (Environment, Term) -> Declaration") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [reads]
  onward declared_at_founds depth id _ (by exact shows) h
  rintro _ _ ⟨rfl, rfl | ⟨declared, known, says, founds⟩⟩
  · straight [↓declaration_absent.calls]
    exact ⟨refused_never (by rfl), by easily⟩
  · have founds' := founds
    obtain ⟨address, name', levels', type, kind, rfl, rest⟩ := founds
    straight [↓(declaration_there _).calls]
    exact ⟨founds', declared, known, says⟩
rests_on declaration_of_founds
theorem inductive_held {key : String} {kind : Value} {held : List (String × Value)} (is : (Pattern.case (case% "Inductive") [.name key]).held kind = some held) : ∃ facts, kind = .case (case% "Inductive") [facts] ∧ held = [(key, facts)] := by
  cases kind with
  | case word parts =>
    rw [held_case] at is
    split at is
    · rcases parts with _ | ⟨one, _ | ⟨two, rest⟩⟩ <;> simp_all [Pattern.allHeld, Pattern.held]
    · cases is
  | _ => simp [Pattern.held] at is
/-- The block of the type a constant names. -/
theorem block_of_founds (depth : Nat) {x : Value} {id : Int} {levels : List Level} {rule : String} (state : State) (shows : Shows roll seen state.objects) (h : Tells world roll seen environment) (hx : Held seen (.constant id levels) x) :
    Calls (checking depth) (key% "block_of (Environment, Term, text) -> InductiveFacts") [environment, x, .text rule] state (Right fun value after => after = state ∧ ∃ block, world.block id = some block ∧ Blocks seen block value) := by
  obtain ⟨shape, ⟨name, list, rfl, listed⟩, reads⟩ := hx.sight shows.sees
  refine Calls.right (function := function% "block_of (Environment, Term, text) -> InductiveFacts") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward declaration_of_founds depth _ (by exact shows) h hx
  rintro _ _ ⟨rfl, ⟨address, name', levels', type, kind, rfl, there, block, -⟩, -⟩
  straight [part_is (shows.sees there (by nofun)), List.lookup]
  constructor
  · intro held is
    obtain ⟨facts, rfl, rfl⟩ := inductive_held is
    straight []
    exact block facts rfl
  · intro other
    exact ⟨refused_never (by rfl), by easily⟩
rests_on block_of_founds
/-- The type the constant names is an equality. -/
theorem equality_checked_told (depth : Nat) {x prop : Value} {id : Int} {levels : List Level} {rule : String} (state : State) (shows : Shows roll seen state.objects) (h : Tells world roll seen environment) (hx : Held seen (.constant id levels) x)
    (is : state.globals.lookup (shared% "PROP () -> Term" ∈ "PROP () -> Term") = some prop) (hp : Held state.objects (.sort .zero) prop) :
    Calls (checking depth) (key% "equality_checked (Environment, Term, text) -> ø") [environment, x, .text rule] state (Right fun _ after => ∃ more, after = { state with objects := state.objects ++ more } ∧ ∃ block, world.block id = some block ∧ block.Equates id) := by
  obtain ⟨locals, globals, objects, output⟩ := state
  refine Calls.right (function := function% "equality_checked (Environment, Term, text) -> ø") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward block_of_founds depth _ (by exact shows) h hx
  rintro facts _ ⟨rfl, block, known, blocks⟩
  have blocks := blocks.seen shows.sees
  have told := blocks
  obtain ⟨address, fields, written, _, _, constants, indices, counts, ids, rfl, there, block_is, block_there, ⟨l, rfl, names⟩, -⟩ := told
  have facts_part := fun name locals => part_is there (State.mk locals globals objects output) name rfl
  have block_part := fun name locals => part_is block_there (State.mk locals globals objects output) name rfl
  have levels_count := fun locals post => text_list_count (State.mk locals globals objects output) names post
  straight [facts_part, block_part, List.lookup, block_is, ↓levels_count, ↓(differ _ _).calls]
  refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun one_level => ?_⟩
  obtain ⟨u, level_is⟩ : ∃ u, block.levels = [u] := List.length_eq_one_iff.mp (by omega)
  onward text_list_item 1 (State.mk _ _ _ _) (by exact names)
  rintro level _ ⟨rfl, -, at_⟩
  have at_ := at_ (by omega)
  obtain rfl : Value.text u = level := by simpa [level_is] using at_
  straight []
  refine (relating_told (.parameter u) (state := State.mk _ _ _ _) (by exact is) (by exact hp)).new fun header more1 hh => ?_
  straight []
  refine (at_levels_told (levels := [.parameter u]) (state := State.mk _ _ _ _) (by exact ((hx.seen shows.sees).later more1).later _) (by exact ⟨_, rfl, last_there (by simp only [List.length_append])⟩)).new fun constant more2 hc => ?_
  straight []
  refine (reflexive_told (.parameter u) (state := State.mk _ _ _ _) (by exact hc)).new fun reflexive more3 hr => ?_
  straight []
  have grown : ∀ {object : Object} {address : Nat}, objects[address]? = some object → (objects ++ more1 ++ [Object.list [(Level.parameter u).held]] ++ more2 ++ more3 ++ [Object.list [reflexive]])[address]? = some object := fun there => kept _ (kept _ (kept _ (kept _ (kept _ there))))
  onward block_shaped_told (State.mk _ _ _ _) (by exact blocks.seen fun there _ => grown there) (by exact (((hh.later _).later _).later _).later _) (by exact AllHeld.one (last_there (by simp only [List.length_append, List.length_singleton])) (hr.later _))
  rintro _ _ ⟨more4, rfl, truth, rfl, shaped⟩
  straight [↓(inverted _).calls]
  refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun yes => ⟨⟨_, by simp only [List.append_assoc]; rfl⟩, block, known, ?_⟩⟩
  obtain ⟨-, two, family, one_family, cases_⟩ := shaped yes
  obtain ⟨case, one_case, is⟩ : ∃ case, family.cases = [case] ∧ case.type = _ := by simpa [List.map_eq_singleton_iff] using cases_
  exact ⟨u, family, case, level_is, by omega, one_family, one_case, is⟩
rests_on equality_checked_told
end Language.Kernel
