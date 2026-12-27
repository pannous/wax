/- The motives and the cases of all types of a block: `making`'s two maps over the places of its types. -/
import standing_cases
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)} {m : Making} {block : WrittenBlock} {counts : List Nat} {anywhere : Bool} {found : List (List CaseFound)} {r : Nat} {fields : List (String × Value)}

list_maps motives_made int_list "int" local_list "Local"
list_words minor_list "CaseMade"
list_words minors_list "list<CaseMade>"
list_maps minor_made int_list "int" minor_list "CaseMade" followed
list_maps minors_made int_list "int" minors_list "list<CaseMade>" followed

theorem ints_at {count place : Nat} {item : Value} (is : (ints 1 count)[place]? = some item) : place < count ∧ item = .int (1 + place) := by
  have low : place < count := by have := (List.getElem?_eq_some_iff.mp is).1; simpa [ints] using this
  refine ⟨low, ?_⟩
  obtain ⟨_, is⟩ := List.getElem?_eq_some_iff.mp is
  rw [← is]; simp [ints]
/-- A chain from a time on is one from any time before. -/
theorem Chained.sooner {β : Type} {steps : Nat → List Term → List Term → β → Prop} {first before now : List Term} {made : List β} (h : Chained before steps made now) (more : Later (typedBy first) (typedBy before)) : Chained first steps made now := by
  induction h with
  | none grown => exact .none fun is => grown (more is)
  | next _ step grown chain => exact .next chain step grown
/-- The motive of the type at a place is made. -/
def MotiveAt (world : World) (m : Making) (block : WrittenBlock) (counts : List Nat) (level : Level) (place : Nat) (before after : List Term) (motive : Int × Term) : Prop := Later (typedBy before) (typedBy after) ∧ MotiveMade world before m block counts level place after motive
/-- One motive for each type. -/
theorem all_motives_goes {list count : Nat} {state : State} (h : Beside world types s held state.objects) (r_in : (r, .record "Making" fields) ∈ held) (shares : Shares world types s m block counts anywhere ((s.by held).seen state.objects) fields)
    (listed : ((s.by held).seen state.objects)[list]? = some (.list (ints 1 count))) :
    Calls exported (key% "map (list<int>, (int) -> Local) -> list<Local>") [.object list, .function (key% "λ (fn λ<Making>, int) -> Local" ∈ "making (Environment, InductiveFacts) -> Making") [(variable% "m" ∈ "making (Environment, InductiveFacts) -> Making", .object r)]] state
      (ComesBeside world types s held state fun types' objects value => ∃ motives, Chained types (MotiveAt world m block counts (motive_level anywhere)) motives types' ∧ motives.length = count ∧ Each objects (Binding objects) motives value) := by
  refine Calls.beside_so (motives_made (depth := 0) (Chains types (MotiveAt world m block counts (motive_level anywhere)) Binding) (Chains.lasts (holds := Binding) fun sees is => is.seen sees) (state := state) (by exact h) (by exact listed) Chains.begins ?_) ?_
  · rintro out results item types1 ⟨locals, _, _, _⟩ at_ h1 rfl rfl ⟨more, rfl⟩ sees told
    obtain ⟨-, rfl⟩ := ints_at at_
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    ending motive_made_goes (state := State.mk _ _ _ _) (by exact h1) (by exact List.mem_cons_of_mem _ r_in) (by exact shares.seen sees (Fit.later more))
    rintro value _ ⟨types2, objects2, rfl, since2, h2, motive, made, bound⟩
    exact ⟨types2, objects2, rfl, since2, h2, Chains.next (holds := Binding) (fun sees is => is.seen sees) told since2.sees ⟨since2.extends, made⟩ bound⟩
  · rintro types1 objects1 value _ _ ⟨out, results, rfl, there1, long1, told⟩
    obtain ⟨made, chain, long2, held_⟩ := told.made there1
    exact ⟨made, chain, by simp [ints] at long1; omega, held_⟩
rests_on all_motives_goes

/-- What is asked for at the case at a place is made. -/
def MinorAt (world : World) (m : Making) (block : WrittenBlock) (found : List (List CaseFound)) (place at_ : Nat) (before after : List Term) (made : Term × Minor) : Prop := Later (typedBy before) (typedBy after) ∧ MinorMade world m block found place at_ before after made
/-- And at each case of the type at a place. -/
def MinorsAt (world : World) (m : Making) (block : WrittenBlock) (found : List (List CaseFound)) (place : Nat) (before after : List Term) (made : List (Term × Minor)) : Prop :=
  Later (typedBy before) (typedBy after) ∧ Chained before (MinorAt world m block found place) made after ∧ ∃ type, block.types[place]? = some type ∧ made.length = type.cases.length
/-- The cases of one type. -/
theorem type_minors_goes {depth : Nat} (less : Below world depth) {place list count : Nat} {state : State} (h : Beside world types s held state.objects) (globals : state.globals = s.shared) (r_in : (r, .record "Making" fields) ∈ held)
    (shares : Shares world types s m block counts anywhere ((s.by held).seen state.objects) fields) (cased : SharesCases world types m block found ((s.by held).seen state.objects) fields) (listed : ((s.by held).seen state.objects)[list]? = some (.list (ints 1 count))) :
    Calls (checking depth) (key% "map (list<int>, (int) -> CaseMade) -> list<CaseMade>") [.object list, .function (key% "λ (fn λ<Making, int>, int) -> CaseMade" ∈ "λ (fn λ<InductiveBlock, Making>, int) -> list<CaseMade>") [(variable% "m" ∈ "making (Environment, InductiveFacts) -> Making", .object r), (variable% "at" ∈ "λ (fn λ<InductiveBlock, Making>, int) -> list<CaseMade>", .int (1 + place))]] state
      (ComesBeside world types s held state fun types' objects value => ∃ made, Chained types (MinorAt world m block found place) made types' ∧ made.length = count ∧ Each objects (MinorHeld objects) made value) := by
  refine Calls.beside_so (minor_made (depth := depth) (Chains types (MinorAt world m block found place) MinorHeld) (Chains.lasts (holds := MinorHeld) MinorHeld.seen) (state := state) (by exact h) (by exact listed) Chains.begins ?_) ?_
  · rintro less' low out results item types1 ⟨locals, _, _, _⟩ at_ h1 rfl rfl ⟨more, rfl⟩ sees told
    obtain ⟨-, rfl⟩ := ints_at at_
    refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
    straight []
    ending case_made_goes (less.under (by omega)) (state := State.mk _ _ _ _) (by exact h1) (by exact globals) (by exact List.mem_cons_of_mem _ r_in) (by exact shares.seen sees (Fit.later more)) (by exact cased.seen sees (Fit.later more))
    rintro value _ ⟨types2, objects2, rfl, since2, h2, one, made, is_⟩
    exact ⟨types2, objects2, rfl, since2, h2, Chains.next (holds := MinorHeld) MinorHeld.seen told since2.sees ⟨since2.extends, made⟩ is_⟩
  · rintro types1 objects1 value _ _ ⟨out, results, rfl, there1, long1, told⟩
    obtain ⟨made, chain, long2, held_⟩ := told.made there1
    exact ⟨made, chain, by simp [ints] at long1; omega, held_⟩
rests_on type_minors_goes
/-- The cases of every type. -/
theorem all_minors_goes {depth : Nat} (less : Below world depth) {list : Nat} {b : Value} {state : State} (h : Beside world types s held state.objects) (globals : state.globals = s.shared) (r_in : (r, .record "Making" fields) ∈ held)
    (shares : Shares world types s m block counts anywhere ((s.by held).seen state.objects) fields) (cased : SharesCases world types m block found ((s.by held).seen state.objects) fields) (writes : Writes ((s.by held).seen state.objects) block b)
    (listed : ((s.by held).seen state.objects)[list]? = some (.list (ints 1 block.types.length))) :
    Calls (checking depth) (key% "map (list<int>, (int) -> list<CaseMade>) -> list<list<CaseMade>>") [.object list, .function (key% "λ (fn λ<InductiveBlock, Making>, int) -> list<CaseMade>" ∈ "making (Environment, InductiveFacts) -> Making") [(variable% "block" ∈ "making (Environment, InductiveFacts) -> Making", b), (variable% "m" ∈ "making (Environment, InductiveFacts) -> Making", .object r)]] state
      (ComesBeside world types s held state fun types' objects value => ∃ made, Chained types (MinorsAt world m block found) made types' ∧ made.length = block.types.length ∧ Each objects (Each objects (MinorHeld objects)) made value) := by
  obtain ⟨b, levels, _, rfl, b_there, l, items, rfl, l_there, long, each⟩ := writes
  refine Calls.beside_so (minors_made (depth := depth) (Chains types (MinorsAt world m block found) fun objects => Each objects (MinorHeld objects)) (Chains.lasts (holds := fun objects => Each objects (MinorHeld objects)) fun sees is => is.seen sees fun _ _ => MinorHeld.seen sees) (state := state) (by exact h) (by exact listed) Chains.begins ?_) ?_
  · rintro less' low out results item types1 ⟨locals, _, _, _⟩ at_ h1 rfl rfl ⟨more, rfl⟩ sees told
    obtain ⟨within, rfl⟩ := ints_at at_
    refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
    straight [part_is (hide_sees (sees b_there (by nofun)) (by nofun)), List.lookup]
    onward written_family_list_item _ (State.mk _ _ _ _) (by exact hide_sees (sees l_there (by nofun)) (by nofun))
    rintro item _ ⟨rfl, is⟩
    obtain ⟨type, type_is, address, _, x, _, rfl, there, hx, a, as, rfl, a_there, a_long, a_each⟩ := Each.standing_at long each is
    straight [part_is (hide_sees (sees there (by nofun)) (by nofun)), List.lookup]
    refine (written_list_count _ (by exact hide_sees (sees a_there (by nofun)) (by nofun)) _).mpr ?_
    straight []
    refine (range_makes _ _ _ _).mpr ?_
    straight []
    onward places_listed h1 as.length _ _ _
    rintro _ _ ⟨types2, objects2, P, rfl, since2, h2, rfl, places_there⟩
    straight []
    ending type_minors_goes (less.under (by omega)) (state := State.mk _ _ _ _) (by exact h2) (by exact globals) (by exact List.mem_cons_of_mem _ r_in) (by exact (shares.seen sees (Fit.later more)).seen since2.sees since2.fits) (by exact (cased.seen sees (Fit.later more)).seen since2.sees since2.fits) (by exact places_there)
    rintro value _ ⟨types3, objects3, rfl, since3, h3, made, chain, count, is_⟩
    have chain : Chained (types ++ more) (MinorAt world m block found results.length) made types3 := chain.sooner since2.extends
    exact ⟨types3, objects3, rfl, since2.then since3, h3, Chains.next (holds := fun objects => Each objects (MinorHeld objects)) (fun sees is => is.seen sees fun _ _ => MinorHeld.seen sees) told (Sees.then since2.sees since3.sees)
      ⟨(since2.then since3).extends, chain, type, type_is, by omega⟩ is_⟩
  · rintro types1 objects1 value _ _ ⟨out, results, rfl, there1, long1, told⟩
    obtain ⟨made, chain, long2, held_⟩ := told.made there1
    exact ⟨made, chain, by simp [ints] at long1; omega, held_⟩
rests_on all_minors_goes
end Language.Kernel
