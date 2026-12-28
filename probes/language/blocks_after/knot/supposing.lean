/- The variables that stand for a block's types, its cases read over them, and each case typed: the middle of `inductive_checked`. -/
import readied
import varied
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {written block : WrittenBlock} {w k : Value} {state : State} {post : Post} {T : Nat} {keys : List Int} {items : List Value}

/-- A list that holds a variable for each type of a block, made since some types were known. -/
structure StandIns (before types : List Term) (block : WrittenBlock) (keys : List Int) (items : List Value) (objects : List Object) : Prop where
  long : items.length = keys.length
  count : keys.length = block.types.length
  each : ∀ (place : Nat) key, keys[place]? = some key → ∃ item, items[place]? = some item ∧ Varies objects key item
  stood : Supplied before block keys types
theorem StandIns.later {before : List Term} {objects others : List Object} (h : StandIns before types block keys items objects) (more : Later (typedBy types) (typedBy types')) (sees : Sees objects others) : StandIns before types' block keys items others :=
  ⟨h.long, h.count, fun place key at_ => let ⟨item, is, varies⟩ := h.each place key at_; ⟨item, is, varies.seen sees⟩, h.stood.later more⟩

theorem types_supposed (easy : post.easy) (h : Beside world types s [] state.objects) (c_is : state.read (judging% "c") = some (.object s.checker)) (w_is : state.read (judging% "written") = some w) (writes : Writes ((s.by []).seen state.objects) written w) (all : ∀ type ∈ written.types, Fit world types 0 type.type)
    (goes : ∀ types' objects' T keys items, Since world types (s.by []) state.objects types' objects' → Beside world types' s [(T, .list items)] objects' → Sees ((s.by []).seen state.objects) ((s.by [(T, .list items)]).seen objects') → StandIns types types' written keys items ((s.by [(T, .list items)]).seen objects') →
      post (.value (.object T)) (({ state with objects := objects' } : State).write (judging% "types") (.object T))) : does (checking depth) (judging_statement% 3) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  obtain ⟨address, levels, list, rfl, there, families⟩ := writes
  turning [c_is, w_is, part_is (hide_sees there (by nofun)), List.lookup]
  onward variables_supposed (state := State.mk _ _ _ _) (by exact h) (by exact families) all
  rintro _ _ ⟨types1, objects1, T, items, rfl, rfl, since1, h1, count, ⟨keys, long, each, stood⟩, sees⟩
  turning []
  exact goes types1 objects1 T keys items since1 h1 sees ⟨long, by omega, each, stood⟩
rests_on types_supposed

/-- The block with its cases over these variables. -/
def WrittenBlock.over (block : WrittenBlock) (keys : List Int) : WrittenBlock := block.turned (block.given · (keys.map .free))
theorem block_given (easy : post.easy) {before : List Term} (h : Beside world types s [(T, .list items)] state.objects) (w_is : state.read (judging% "written") = some w) (types_is : state.read (judging% "types") = some (.object T)) (writes : Writes ((s.by [(T, .list items)]).seen state.objects) written w)
    (supposed : StandIns before types written keys items ((s.by [(T, .list items)]).seen state.objects))
    (goes : ∀ types' objects' value, Since world types (s.by [(T, .list items)]) state.objects types' objects' → Beside world types' s [(T, .list items)] objects' → Writes ((s.by [(T, .list items)]).seen objects') (written.over keys) value → (∀ levels, Levelled ((s.by [(T, .list items)]).seen state.objects) levels w → Levelled ((s.by [(T, .list items)]).seen objects') levels value) →
      post (.value value) (({ state with objects := objects' } : State).write (judging% "block") value)) : does (checking depth) (judging_statement% 4) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  turning [w_is, types_is]
  onward (types_given_goes (given := keys.map .free) (state := State.mk _ _ _ _) (by exact h) (by exact writes) (by exact variables_fill supposed.long supposed.each) (by simpa using supposed.count))
  rintro value _ ⟨types1, objects1, rfl, since1, h1, is, levelled⟩
  turning []
  exact goes types1 objects1 value since1 h1 is levelled
rests_on block_given

/-- What the variables hold from there on. -/
def Remains (c written constants types block : Value) (now : State) : Prop := Carries c written constants now ∧ now.read (judging% "types") = some types ∧ now.read (judging% "block") = some block
/-- A case that is a type. -/
def Typing (world : World) (names : List String) (types : List Term) (case : Term) : Prop := (∃ level, Ranks world (typedBy types) case level) ∧ Fit world types 0 case ∧ case.Owns names
theorem Typing.later {names : List String} {case : Term} {other : Site} {objects after : List Object} (h : Typing world names types case) (since : Since world types other objects types' after) : Typing world names types' case := let ⟨⟨level, ranks⟩, fits, owns⟩ := h; ⟨⟨level, ranks.later since.extends⟩, since.fits fits, owns⟩
macro "holding " is:term : tactic => `(tactic| exact ⟨⟨by carried ($is).1.1, by carried ($is).1.2.1, by carried ($is).1.2.2⟩, by carried ($is).2.1, by carried ($is).2.2⟩)
theorem cases_typed (whole : world.Whole) (depth : Nat) (easy : post.easy) {held : List (Nat × Object)} {t v : Value} (h : Beside world types s held state.objects) (shares : state.globals = s.shared) (holds : Remains (.object s.checker) w k t v state)
    (writes : Writes ((s.by held).seen state.objects) block v) (known : ∀ type ∈ block.types, ∀ case ∈ type.cases, case.Known types)
    (goes : ∀ locals types' objects', Since world types (s.by held) state.objects types' objects' → Beside world types' s held objects' → (∀ type ∈ block.types, ∀ case ∈ type.cases, Typing world s.names types' case) → Remains (.object s.checker) w k t v ⟨locals, state.globals, objects', state.world⟩ →
      post (.value .nothing) ⟨locals, state.globals, objects', state.world⟩) : does (checking depth) (judging_statement% 5) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  obtain ⟨⟨c_is, w_is, k_is⟩, types_is, block_is⟩ := holds
  obtain ⟨address, levels, _, rfl, there, list, items, rfl, listed, long, each⟩ := writes
  have walks (value : Value) : Gives exported (key% "walked (list<BlockType>) -> list<BlockType>") [value] value := by word_does []
  have walks' (value : Value) : Gives exported (key% "walked (list<WrittenCase>) -> list<WrittenCase>") [value] value := by word_does []
  turning [block_is, part_is (hide_sees there (by nofun)), List.lookup, ↓(walks _).calls]
  refine (family_list_count _ (by exact hide_sees listed (by nofun)) _).mpr ?_
  refine ⟨_, rfl, Meets.times (fun done now => ∃ types' objects', Since world types (s.by held) objects types' objects' ∧ Beside world types' s held objects' ∧ now.objects = objects' ∧ now.globals = globals ∧ now.world = world' ∧ now.read (judging% "held·" 3) = some (.object list) ∧
      Remains (.object s.checker) w k t (.object address) now ∧ ∀ (place : Nat) type, place < done → block.types[place]? = some type → ∀ case ∈ type.cases, Typing world s.names types' case) _ rfl ?_
      ⟨types, _, .here h.stands, h, rfl, rfl, rfl, by carried rfl, by holding (And.intro (And.intro c_is (And.intro w_is k_is)) (And.intro types_is block_is)), by omega⟩ ?_⟩
  · rintro done ⟨locals1, globals, objects1, world'⟩ within ⟨types1, _, since1, h1, rfl, rfl, rfl, held_is, ⟨⟨c_is, w_is, k_is⟩, types_is, block_is⟩, before⟩
    turning [held_is]
    onward family_list_item _ _ (by exact hide_sees (since1.sees listed (by nofun)) (by nofun))
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega] at item_at
    have few : done < block.types.length := by omega
    have type_is := List.getElem?_eq_getElem few
    generalize block.types[done] = type at type_is
    obtain ⟨other, at_other, family, name, x, _, rfl, there', hx, cases_, case_items, rfl, cases_there, count, case_each⟩ := each done type type_is
    cases item_at.symm.trans at_other
    turning [read_made, write_made, part_is (hide_sees (since1.sees there' (by nofun)) (by nofun)), List.lookup, ↓(walks' _).calls]
    refine (case_list_count _ (by exact hide_sees (since1.sees cases_there (by nofun)) (by nofun)) _).mpr ?_
    refine ⟨_, rfl, Meets.times (fun inner now => ∃ types2 objects2, Since world types1 (s.by held) objects1 types2 objects2 ∧ Beside world types2 s held objects2 ∧ now.objects = objects2 ∧ now.globals = globals ∧ now.world = world' ∧ now.read (judging% "held·" 3) = some (.object list) ∧ now.read (judging% "held·" 4) = some (.object cases_) ∧
        now.read (judging% "at·" 3) = some (.int (done + 1)) ∧ now.read (limitOf (judging% "at·" 3)) = State.read ⟨locals1, globals, objects, world'⟩ (limitOf (judging% "at·" 3)) ∧ Remains (.object s.checker) w k t (.object address) now ∧
        ∀ (place : Nat) case, place < inner → type.cases[place]? = some case → Typing world s.names types2 case) _ rfl ?_
        ⟨types1, _, .here h1.stands, h1, rfl, rfl, rfl, by carried held_is, by carried rfl, by carried rfl, by carried rfl, by holding (And.intro (And.intro c_is (And.intro w_is k_is)) (And.intro types_is block_is)), by omega⟩ ?_⟩
    · rintro inner ⟨locals2, globals, objects2, world'⟩ within' ⟨types2, _, since2, h2, rfl, rfl, rfl, held_is, cases_is, at_is, limit_is, ⟨⟨c_is, w_is, k_is⟩, types_is, block_is⟩, before'⟩
      have since := since1.then since2
      turning [read_made, write_made, cases_is]
      onward case_list_item _ _ (by exact hide_sees (since.sees cases_there (by nofun)) (by nofun))
      rintro item _ ⟨rfl, -, case_at⟩
      have case_at := case_at (by omega)
      rw [show ((inner : Int) + 1 - 1).toNat = inner by omega] at case_at
      have few : inner < type.cases.length := by omega
      have case_is := List.getElem?_eq_getElem few
      generalize type.cases[inner] = case at case_is
      obtain ⟨other, at_other, case_address, case_name, y, rfl, case_there, hy⟩ := case_each inner case case_is
      cases case_at.symm.trans at_other
      turning [read_made, write_made, c_is, part_is (hide_sees (since.sees case_there (by nofun)) (by nofun)), List.lookup]
      onward Beside.level_known whole depth (state := State.mk _ _ _ _) (by exact h2) (by exact shares) (by exact hy.seen since.sees) ((known type (List.mem_of_getElem? type_is) case (List.mem_of_getElem? case_is)).later since)
      rintro _ _ ⟨types3, objects3, rfl, since3, h3, level, rfl, ranks, fits, owns⟩
      turning []
      refine ⟨⟨types3, _, since2.then since3, h3, rfl, by carried held_is, by carried cases_is, by carried at_is, by carried limit_is, by holding (And.intro (And.intro c_is (And.intro w_is k_is)) (And.intro types_is block_is)), fun place other low is => ?_⟩, by carried rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp low with low | rfl
      · exact (before' place other low is).later since3
      · cases case_is.symm.trans is; exact ⟨⟨level, ranks⟩, fits, owns⟩
    · rintro ⟨locals2, _, _, _⟩ ⟨types2, objects2, since2, h2, rfl, rfl, rfl, held_is, cases_is, at_is, limit_is, holds, typing⟩
      turning []
      refine ⟨⟨types2, _, since1.then since2, h2, rfl, by carried held_is, holds, fun place other low is case among => ?_⟩, by carried at_is, by carried limit_is⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp low with low | rfl
      · exact (before place other low is case among).later since2
      · cases type_is.symm.trans is
        obtain ⟨at_, is⟩ := List.getElem?_of_mem among
        exact typing at_ case (by have := (List.getElem?_eq_some_iff.mp is).1; omega) is
  · rintro ⟨locals1, _, _, _⟩ ⟨types1, objects1, since1, h1, rfl, rfl, rfl, held_is, holds, all⟩
    turning []
    exact goes locals1 types1 _ since1 h1 (fun type among => let ⟨place, is⟩ := List.getElem?_of_mem among; all place type (by have := (List.getElem?_eq_some_iff.mp is).1; omega) is) holds
rests_on cases_typed
end Language.Kernel
