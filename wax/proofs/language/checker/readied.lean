/- Before a block's cases are read: each header is a closed type and each case is closed, the kernel's first loop of `inductive_checked`. -/
import statements
import granting
import declaring
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site}

/-- A variable of `inductive_checked`. -/
macro "judging% " name:str place:(num)? : term => match place with
  | some place => `(variable% $name $place ∈ "inductive_checked (Environment, InductiveBlock, list<Term>) -> InductiveFacts")
  | none => `(variable% $name ∈ "inductive_checked (Environment, InductiveBlock, list<Term>) -> InductiveFacts")
/-- A statement of it. -/
macro "judging_statement% " places:num+ : term => `(statement% $places* ∈ "inductive_checked (Environment, InductiveBlock, list<Term>) -> InductiveFacts")
/-- A type as it is written before its block is let in: its header a closed type, its cases closed. -/
def Sealed (world : World) (names : List String) (types : List Term) (type : WrittenType) : Prop :=
  type.type.loose = 0 ∧ type.type.holdsFree = false ∧ (∃ level, Ranks world (typedBy types) type.type level) ∧ Fit world types 0 type.type ∧ type.type.Owns names ∧ ∀ case ∈ type.cases, case.loose = 0 ∧ case.holdsFree = false
theorem Sealed.later {names : List String} {type : WrittenType} {other : Site} {objects after : List Object} (h : Sealed world names types type) (since : Since world types other objects types' after) : Sealed world names types' type :=
  let ⟨whole, closed, ⟨level, ranks⟩, fits, owns, cases_⟩ := h; ⟨whole, closed, ⟨level, ranks.later since.extends⟩, since.fits fits, owns, cases_⟩
/-- What names no variable is known whatever the types. -/
theorem Term.Known.any {term : Term} (h : term.Known []) : term.Known types := fun id among => by
  obtain ⟨type, is⟩ := h id among; exact ⟨type, typedBy_later [] types is⟩
/-- What the variables hold all through. -/
def Carries (c written constants : Value) (now : State) : Prop := now.read (judging% "c") = some c ∧ now.read (judging% "written") = some written ∧ now.read (judging% "constants") = some constants
macro "carries " is:term : tactic => `(tactic| exact ⟨by carried ($is).1, by carried ($is).2.1, by carried ($is).2.2⟩)

theorem written_sealed (whole : world.Whole) (depth : Nat) {written : WrittenBlock} {w k : Value} {state : State} {post : Post} (easy : post.easy) (h : Beside world types s [] state.objects) (shares : state.globals = s.shared)
    (carries_ : Carries (.object s.checker) w k state) (writes : Writes ((s.by []).seen state.objects) written w)
    (goes : ∀ locals types' objects', Since world types (s.by []) state.objects types' objects' → Beside world types' s [] objects' → (∀ type ∈ written.types, Sealed world s.names types' type) → Carries (.object s.checker) w k ⟨locals, state.globals, objects', state.world⟩ →
      post (.value .nothing) ⟨locals, state.globals, objects', state.world⟩) : does (checking depth) (judging_statement% 2) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  obtain ⟨c_is, w_is, k_is⟩ := carries_
  obtain ⟨address, levels, _, rfl, there, list, items, rfl, listed, long, each⟩ := writes
  have walks (value : Value) : Gives exported (key% "walked (list<BlockType>) -> list<BlockType>") [value] value := by word_does []
  have walks' (value : Value) : Gives exported (key% "walked (list<WrittenCase>) -> list<WrittenCase>") [value] value := by word_does []
  turning [w_is, part_is (hide_sees there (by nofun)), List.lookup, ↓(walks _).calls]
  refine (family_list_count _ (by exact hide_sees listed (by nofun)) _).mpr ?_
  refine ⟨_, rfl, Meets.times (fun done now => ∃ types' objects', Since world types (s.by []) objects types' objects' ∧ Beside world types' s [] objects' ∧ now.objects = objects' ∧ now.globals = globals ∧ now.world = world' ∧ now.read (judging% "held·" 1) = some (.object list) ∧
      Carries (.object s.checker) (.object address) k now ∧ ∀ (place : Nat) type, place < done → written.types[place]? = some type → Sealed world s.names types' type) _ rfl ?_
      ⟨types, _, .here h.stands, h, rfl, rfl, rfl, by carried rfl, by carries (And.intro c_is (And.intro w_is k_is)), by omega⟩ ?_⟩
  · rintro done ⟨locals1, globals, objects1, world'⟩ within ⟨types1, _, since1, h1, rfl, rfl, rfl, held_is, ⟨c_is, w_is, k_is⟩, before⟩
    turning [held_is]
    onward family_list_item _ _ (by exact hide_sees (since1.sees listed (by nofun)) (by nofun))
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega] at item_at
    have few : done < written.types.length := by omega
    have type_is := List.getElem?_eq_getElem few
    generalize written.types[done] = type at type_is
    obtain ⟨other, at_other, family, name, x, _, rfl, there', hx, cases_, case_items, rfl, cases_there, count, case_each⟩ := each done type type_is
    cases item_at.symm.trans at_other
    have hx := hx.seen since1.sees
    have typed {objects : List Object} (sees : Sees ((s.by []).seen objects1) objects) := part_is (sees (since1.sees there' (by nofun)) (by nofun))
    turning [read_made, write_made, c_is, typed hide_sees, List.lookup]
    onward closed_is name (State.mk _ _ _ _) (by exact hx.seen hide_sees)
    rintro _ _ ⟨rfl, whole_, closed⟩
    turning [read_made, write_made, c_is, typed hide_sees, List.lookup]
    onward Beside.level_known whole depth (state := State.mk _ _ _ _) (by exact h1) (by exact shares) (by exact hx) ((closed_known closed).any)
    rintro _ _ ⟨types2, objects2, rfl, since2, h2, level, rfl, ranks, fits, owns⟩
    have since := since1.then since2
    turning [read_made, write_made, typed (Sees.then since2.sees hide_sees), List.lookup, ↓(walks' _).calls]
    refine (case_list_count _ (by exact hide_sees (since.sees cases_there (by nofun)) (by nofun)) _).mpr ?_
    refine ⟨_, rfl, Meets.times (fun inner now => now.objects = objects2 ∧ now.globals = globals ∧ now.world = world' ∧ now.read (judging% "held·" 1) = some (.object list) ∧ now.read (judging% "held·" 2) = some (.object cases_) ∧ now.read (judging% "at·" 1) = some (.int (done + 1)) ∧
        now.read (limitOf (judging% "at·" 1)) = State.read ⟨locals1, globals, objects, world'⟩ (limitOf (judging% "at·" 1)) ∧ Carries (.object s.checker) (.object address) k now ∧ ∀ (place : Nat) case, place < inner → type.cases[place]? = some case → case.loose = 0 ∧ case.holdsFree = false) _ rfl ?_
        ⟨rfl, rfl, rfl, by carried held_is, by carried rfl, by carried rfl, by carried rfl, by carries (And.intro c_is (And.intro w_is k_is)), by omega⟩ ?_⟩
    · rintro inner ⟨locals2, _, _, _⟩ within' ⟨rfl, rfl, rfl, held_is, cases_is, at_is, limit_is, ⟨c_is, w_is, k_is⟩, before'⟩
      turning [cases_is]
      onward case_list_item _ _ (by exact hide_sees (since.sees cases_there (by nofun)) (by nofun))
      rintro item _ ⟨rfl, -, case_at⟩
      have case_at := case_at (by omega)
      rw [show ((inner : Int) + 1 - 1).toNat = inner by omega] at case_at
      have few : inner < type.cases.length := by omega
      have case_is := List.getElem?_eq_getElem few
      generalize type.cases[inner] = case at case_is
      obtain ⟨other, at_other, case_address, case_name, y, rfl, case_there, hy⟩ := case_each inner case case_is
      cases case_at.symm.trans at_other
      turning [read_made, write_made, part_is (hide_sees (since.sees case_there (by nofun)) (by nofun)), List.lookup]
      onward closed_is case_name (State.mk _ _ _ _) (by exact (hy.seen since.sees).seen hide_sees)
      rintro _ _ ⟨rfl, whole', closed'⟩
      turning []
      refine ⟨⟨by carried held_is, by carried cases_is, by carried at_is, by carried limit_is, by carries (And.intro c_is (And.intro w_is k_is)), fun place other low is => ?_⟩, by carried rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp low with low | rfl
      · exact before' place other low is
      · cases case_is.symm.trans is; exact ⟨whole', closed'⟩
    · rintro ⟨locals2, _, _, _⟩ ⟨rfl, rfl, rfl, held_is, cases_is, at_is, limit_is, carries_, closes⟩
      turning []
      refine ⟨⟨types2, _, since, h2, rfl, by carried held_is, carries_, fun place other low is => ?_⟩, by carried at_is, by carried limit_is⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp low with low | rfl
      · exact (before place other low is).later since2
      · cases type_is.symm.trans is
        exact ⟨whole_, closed, ⟨level, ranks⟩, fits, owns, fun case among => let ⟨place, is⟩ := List.getElem?_of_mem among; closes place case (by have := (List.getElem?_eq_some_iff.mp is).1; omega) is⟩
  · rintro ⟨locals1, _, _, _⟩ ⟨types1, objects1, since1, h1, rfl, rfl, rfl, held_is, carries_, all⟩
    turning []
    exact goes locals1 types1 _ since1 h1 (fun type among => let ⟨place, is⟩ := List.getElem?_of_mem among; all place type (by have := (List.getElem?_eq_some_iff.mp is).1; omega) is) carries_
rests_on written_sealed
end Language.Kernel
