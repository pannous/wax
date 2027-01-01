/- What stands in a recursor's major premise: which case it is, and that case's fields. -/
import endings
import eliminating
import unfolding
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types : List Term} {s : Site}

/-! ### The case -/

/-- Which of these constants leads a term, counted from 1, or 0. -/
def LeadsTo (cases : List Int) (term : Term) (place : Int) : Prop := place = 0 ∨ ∃ (index : Nat) (case : Int), place = index + 1 ∧ cases[index]? = some case ∧ term.head.is case
syntax "list_sought " ident str : command
set_option hygiene false in
open Lean in
macro_rules
  | `(list_sought $name $item) => do
    let sought := Syntax.mkStrLit s!"index_where (list<{item.getString}>, ({item.getString}) -> bool) -> position"
    let named (part : String) := Lean.mkIdentFrom name (name.getId.appendAfter part)
    `(/-- Where in a list the first item stands that a question is true of, counted from 1, or 0. -/
      theorem $(named "_sought") {items : List Value} {list : Nat} {key : String} {held : List (String × Value)} (fits : Nat → Prop) (state : State) (there : state.objects[list]? = some (.list items))
          (asks : ∀ (done : Nat) item (locals : List (String × Value)), items[done]? = some item → Calls exported key [item] (State.mk locals state.globals state.objects state.world) (Right fun value after => after = State.mk locals state.globals state.objects state.world ∧ ∃ yes, value = .truth yes ∧ (yes = true ↔ fits done)) held) :
          Calls exported (key% $sought) [.object list, .function key held] state (Right fun value after => after = state ∧
            ((value = .int 0 ∧ ∀ place < items.length, ¬ fits place) ∨ ∃ place : Nat, value = .int (place + 1) ∧ place < items.length ∧ fits place ∧ ∀ before < place, ¬ fits before)) := by
        have counts := fun locals post => $(named "_count") (State.mk locals state.globals state.objects state.world) there post
        refine Calls.plainly (function := _) (by known) (by rfl) ?_
        straight []
        refine Meets.loop (fun rest now => ∃ done : Nat, rest + done = items.length ∧ (∀ before < done, ¬ fits before) ∧ now.read (variable% "at" ∈ $sought) = some (.int done) ∧ now.read (variable% "xs" ∈ $sought) = some (.object list) ∧ now.read (variable% "fits" ∈ $sought) = some (.function key held) ∧
          now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects) ?_ items.length _ ⟨0, by omega, by omega, by reads, by reads, by reads, rfl, rfl, rfl⟩
        rintro rest ⟨locals, _, _, _⟩ ⟨done, all, none, at_is, xs_is, fits_is, rfl, rfl, rfl⟩
        turning [at_is, xs_is, ↓counts, ↓(below _ _).calls]
        refine ⟨fun within => ?_, fun past => .inl fun place low => none place (by omega)⟩
        turning [read_made, write_made, ↓(added _ _).calls, xs_is, fits_is]
        onward $(named "_item") (done + 1) (State.mk _ _ _ _) (by exact there)
        rintro item _ ⟨rfl, -, item_at⟩
        have item_at := item_at (by omega)
        rw [show ((done : Int) + 1 - 1).toNat = done by omega] at item_at
        turning [read_made, write_made, xs_is, fits_is]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
        onward asks done item _ item_at
        rintro _ _ ⟨rfl, yes, rfl, means⟩
        cases yes
        · turning [read_made, write_made, xs_is, fits_is, ↓on_value_left, ↓on_rounds_left]
          refine ⟨rest - 1, by omega, done + 1, by omega, fun before low => ?_, by simp⟩
          by_cases last : before = done
          · subst last; simpa using means
          · exact none before (by omega)
        · turning [read_made, write_made, xs_is, fits_is, ↓on_value_left, ↓on_rounds_left]
          exact .inr ⟨done, rfl, within, means.mp rfl, none⟩)
list_sought term_list "Term"
theorem leads_is {term : Term} {id : Int} {x y : Value} {seen : List Object} (state : State) (sees : Sees seen state.objects) (hx : Held seen term x) (hy : Named seen id y) :
    Calls exported (key% "λ (fn λ<Term>, Term) -> bool" ∈ "case_place (RecursorFacts, Term) -> int") [y] state (Right fun value after => after = state ∧ ∃ leads, value = .truth leads ∧ (leads = true ↔ term.head.is id)) [((variable% "t" ∈ "case_place (RecursorFacts, Term) -> int"), x)] := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward head_is term x _ (by exact sees) hx
  rintro lead _ ⟨rfl, hl⟩
  straight []
  refine (is_constant_of (State.mk _ _ _ _) (by exact sees) hl hy).ends_so ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨rfl, _, rfl, by simp⟩
theorem case_place_is {facts : Recursor} {value x : Value} {term : Term} {seen : List Object} (state : State) (sees : Sees seen state.objects) (says : Recurs seen value facts) (hx : Held seen term x) :
    Calls exported (key% "case_place (RecursorFacts, Term) -> int") [value, x] state (Right fun value after => after = state ∧ ∃ place, value = .int place ∧ LeadsTo facts.cases term place) := by
  obtain ⟨address, of_, cases, fields, rules, a, b, c, rfl, there, named, ⟨items, listed, all⟩, counts, rules_there, sum⟩ := says
  have part := part_is (sees there (by nofun))
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part, List.lookup]
  refine (term_list_sought (fun place => ∃ case, facts.cases[place]? = some case ∧ term.head.is case) (State.mk _ _ _ _) (by exact sees listed (by nofun)) ?_).ends_so ?_
  · intro done item locals at_
    obtain ⟨id, id_at⟩ : ∃ id, facts.cases[done]? = some id := ⟨_, List.getElem?_eq_getElem (all.1 ▸ (List.getElem?_eq_some_iff.mp at_).1)⟩
    obtain ⟨item', same, is_named⟩ := all.2 done id id_at
    cases at_.symm.trans same
    refine (leads_is (State.mk _ _ _ _) (by exact sees) hx is_named).then ?_
    rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
    obtain ⟨rfl, yes, rfl, means⟩ := given
    exact ⟨rfl, yes, rfl, means.trans ⟨fun is => ⟨id, id_at, is⟩, fun ⟨_, same, is⟩ => by cases id_at.symm.trans same; exact is⟩⟩
  rintro _ _ ⟨rfl, ⟨rfl, -⟩ | ⟨place, rfl, -, ⟨case, at_, is⟩, -⟩⟩
  · exact ⟨rfl, _, rfl, .inl rfl⟩
  · exact ⟨rfl, _, rfl, .inr ⟨place, case, rfl, at_, is⟩⟩
rests_on case_place_is

/-! ### The case's fields -/

theorem slice_never {items : List Value} {list range : Nat} {start last : Int} (state : State) (below_none : start < 0) (there : state.objects[list]? = some (.list items)) (ranges : state.objects[range]? = some (.record "Range" [("from", .int start), ("last", .int last)])) :
    Calls exported (key% "excerpt (list<Term>, Range) -> list<Term>") [.object list, .object range] state (Right fun _ _ => False) := by
  have counts := fun locals post => term_list_count (State.mk locals state.globals state.objects state.world) there post
  have part := part_is ranges
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part, List.lookup]
  have ends : Calls exported (key% "slice_end (list<Term>, Range) -> int") [.object list, .object range] ⟨[(variable% "xs" ∈ "excerpt (list<Term>, Range) -> list<Term>", .object list), (variable% "r" ∈ "excerpt (list<Term>, Range) -> list<Term>", .object range)], state.globals, state.objects, state.world⟩ (Right fun value after => after = ⟨[(variable% "xs" ∈ "excerpt (list<Term>, Range) -> list<Term>", .object list), (variable% "r" ∈ "excerpt (list<Term>, Range) -> list<Term>", .object range)], state.globals, state.objects, state.world⟩ ∧ ∃ last, value = .int last) := by
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part, List.lookup, ↓counts, ↓(below _ _).calls, ↓(added _ _).calls]
  onward ends
  rintro _ _ ⟨rfl, last, rfl⟩
  straight [part, List.lookup, ↓(subtracted _ _).calls]
  have fails : ∀ now : State, now.objects = state.objects → exported.operate now "list_slice" [.object list, .int start, .int (last - start)] = (now, noItem) := fun now same => by
    have alike : ∀ name values, exported.operate now name values = now.operate name values := fun _ _ => by
      simp only [Program.operate, Program.outgrown, show exported.room = .endless from rfl]; rfl
    rw [alike]; simp [State.operate, State.items, same, there]; omega
  rw [fails (State.mk [_, _] _ _ _) rfl]
  exact ⟨by nofun, trivial⟩
/-- Nothing is dropped from before a list. -/
theorem dropped_never {terms : List Term} {x : Value} {count : Int} {seen : List Object} (state : State) (below_none : count < 0) (hx : AllHeld seen terms x) (sees : Sees seen state.objects := by exact hide_sees) :
    Calls exported (key% "drop (list<Term>, int) -> list<Term>") [x, .int count] state (Right fun _ _ => False) := by
  have least (a b : Int) : Gives exported (key% "min (int, int) -> int") [.int a, .int b] (.int (min a b)) := by
    word_does [↓(below _ _).calls]
    constructor <;> intro h <;> omega
  have counts := fun locals post => hx.counts (State.mk locals state.globals state.objects state.world) sees post
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓counts, ↓(least _ _).calls, ↓(subtracted _ _).calls, show min count (terms.length : Int) = count by omega]
  refine (ranged _ _ _ _).mpr ?_
  straight []
  obtain ⟨address, items, rfl, there, long, -⟩ := hx
  refine (slice_never (State.mk _ _ _ _) (by omega) (by exact kept _ (sees there (by nofun))) (ranges := by exact List.getElem?_concat_length)).ends_so ?_
  rintro _ _ bad; exact bad.elim
/-- The last arguments of a term, which has at least so many. -/
theorem case_fields_comes {term : Term} {count : Nat} {x : Value} {state : State} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) term x) :
    Calls exported (key% "case_fields (Term, int) -> list<Term>") [x, .int count] state (Comes world types s state fun _ objects value => count ≤ term.arguments.length ∧ AllHeld objects (term.arguments.drop (term.arguments.length - count)) value) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward arguments_comes (by exact h) hx
  rintro one _ ⟨types1, objects1, rfl, since1, h1⟩
  straight []
  onward arguments_comes (by exact since1.stands) (hx.seen since1.sees)
  rintro other _ ⟨types2, objects2, rfl, since2, h2⟩
  straight []
  refine (h2.counts (State.mk _ _ _ _) (by exact hide_sees) _).mpr ?_
  straight [↓(subtracted _ _).calls]
  by_cases enough : count ≤ term.arguments.length
  · rw [show (term.arguments.length : Int) - count = ((term.arguments.length - count : Nat) : Int) by omega]
    refine (dropped_comes (state := State.mk _ _ _ _) (by exact since2.stands) (by omega) (h1.seen since2.sees)).ends_so ?_
    rintro rest _ ⟨types3, objects3, rfl, since3, held⟩
    exact ⟨types3, _, rfl, (since1.then since2).then since3, enough, held⟩
  · refine (dropped_never _ (by omega) (h1.seen since2.sees)).ends_so ?_
    rintro _ _ bad; exact bad.elim
rests_on case_fields_comes
end Language.Kernel
