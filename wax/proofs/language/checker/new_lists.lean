/- Lists made anew: what a map and a flat map give where their function changes no object. -/
import tallying
import expanding
import literals
import statements
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A list of one value for each of these items, each as the function says of its place. -/
def NewList (count : Nat) (holds : Nat → List Object → Value → Prop) (objects : List Object) (value : Value) : Prop :=
  ∃ out results, value = .object out ∧ objects[out]? = some (.list results) ∧ results.length = count ∧ ∀ place result, results[place]? = some result → holds place objects result
/-- The items of one list for each of these items, one list after another. -/
def NewLists (count : Nat) (holds : Nat → List Object → List Value → Prop) (objects : List Object) (value : Value) : Prop :=
  ∃ out, ∃ groups : List (List Value), value = .object out ∧ objects[out]? = some (.list groups.flatten) ∧ groups.length = count ∧ ∀ place group, groups[place]? = some group → holds place objects group
/-- A call that changes no object: what it says of its value is told with some of the older objects hidden. -/
def Adds (own : Nat → Bool) (state : State) (holds : List Object → Value → Prop) : Post := Right fun value after => ∃ more, after = { state with objects := state.objects ++ more } ∧ holds (hide own after.objects) value
/-- Only objects that stand are hidden. -/
def Old (own : Nat → Bool) (objects : List Object) : Prop := ∀ address, own address = true → address < objects.length
theorem hide_other {own : Nat → Bool} {before : List Object} (is : own before.length = true) (more : List Object) (one other : Object) : hide own (before ++ one :: more) = hide own (before ++ other :: more) := by
  simp [hide, List.mapIdx_append, List.mapIdx_cons, is]
theorem hide_fewer {own fewer : Nat → Bool} {objects : List Object} (less : ∀ address, fewer address = true → own address = true) : Sees (hide own objects) (hide fewer objects) := fun there shown => by
  obtain ⟨open_, there⟩ := hidden_at there shown
  exact shown_at there (by cases is : fewer _ with | false => rfl | true => rw [less _ is] at open_; exact open_)
theorem listed_other {before more : List Object} {items others : List Value} {locals globals : List (String × Value)} {world : Host.World} :
    (State.mk locals globals (before ++ .list items :: more) world).listed before.length others = State.mk locals globals (before ++ .list others :: more) world := by simp [State.listed]
theorem set_here (before more : List Object) (one other : Object) : (before ++ one :: more).set before.length other = before ++ other :: more := by simp
theorem other_there {before more : List Object} {address : Nat} (apart : address ≠ before.length) (one other : Object) : (before ++ one :: more)[address]? = (before ++ other :: more)[address]? := by
  rw [List.getElem?_append, List.getElem?_append]; split
  · rfl
  · obtain ⟨n, is⟩ : ∃ n, address - before.length = n + 1 := ⟨address - before.length - 1, by omega⟩
    rw [is]; rfl
/-- The hidden places and the place of a new list. -/
abbrev withOut (own : Nat → Bool) (out : Nat) : Nat → Bool := fun address => own address || address == out
theorem withOut_old {own : Nat → Bool} {before more : List Object} {object : Object} (old : Old own before) : Old (withOut own before.length) (before ++ object :: more) := fun address is => by
  simp only [withOut, Bool.or_eq_true, beq_iff_eq] at is
  simp only [List.length_append, List.length_cons]
  rcases is with is | is
  · have := old _ is; omega
  · omega
theorem before_seen {own : Nat → Bool} {before more : List Object} {object : Object} : Sees (hide own before) (hide (withOut own before.length) (before ++ object :: more)) := fun {address other} there shown => by
  obtain ⟨open_, there⟩ := hidden_at there shown
  have low := (List.getElem?_eq_some_iff.mp there).1
  exact shown_at (by rw [List.getElem?_append_left low]; exact there) (by simp [withOut, open_]; omega)
theorem withOut_fewer {own : Nat → Bool} {out : Nat} {objects : List Object} : Sees (hide (withOut own out) objects) (hide own objects) := hide_fewer fun _ is => by simp [withOut, is]

/-- A call that gives something new told with older objects hidden. -/
theorem _root_.Language.Forms.Calls.adds {program : Program} {key : String} {values : List Value} {state : State} {holds : List Object → Value → Prop} {held : List (String × Value)} {own : Nat → Bool}
    (h : Calls program key values state (New state fun objects => holds (hide own objects)) held) : Calls program key values state (Adds own state holds) held := h.then (by rintro _ _ ⟨value, more, rfl, rfl, is⟩; exact ⟨more, rfl, is⟩)


/-- A list being filled with what each item gives, the older objects untouched. -/
def Filling {α : Type} (flat : List α → List Value) (holds : Nat → List Object → α → Prop) (own : Nat → Bool) (objects : List Object) (done : Nat) (now : List Object) : Prop :=
  ∃ results more, now = objects ++ .list (flat results) :: more ∧ results.length = done ∧ ∀ (place : Nat) result, results[place]? = some result → holds place (hide (withOut own objects.length) now) result
theorem Filling.first {α : Type} {flat : List α → List Value} {holds : Nat → List Object → α → Prop} {own : Nat → Bool} {objects : List Object} (none_ : flat [] = []) : Filling flat holds own objects 0 (objects ++ [.list []]) :=
  ⟨[], [], by rw [none_], rfl, by simp⟩
theorem Filling.next {α : Type} {flat : List α → List Value} {holds : Nat → List Object → α → Prop} (seen : ∀ {place objects others value}, Sees objects others → holds place objects value → holds place others value) {own : Nat → Bool} {objects : List Object} (old : Old own objects)
    {results : List α} {more new : List Object} {items : List Value} (all : ∀ (place : Nat) result, results[place]? = some result → holds place (hide (withOut own objects.length) (objects ++ .list (flat results) :: more)) result) {value : α}
    (made : holds results.length (hide (withOut own objects.length) (objects ++ .list (flat results) :: more ++ new)) value) (is : items = flat (results ++ [value])) :
    Filling flat holds own objects (results.length + 1) (objects ++ .list items :: (more ++ new)) := by
  subst is
  refine ⟨results ++ [value], more ++ new, rfl, by simp, fun place result at_ => ?_⟩
  rw [hide_other (by simp [withOut]) _ _ (.list (flat results)), ← List.cons_append, ← List.append_assoc]
  rcases Nat.lt_or_ge place results.length with low | high
  · rw [List.getElem?_append_left low] at at_
    exact seen (hide_grows (withOut_old old) new) (all place result at_)
  · have low := (List.getElem?_eq_some_iff.mp at_).1
    obtain rfl : place = results.length := by simp at low; omega
    obtain rfl : value = result := by simpa using at_
    exact made

syntax "list_news " ident ident str ident str : command
set_option hygiene false in
open Lean in
macro_rules
  | `(list_news $name $from_ $item $to_ $result) => do
    let a := item.getString
    let signature := Syntax.mkStrLit s!"map (list<{a}>, ({a}) -> {result.getString}) -> list<{result.getString}>"
    let walked := Syntax.mkStrLit s!"walked (list<{a}>) -> list<{a}>"
    let part (of : TSyntax `ident) (part : String) := Lean.mkIdentFrom of (of.getId.appendAfter part)
    `(theorem $name {items : List Value} {list : Nat} {state : State} {key : String} {caught : List (String × Value)} {own : Nat → Bool} (old : Old own state.objects) (holds : Nat → List Object → Value → Prop) (seen : ∀ {place objects others value}, Sees objects others → holds place objects value → holds place others value)
          (there : state.objects[list]? = some (.list items))
          (each : ∀ (place : Nat) item, items[place]? = some item → ∀ (now : State) (own' : Nat → Bool), now.globals = state.globals → now.world = state.world → Old own' now.objects → Sees (hide own state.objects) (hide own' now.objects) → Calls exported key [item] now (Adds own' now (holds place)) caught) :
          Calls exported (key% $signature) [.object list, .function key caught] state (Adds own state (NewList items.length holds)) := by
        have walks (value : Value) : Gives exported (key% $walked) [value] value := by word_does []
        obtain ⟨locals0, globals, objects, world⟩ := state
        have own_out : own objects.length = false := by
          cases is : own objects.length
          · rfl
          · exact absurd (old _ is) (Nat.lt_irrefl _)
        refine Calls.plainly (function := _) (by known) (by rfl) ?_
        straight [↓(walks _).calls]
        refine ($(part from_ "_count") _ (by exact kept _ there) _).mpr ?_
        refine ⟨_, rfl, Meets.each (fun done now => now.read (variable% "held·" ∈ $signature) = some (.object list) ∧ now.read (variable% "f" ∈ $signature) = some (.function key caught) ∧ now.read (variable% "out" ∈ $signature) = some (.object objects.length) ∧ now.globals = globals ∧ now.world = world ∧
          Filling id holds own objects done now.objects) items.length rfl ?_ ⟨by reads, by reads, by reads, rfl, rfl, by simpa only [State.counting, write_objects] using Filling.first rfl⟩ ?_⟩
        · rintro done ⟨locals, _, _, _⟩ within ⟨held_is, f_is, out_is, rfl, rfl, results, more, rfl, rfl, all⟩
          simp only [id_eq] at held_is f_is out_is all ⊢
          generalize ends : Post.onValue _ _ = post
          turning [held_is, f_is, out_is]
          subst ends
          onward $(part from_ "_item") _ _ (by exact kept _ there)
          rintro item _ ⟨rfl, -, is⟩
          have is := is (by omega)
          rw [show ((results.length : Int) + 1 - 1).toNat = results.length by omega] at is
          turning [held_is, f_is, out_is]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          have old' : Old (withOut own objects.length) (objects ++ Object.list results :: more) := withOut_old old
          have hidden : withOut own objects.length objects.length = true := by simp [withOut]
          onward each results.length item is (State.mk _ _ _ _) _ (by rfl) (by rfl) old' before_seen
          rintro value _ ⟨new, rfl, made⟩
          turning [held_is, f_is, out_is]
          onward $(part to_ "_add") _ _ (by simp : (objects ++ Object.list results :: more ++ new)[objects.length]? = some (.list results))
          rintro _ _ rfl
          rw [List.append_assoc, List.cons_append, listed_other]
          turning [read_made, write_made]
          exact ⟨⟨held_is, f_is, out_is, Filling.next (flat := id) (holds := holds) (fun sees is => seen sees is) old all made rfl⟩, rfl⟩
        · rintro ⟨locals, _, _, _⟩ ⟨held_is, f_is, out_is, rfl, rfl, results, more, rfl, long, all⟩
          simp only [id_eq] at held_is f_is out_is all ⊢
          turning [out_is]
          exact ⟨_, results, rfl, shown_at (by simp) own_out, long, fun place result at_ => seen withOut_fewer (all place result at_)⟩)
/-- A flat map told once for each: of a function known outright, or, `deep`, of one that calls itself. -/
syntax "list_flattens " (&"deep ")? ident ident str ident str : command
set_option hygiene false in
open Lean in
macro_rules
  | `(list_flattens $[deep%$deep]? $name $from_ $item $to_ $result) => do
    let a := item.getString
    let b := result.getString
    let signature := Syntax.mkStrLit s!"flat_map (list<{a}>, ({a}) -> list<{b}>) -> list<{b}>"
    let walked := Syntax.mkStrLit s!"walked (list<{a}>) -> list<{a}>"
    let walked_results := Syntax.mkStrLit s!"walked (list<{b}>) -> list<{b}>"
    let part (of : TSyntax `ident) (part : String) := Lean.mkIdentFrom of (of.getId.appendAfter part)
    let depths : TSyntaxArray ``Lean.Parser.Term.bracketedBinder ← if deep.isSome then do pure #[← `(Lean.Parser.Term.bracketedBinderF| (depth : Nat))] else pure #[]
    let asked (inside : TSyntax `term) := `(∀ (place : Nat) item, items[place]? = some item → ∀ (now : State) (own' : Nat → Bool), now.globals = state.globals → now.world = state.world → Old own' now.objects → Sees (hide own state.objects) (hide own' now.objects) →
            Calls $inside key [item] now (Adds own' now fun objects value => ∃ group, Items objects group value ∧ holds place objects group) caught)
    let rounds := mkIdent (if deep.isSome then `Meets.times else `Meets.each)
    let (outer, each_, opens, asks) ← if deep.isSome then
        pure (← `(checking depth), ← `(∀ less, less < depth → $(← asked (← `(checking less)))), ← `(tactic| refine Calls.right (function := function% $signature) (by known) (by known) (by rfl) fun depth deeper => ?_), ← `(tactic| have each := each depth (deeper ▸ Nat.lt_succ_self depth)))
      else pure (← `(exported), ← asked (← `(exported)), ← `(tactic| refine Calls.plainly (function := _) (by known) (by rfl) ?_), ← `(tactic| have each := each))
    `(theorem $name $depths* {items : List Value} {list : Nat} {state : State} {key : String} {caught : List (String × Value)} {own : Nat → Bool} (old : Old own state.objects) (holds : Nat → List Object → List Value → Prop) (seen : ∀ {place objects others group}, Sees objects others → holds place objects group → holds place others group)
          (there : state.objects[list]? = some (.list items))
          (each : $each_) :
          Calls $outer (key% $signature) [.object list, .function key caught] state (Adds own state (NewLists items.length holds)) := by
        have walks (value : Value) : Gives exported (key% $walked) [value] value := by word_does []
        have walks_results (value : Value) : Gives exported (key% $walked_results) [value] value := by word_does []
        obtain ⟨locals0, globals, objects, world⟩ := state
        have own_out : own objects.length = false := by
          cases is : own objects.length
          · rfl
          · exact absurd (old _ is) (Nat.lt_irrefl _)
        $opens:tactic
        $asks:tactic
        straight [↓(walks _).calls]
        refine ($(part from_ "_count") _ (by exact kept _ there) _).mpr ?_
        refine ⟨_, rfl, $rounds (fun done now => now.read (variable% "held·" 1 ∈ $signature) = some (.object list) ∧ now.read (variable% "f" ∈ $signature) = some (.function key caught) ∧ now.read (variable% "out" ∈ $signature) = some (.object objects.length) ∧ now.globals = globals ∧ now.world = world ∧
          Filling List.flatten holds own objects done now.objects) items.length rfl ?_ ⟨by reads, by reads, by reads, rfl, rfl, by simpa only [State.counting, write_objects] using Filling.first rfl⟩ ?_⟩
        · rintro done ⟨locals, globals', _, world'⟩ within ⟨held_is, f_is, out_is, rfl, rfl, groups, more, rfl, rfl, all⟩
          generalize ends : Post.onValue _ _ = post
          turning [held_is, f_is, out_is]
          subst ends
          onward $(part from_ "_item") _ _ (by exact kept _ there)
          rintro item _ ⟨rfl, -, is⟩
          have is := is (by omega)
          rw [show ((groups.length : Int) + 1 - 1).toNat = groups.length by omega] at is
          turning [held_is, f_is, out_is]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          have old' : Old (withOut own objects.length) (objects ++ Object.list groups.flatten :: more) := withOut_old old
          have hidden : withOut own objects.length objects.length = true := by simp [withOut]
          onward each groups.length item is (State.mk _ _ _ _) _ (by rfl) (by rfl) old' before_seen
          rintro value _ ⟨new, rfl, made⟩
          obtain ⟨group, ⟨at_, rfl, group_there⟩, holds_⟩ := made
          obtain ⟨apart, group_there⟩ := hidden_at group_there (by nofun)
          turning [held_is, f_is, out_is, ↓(walks_results _).calls]
          refine ($(part to_ "_count") _ (by exact group_there) _).mpr ?_
          refine ⟨_, rfl, $rounds (fun added now => now.read (variable% "held·" 1 ∈ $signature) = some (.object list) ∧ now.read (variable% "held·" 2 ∈ $signature) = some (.object at_) ∧ now.read (variable% "f" ∈ $signature) = some (.function key caught) ∧
            now.read (variable% "out" ∈ $signature) = some (.object objects.length) ∧ now.read (variable% "at·" 1 ∈ $signature) = some (.int (groups.length + 1)) ∧ now.read (limitOf (variable% "at·" 1 ∈ $signature)) = (State.mk locals globals' objects world').read (limitOf (variable% "at·" 1 ∈ $signature)) ∧ now.globals = globals' ∧ now.world = world' ∧ now.objects = objects ++ .list (groups.flatten ++ group.take added) :: (more ++ new)) group.length rfl ?_ ⟨by carried held_is, by reads, by carried f_is, by carried out_is, by simp [State.read, State.write, State.counting, lookup_replaced, limitOf], by carried (rfl : (State.mk locals globals' objects world').read (limitOf (variable% "at·" 1 ∈ $signature)) = _), rfl, rfl, by simp [State.counting, write_objects]⟩ ?_⟩
          · rintro added ⟨locals, _, _, _⟩ within ⟨held_in, group_in, f_in, out_in, at_in, limit_in, rfl, rfl, rfl⟩
            have apart : at_ ≠ objects.length := by simp [withOut] at apart; exact apart.2
            have group_there : (objects ++ Object.list (groups.flatten ++ group.take added) :: (more ++ new))[at_]? = some (.list group) := by
              rw [other_there apart _ (.list groups.flatten)]; simpa only [write_objects, List.append_assoc, List.cons_append] using group_there
            turning [held_in, group_in, f_in, out_in]
            onward $(part to_ "_item") _ _ (by exact group_there)
            rintro item _ ⟨rfl, -, is⟩
            have is := is (by omega)
            rw [show ((added : Int) + 1 - 1).toNat = added by omega] at is
            turning [held_in, group_in, f_in, out_in]
            onward $(part to_ "_add") _ (State.mk _ _ _ _) (by simp : (objects ++ Object.list (groups.flatten ++ group.take added) :: (more ++ new))[objects.length]? = some (.list (groups.flatten ++ group.take added)))
            rintro _ _ rfl
            turning [read_made, write_made, State.listed, set_here]
            exact ⟨⟨held_in, group_in, f_in, out_in, at_in, limit_in, by rw [List.take_add_one, is, List.append_assoc]; rfl⟩, rfl⟩
          · rintro ⟨locals, _, _, _⟩ ⟨held_in, group_in, f_in, out_in, at_in, limit_in, rfl, rfl, rfl⟩
            turning [read_made, write_made]
            exact ⟨⟨held_in, f_in, out_in, Filling.next (flat := List.flatten) (holds := holds) (fun sees is => seen sees is) old all holds_ (by simp)⟩, at_in, limit_in⟩
        · rintro ⟨locals, _, _, _⟩ ⟨held_is, f_is, out_is, rfl, rfl, groups, more, rfl, long, all⟩
          turning [out_is]
          exact ⟨_, groups, rfl, shown_at (by simp) own_out, long, fun place group at_ => seen withOut_fewer (all place group at_)⟩)

syntax "list_taken " ident str : command
set_option hygiene false in
open Lean in
macro_rules
  | `(list_taken $name $item) => do
    let of := item.getString
    let taken := Syntax.mkStrLit s!"take (list<{of}>, int) -> list<{of}>"
    let slice_end := Syntax.mkStrLit s!"slice_end (list<{of}>, Range) -> int"
    let slice := Syntax.mkStrLit s!"excerpt (list<{of}>, Range) -> list<{of}>"
    let named (part : String) := Lean.mkIdentFrom name (name.getId.appendAfter part)
    `(theorem $(named "_taken") {items : List Value} {address : Nat} (state : State) (there : state.objects[address]? = some (.list items)) {n : Nat} (within : n ≤ items.length) :
          Calls exported (key% $taken) [.object address, .int n] state (Right fun value after => Joined state (items.take n) value after) := by
        have ends (now : State) (range : Nat) (at_ : now.objects[address]? = some (.list items)) (is : now.objects[range]? = some (.record "Range" [("from", .int 0), ("last", .int (n - 1))])) (post : Post) :
            Calls exported (key% $slice_end) [.object address, .object range] now post ↔ post (.value (.int n)) now := by
          have counts := fun locals post => $(named "_count") (State.mk locals now.globals now.objects now.world) at_ post
          refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
          straight [part_is is, ↓counts, ↓(below _ _).calls, ↓(added _ _).calls, List.lookup]
          omega
        have slices (now : State) (range : Nat) (at_ : now.objects[address]? = some (.list items)) (is : now.objects[range]? = some (.record "Range" [("from", .int 0), ("last", .int (n - 1))])) :
            Calls exported (key% $slice) [.object address, .object range] now (Right fun value after => value = .object now.objects.length ∧ after = { now with objects := now.objects ++ [.list (items.take n)] }) := by
          have ends := fun locals post => ends (State.mk locals now.globals now.objects now.world) range at_ is post
          refine Calls.plainly (function := _) (by known) (by rfl) ?_
          straight [part_is is, List.lookup, ↓ends, ↓(subtracted _ _).calls, slice_operates at_ (Int.natCast_nonneg _) (Int.ofNat_le.mpr within)]
        refine Calls.plainly (function := _) (by known) (by rfl) ?_
        straight [↓(subtracted _ _).calls]
        refine (range_makes _ _ _ _).mpr ?_
        straight []
        refine Calls.ends_so (slices _ _ (by exact kept _ there) (by simp)) ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact ⟨_, _, by simp only [List.append_assoc]; rfl, rfl, by simp, by simp⟩)

/-- The sum of a list of ints. -/
theorem ints_summed {numbers : List Int} {address : Nat} (state : State) (there : state.objects[address]? = some (.list (numbers.map .int))) :
    Calls exported (key% "sum (list<int>) -> int") [.object address] state (Right fun value after => after = state ∧ value = .int numbers.sum) := by
  have adds (a b : Int) : Gives exported (key% "λ (fn λ, int, int) -> int" ∈ "sum (list<int>) -> int") [.int a, .int b] (.int (a + b)) := by word_does [↓(added _ _).calls]
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  refine Calls.ends_so (int_list_folded (state := State.mk _ _ _ _) (fun done => (numbers.take done).sum) (by exact there) fun done item is now _ => ?_) ?_
  · refine (adds _ _).calls _ _ |>.mpr ?_
    exact ⟨rfl, by rw [List.take_add_one, is]; simp⟩
  · rintro _ _ ⟨rfl, rfl⟩
    exact ⟨rfl, by simp⟩
rests_on ints_summed

list_taken family_list "BlockType"
list_news made_ints int_list "int" int_list "int"
list_news made_counts family_list "BlockType" int_list "int"
list_words level_list "Level"
list_news made_levels text_list "text" level_list "Level"
list_news made_places int_list "int" places_list "list<int>"
rests_on made_places
list_news made_terms int_list "int" term_list "Term"
list_news made_declarations int_list "int" declaration_list "Declaration"
list_flattens deep constants_joined term_list "Term" term_list "Term"
list_flattens deep rests_joined term_list "Term" int_list "int"
list_flattens deep resting_joined int_list "int" int_list "int"
list_flattens block_declared int_list "int" declaration_list "Declaration"
rests_on block_declared
list_joined declaration_list "Declaration"
rests_on declaration_list_joined
end Language.Kernel
