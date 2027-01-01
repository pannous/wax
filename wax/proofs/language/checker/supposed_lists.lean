/- Variables made one after another, one for each of a list of types: those for a block's added types and for their cases, in `making`; and what is left of a list past its first items. -/
import chains
import new_lists
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)}

/-! ### Past the first items -/

theorem slice_from {objects : List Object} {address : Nat} {items : List Value} {locals globals : List (String × Value)} {world : Host.World} {start count : Int} (there : objects[address]? = some (.list items)) (first : 0 ≤ start) (low : 0 ≤ count) (fits : start + count ≤ items.length) :
    exported.operate (State.mk locals globals objects world) "list_slice" [.object address, .int start, .int count] = (State.mk locals globals (objects ++ [.list ((items.drop start.toNat).take count.toNat)]) world, .value (.object objects.length)) := by
  simp [operates_all, State.operate, State.items, there, first, low, fits, State.made]
theorem family_list_dropped {items : List Value} {address : Nat} (state : State) (there : state.objects[address]? = some (.list items)) {n : Nat} (within : n ≤ items.length) :
    Calls exported (key% "drop (list<BlockType>, int) -> list<BlockType>") [.object address, .int n] state (Right fun value after => Joined state (items.drop n) value after) := by
  have least (a b : Int) : Gives exported (key% "min (int, int) -> int") [.int a, .int b] (.int (min a b)) := by
    word_does [↓(below _ _).calls]
    constructor <;> intro h <;> omega
  have ends (now : State) (range : Nat) (at_ : now.objects[address]? = some (.list items)) (is : now.objects[range]? = some (.record "Range" [("from", .int n), ("last", .int (items.length - 1))])) (post : Post) :
      Calls exported (key% "slice_end (list<BlockType>, Range) -> int") [.object address, .object range] now post ↔ post (.value (.int items.length)) now := by
    have counts := fun locals post => family_list_count (State.mk locals now.globals now.objects now.world) at_ post
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    straight [part_is is, ↓counts, ↓(below _ _).calls, ↓(added _ _).calls, List.lookup]
  have slices (now : State) (range : Nat) (at_ : now.objects[address]? = some (.list items)) (is : now.objects[range]? = some (.record "Range" [("from", .int n), ("last", .int (items.length - 1))])) :
      Calls exported (key% "excerpt (list<BlockType>, Range) -> list<BlockType>") [.object address, .object range] now (Right fun value after => value = .object now.objects.length ∧ after = { now with objects := now.objects ++ [.list (items.drop n)] }) := by
    have ends := fun locals post => ends (State.mk locals now.globals now.objects now.world) range at_ is post
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is is, List.lookup, ↓ends, ↓(subtracted _ _).calls]
    have cut (locals : List (String × Value)) := slice_from (locals := locals) (globals := now.globals) (world := now.world) at_ (Int.natCast_nonneg n) (show (0 : Int) ≤ items.length - n by omega) (by omega)
    rw [cut, show (items.drop (n : Int).toNat).take ((items.length : Int) - n).toNat = items.drop n by rw [Int.toNat_natCast, List.take_of_length_le (by simp)]]
    straight []
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  refine (family_list_count _ (by exact there) _).mpr ?_
  straight [↓(least _ _).calls]
  refine (family_list_count _ (by exact there) _).mpr ?_
  straight [↓(subtracted _ _).calls]
  refine (range_makes _ _ _ _).mpr ?_
  straight []
  refine Calls.ends_so (slices _ _ (by exact kept _ there) (by simp; omega)) ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨_, _, by simp only [List.append_assoc]; rfl, rfl, by simp, by simp⟩
rests_on family_list_dropped

/-! ### A variable for each -/

/-- A new variable of the type at this place. -/
def Supposes (asked : List Term) (at_ : Nat) (before after : List Term) (id : Int) : Prop := ∃ type, asked[at_]? = some type ∧ Later (typedBy before) (typedBy after) ∧ typedBy before id = none ∧ typedBy after id = some type
theorem Supposes.known {asked made : List _} {before now : List Term} (h : Chained before (Supposes asked) made now) : made.Nodup ∧ ∀ (place : Nat) id, made[place]? = some id → typedBy before id = none ∧ ∃ type, asked[place]? = some type ∧ typedBy now id = some type := by
  have grows : ∀ {place t t' one}, Supposes asked place t t' one → Later (typedBy t) (typedBy t') := fun ⟨_, _, grown, _⟩ => grown
  refine ⟨by simpa using h.apart (key := id) grows fun ⟨type, _, _, new, known⟩ => ⟨new, type, known⟩, fun place one at_ => ?_⟩
  obtain ⟨t, t', first, ⟨type, is, -, new, known⟩, last⟩ := (h.each grows).2 place one at_
  refine ⟨?_, type, is, last known⟩
  rcases was : typedBy before one with _ | type
  · rfl
  · exact absurd (first was) (by rw [new]; nofun)

list_maps types_supposed_as family_list "BlockType" term_list "Term"
list_maps cases_supposed_as case_list "WrittenCase" term_list "Term"
macro "making_key% " : term => `(key% "making (Environment, InductiveFacts) -> Making")
/-- One variable, of the type a record keeps with a name. -/
theorem supposed_goes {asked : List Term} {results : List Value} {out : Nat} {name : String} {type : Term} {x : Value} {state : State} (h : Beside world types' s ((out, .list results) :: held) state.objects) (told : Chains types (Supposes asked) Varies results types' ((s.by ((out, .list results) :: held)).seen state.objects))
    (is : asked[results.length]? = some type) (hx : Held ((s.by ((out, .list results) :: held)).seen state.objects) type x) (fits : Fit world types' 0 type) :
    Calls exported (key% "hypothesis (Checker, text, Term) -> Term") [.object s.checker, .text name, x] state (ComesBeside world types' s ((out, .list results) :: held) state fun types'' objects value => Chains types (Supposes asked) Varies (results ++ [value]) types'' objects) := by
  refine (Beside.supposes name h hx fits).beside_so fun types2 objects2 value grown sees given => ?_
  obtain ⟨id, new, varies, known⟩ := given
  exact Chains.next (holds := Varies) (fun sees is => is.seen sees) told sees ⟨type, is, grown, new, known⟩ varies
theorem types_added_goes {all : List WrittenType} {items : List Value} {list : Nat} {state : State} (h : Beside world types s held state.objects) (there : ((s.by held).seen state.objects)[list]? = some (.list items))
    (each : ∀ (place : Nat) item, items[place]? = some item → ∃ type, all[place]? = some type ∧ WritesType ((s.by held).seen state.objects) type item) (long : items.length = all.length) (fits : ∀ type ∈ all, Fit world types 0 type.type) :
    Calls exported (key% "map (list<BlockType>, (BlockType) -> Term) -> list<Term>") [.object list, .function (key% "λ (fn λ<Checker>, BlockType) -> Term" ∈ "making (Environment, InductiveFacts) -> Making") [(variable% "c" ∈ "making (Environment, InductiveFacts) -> Making", .object s.checker)]] state
      (ComesBeside world types s held state fun types' objects value => ∃ keys out results, value = .object out ∧ objects[out]? = some (.list results) ∧ results.length = keys.length ∧ keys.length = all.length ∧ Chained types (Supposes (all.map (·.type))) keys types' ∧
        ∀ (place : Nat) key, keys[place]? = some key → ∃ item, results[place]? = some item ∧ Varies objects key item) := by
  refine Calls.beside_so (types_supposed_as (depth := 0) (Chains types (Supposes (all.map (·.type))) Varies) (Chains.lasts (holds := Varies) fun sees is => is.seen sees) (state := state) (by exact h) (by exact there) Chains.begins ?_) ?_
  · rintro out results item types1 ⟨locals, _, _, _⟩ at_ h1 rfl rfl ⟨more, rfl⟩ sees told
    obtain ⟨type, type_is, address, name, x, cases_, rfl, there1, hx, -⟩ := each _ _ at_
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is (hide_sees (sees there1 (by nofun)) (by nofun)), List.lookup]
    ending supposed_goes (state := State.mk _ _ _ _) (by exact h1) told (by simp [type_is]) (hx.seen sees) ((fits type (List.mem_of_getElem? type_is)).later more)
    rintro value _ ⟨types2, objects2, rfl, since2, h2, told⟩
    exact ⟨types2, objects2, rfl, since2, h2, told⟩
  · rintro types1 objects1 value _ _ ⟨out, results, rfl, there1, long1, keys, chain, long2, holds⟩
    exact ⟨keys, out, results, rfl, there1, long2, by omega, chain, holds⟩
theorem cases_added_goes {all : List Term} {list : Value} {state : State} (h : Beside world types s held state.objects) (writes : Each ((s.by held).seen state.objects) (WritesCase ((s.by held).seen state.objects)) all list) (fits : ∀ case ∈ all, Fit world types 0 case) :
    Calls exported (key% "map (list<WrittenCase>, (WrittenCase) -> Term) -> list<Term>") [list, .function (key% "λ (fn λ<Checker>, WrittenCase) -> Term" ∈ "making (Environment, InductiveFacts) -> Making") [(variable% "c" ∈ "making (Environment, InductiveFacts) -> Making", .object s.checker)]] state
      (ComesBeside world types s held state fun types' objects value => ∃ keys out results, value = .object out ∧ objects[out]? = some (.list results) ∧ results.length = keys.length ∧ keys.length = all.length ∧ Chained types (Supposes all) keys types' ∧
        ∀ (place : Nat) key, keys[place]? = some key → ∃ item, results[place]? = some item ∧ Varies objects key item) := by
  obtain ⟨list, items, rfl, there, long, each⟩ := writes
  refine Calls.beside_so (cases_supposed_as (depth := 0) (Chains types (Supposes all) Varies) (Chains.lasts (holds := Varies) fun sees is => is.seen sees) (state := state) (by exact h) (by exact there) Chains.begins ?_) ?_
  · rintro out results item types1 ⟨locals, _, _, _⟩ at_ h1 rfl rfl ⟨more, rfl⟩ sees told
    have few : results.length < all.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
    have case_is := List.getElem?_eq_getElem few
    generalize all[results.length] = case at case_is
    obtain ⟨_, at_other, address, name, x, rfl, there1, hx⟩ := each _ _ case_is
    cases at_.symm.trans at_other
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is (hide_sees (sees there1 (by nofun)) (by nofun)), List.lookup]
    ending supposed_goes (state := State.mk _ _ _ _) (by exact h1) told case_is (hx.seen sees) ((fits case (List.mem_of_getElem? case_is)).later more)
    rintro value _ ⟨types2, objects2, rfl, since2, h2, told⟩
    exact ⟨types2, objects2, rfl, since2, h2, told⟩
  · rintro types1 objects1 value _ _ ⟨out, results, rfl, there1, long1, keys, chain, long2, holds⟩
    exact ⟨keys, out, results, rfl, there1, long2, by omega, chain, holds⟩
rests_on types_added_goes
rests_on cases_added_goes
end Language.Kernel
