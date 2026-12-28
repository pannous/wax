/- A block with each of its cases turned into another: the kernel's `cases_mapped`, and `types_given`, a case read over terms for the block's types. -/
import varied
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site}

list_maps written_cases case_list "WrittenCase" case_list "WrittenCase"
list_words written_family_list "BlockType"
list_maps written_types family_list "BlockType" written_family_list "BlockType"

def WrittenType.turned (g : Term → Term) (type : WrittenType) : WrittenType := { type with cases := type.cases.map g }
def WrittenBlock.turned (g : Term → Term) (block : WrittenBlock) : WrittenBlock := { block with types := block.types.map (·.turned g) }

/-- What is told of the results of a map so far: each of its own item. -/
def Itemwise {α : Type} (all : List α) (holds : α → List Object → Value → Prop) (results : List Value) (_ : List Term) (objects : List Object) : Prop :=
  ∀ (place : Nat) value, results[place]? = some value → ∃ one, all[place]? = some one ∧ holds one objects value
theorem Itemwise.lasts {α : Type} {all : List α} {holds : α → List Object → Value → Prop} (seen : ∀ {one objects others value}, Sees objects others → holds one objects value → holds one others value) : Lasting (Itemwise all holds) :=
  fun _ sees told place value at_ => let ⟨one, is, held⟩ := told place value at_; ⟨one, is, seen sees held⟩
theorem Itemwise.next {α : Type} {all : List α} {holds : α → List Object → Value → Prop} (seen : ∀ {one objects others value}, Sees objects others → holds one objects value → holds one others value) {results : List Value} {types types' : List Term}
    {objects objects' : List Object} {value : Value} {one : α} (h : Itemwise all holds results types objects) (sees : Sees objects objects') (at_ : all[results.length]? = some one) (is : holds one objects' value) : Itemwise all holds (results ++ [value]) types' objects' := by
  intro place other at_other
  rcases Nat.lt_or_ge place results.length with low | high
  · rw [List.getElem?_append_left low] at at_other
    let ⟨one, is, held⟩ := h place other at_other; exact ⟨one, is, seen sees held⟩
  · have low := (List.getElem?_eq_some_iff.mp at_other).1
    obtain rfl : place = results.length := by simp at low; omega
    obtain rfl : value = other := by simpa using at_other
    exact ⟨one, at_, is⟩
theorem Itemwise.each {α β : Type} {all : List α} {holds : α → List Object → Value → Prop} {results : List Value} {objects : List Object} {out : Nat} (g : α → β) {holds' : β → Value → Prop} (h : Itemwise all holds results types objects)
    (there : objects[out]? = some (.list results)) (long : results.length = all.length) (turns : ∀ one value, holds one objects value → holds' (g one) value) : Each objects holds' (all.map g) (.object out) := by
  refine ⟨out, results, rfl, there, by simp [long], fun place one at_ => ?_⟩
  obtain ⟨before, is, rfl⟩ : ∃ before, all[place]? = some before ∧ g before = one := by simpa using at_
  have low : place < results.length := by rw [long]; exact (List.getElem?_eq_some_iff.mp is).1
  obtain ⟨other, is', held⟩ := h place _ (List.getElem?_eq_getElem low)
  cases is.symm.trans is'
  exact ⟨_, List.getElem?_eq_getElem low, turns _ _ held⟩

/-- What the function asked of each case has to do, wherever it is asked. -/
def Turns (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (state : State) (g : Term → Term) (cases : List Term) (key : String) (caught : List (String × Value)) : Prop :=
  ∀ case ∈ cases, ∀ (x : Value) (types' : List Term) (news : List (Nat × Object)) (now : State), Beside world types' s (news ++ held) now.objects → now.globals = state.globals → now.world = state.world →
    (∃ more, types' = types ++ more) → Sees ((s.by held).seen state.objects) ((s.by (news ++ held)).seen now.objects) → Held ((s.by (news ++ held)).seen now.objects) case x →
    Calls exported key [x] now (ComesBeside world types' s (news ++ held) now fun _ objects value => Held objects (g case) value) caught

macro "each_type% " : term => `(key% "λ (fn λ<(Term) -> Term>, BlockType) -> BlockType")
macro "each_case% " : term => `(key% "λ (fn λ<(Term) -> Term>, WrittenCase) -> WrittenCase" ∈ "λ (fn λ<(Term) -> Term>, BlockType) -> BlockType")
macro "mapped% " : term => `(variable% "mapped" ∈ "cases_mapped (InductiveBlock, (Term) -> Term) -> InductiveBlock")
/-- One case. -/
theorem case_mapped_goes {g : Term → Term} {held : List (Nat × Object)} {key : String} {caught : List (String × Value)} {case : Term} {c : Value} {state : State} (writes : WritesCase ((s.by held).seen state.objects) case c)
    (asks : ∀ (x : Value) (now : State), now.objects = state.objects → now.globals = state.globals → now.world = state.world → Held ((s.by held).seen state.objects) case x → Calls exported key [x] now (ComesBeside world types s held now fun _ objects value => Held objects (g case) value) caught) :
    Calls exported each_case% [c] state (ComesBeside world types s held state fun _ objects value => WritesCase objects (g case) value) [(mapped%, .function key caught)] := by
  have made (a b : Value) (state : State) (post : Post) : Calls exported (key% "WrittenCase (text, Term) -> WrittenCase") [a, b] state post ↔
      post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "WrittenCase" [("name", a), ("type", b)]] } := by
    refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    body_does
  obtain ⟨address, name, x, rfl, there, hx⟩ := writes
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [fun name locals => part_is (hide_sees there (by nofun)) (State.mk locals state.globals state.objects state.world) name rfl, List.lookup]
  refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
  onward asks x _ (by rfl) (by rfl) (by rfl) (by exact hx)
  rintro value _ ⟨types1, objects1, rfl, since1, h1, is⟩
  straight [↓made]
  obtain ⟨since2, h2⟩ := h1.makes [.record "WrittenCase" [("name", .text name), ("type", value)]]
  exact ⟨types1, since1.then since2, h2, objects1.length, name, value, rfl, h1.stands.sees_new (Nat.le_refl _) (by simp), is.seen since2.sees⟩
/-- One type: its name and header stay, each of its cases is turned. -/
theorem type_mapped_goes {g : Term → Term} {held : List (Nat × Object)} {key : String} {caught : List (String × Value)} {type : WrittenType} {v : Value} {state : State} (h : Beside world types s held state.objects) (writes : WritesType ((s.by held).seen state.objects) type v)
    (asks : Turns world types s held state g type.cases key caught) :
    Calls exported each_type% [v] state (ComesBeside world types s held state fun _ objects value => WritesType objects (type.turned g) value) [(mapped%, .function key caught)] := by
  have made (a b c : Value) (state : State) (post : Post) : Calls exported (key% "BlockType (text, Term, list<WrittenCase>) -> BlockType") [a, b, c] state post ↔
      post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "BlockType" [("name", a), ("type", b), ("cases", c)]] } := by
    refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    body_does
  obtain ⟨address, name, x, _, rfl, there, hx, list, items, rfl, listed, long, each⟩ := writes
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [fun name locals => part_is (hide_sees there (by nofun)) (State.mk locals state.globals state.objects state.world) name rfl, List.lookup]
  onward written_cases (depth := 0) (state := State.mk _ _ _ _) (Itemwise type.cases fun case objects value => WritesCase objects (g case) value) (.lasts fun sees is => is.seen sees) (by exact h) (by exact listed) (by intro place value at_; simp at at_) (by
    rintro out results item types1 now at_ h1 globals_ world_ grown sees told
    have few : results.length < type.cases.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
    have case_is := List.getElem?_eq_getElem few
    generalize type.cases[results.length] = case at case_is
    obtain ⟨other, at_other, writes⟩ := each results.length _ case_is
    cases at_.symm.trans at_other
    refine (case_mapped_goes (writes.seen sees) fun x now' objects_ globals_' world_' hx => ?_).beside_so fun types2 objects2 value _ sees2 is => told.next (fun sees is => is.seen sees) sees2 case_is is
    have := asks case (List.mem_of_getElem? case_is) x types1 [_] now' (by rw [objects_]; exact h1) (globals_'.trans globals_) (world_'.trans world_) grown (by rw [objects_]; exact sees) (by rw [objects_]; exact hx)
    exact this)
  rintro value _ ⟨types1, objects1, rfl, since1, h1, out, results, rfl, out_there, count, told⟩
  straight [fun name locals => part_is (hide_sees (since1.sees there (by nofun)) (by nofun)) (State.mk locals state.globals objects1 state.world) name rfl, List.lookup, ↓made]
  obtain ⟨since2, h2⟩ := h1.makes [.record "BlockType" [("name", .text name), ("type", x), ("cases", .object out)]]
  have record_ := h1.stands.sees_new (more := [.record "BlockType" [("name", .text name), ("type", x), ("cases", .object out)]]) (object := .record "BlockType" [("name", .text name), ("type", x), ("cases", .object out)]) (Nat.le_refl _) (by simp)
  refine ⟨types1, since1.then since2, h2, ⟨objects1.length, name, x, .object out, rfl, record_, hx.seen (since1.then since2).sees, ?_⟩⟩
  exact (told.each g out_there (by omega) (fun case value is => is.seen since2.sees)).seen since2.sees fun _ _ is => is
rests_on type_mapped_goes
/-- The levels a block is declared at, as its record holds them. -/
def Levelled (objects : List Object) (levels value : Value) : Prop := ∃ address fields, value = .object address ∧ objects[address]? = some (.record "InductiveBlock" fields) ∧ fields.lookup "levels" = some levels
theorem Levelled.seen {objects others : List Object} {levels value : Value} (sees : Sees objects others) (h : Levelled objects levels value) : Levelled others levels value := let ⟨address, fields, is, there, at_⟩ := h; ⟨address, fields, is, sees there (by nofun), at_⟩
/-- The block: each of its types. -/
theorem cases_mapped_goes {g : Term → Term} {held : List (Nat × Object)} {key : String} {caught : List (String × Value)} {block : WrittenBlock} {w : Value} {state : State} (h : Beside world types s held state.objects) (writes : Writes ((s.by held).seen state.objects) block w)
    (asks : ∀ type ∈ block.types, Turns world types s held state g type.cases key caught) :
    Calls exported (key% "cases_mapped (InductiveBlock, (Term) -> Term) -> InductiveBlock") [w, .function key caught] state (ComesBeside world types s held state fun _ objects value => Writes objects (block.turned g) value ∧ ∀ levels, Levelled ((s.by held).seen state.objects) levels w → Levelled objects levels value) := by
  have made (a b c : Value) (state : State) (post : Post) : Calls exported (key% "InductiveBlock (list<text>, int, list<BlockType>) -> InductiveBlock") [a, b, c] state post ↔
      post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "InductiveBlock" [("levels", a), ("parameters", b), ("types", c)]] } := by
    refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    body_does
  obtain ⟨address, levels, _, rfl, there, list, items, rfl, listed, long, each⟩ := writes
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [fun name locals => part_is (hide_sees there (by nofun)) (State.mk locals state.globals state.objects state.world) name rfl, List.lookup]
  onward written_types (depth := 0) (state := State.mk _ _ _ _) (Itemwise block.types fun type objects value => WritesType objects (type.turned g) value)
    (.lasts fun sees is => is.seen sees) (by exact h) (by exact listed) (by intro place value at_; simp at at_) (by
    rintro out results item types1 now at_ h1 globals_ world_ grown sees told
    have few : results.length < block.types.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
    have type_is := List.getElem?_eq_getElem few
    generalize block.types[results.length] = type at type_is
    obtain ⟨other, at_other, writes⟩ := each results.length _ type_is
    cases at_.symm.trans at_other
    refine (type_mapped_goes h1 (writes.seen sees) fun case among_ x types2 news now' h2 globals_' world_' grown' sees' hx => ?_).beside_so fun types2 objects2 value _ sees2 is =>
      told.next (fun sees is => is.seen sees) sees2 type_is is
    have := asks type (List.mem_of_getElem? type_is) case among_ x types2 (news ++ [_]) now' (by rw [List.append_assoc]; exact h2) (globals_'.trans globals_) (world_'.trans world_) (let ⟨a, is⟩ := grown; let ⟨b, is'⟩ := grown'; ⟨a ++ b, by rw [is', is, List.append_assoc]⟩)
      (by rw [List.append_assoc]; exact sees.then sees') (by rw [List.append_assoc]; exact hx)
    rw [List.append_assoc] at this
    exact this)
  rintro value _ ⟨types1, objects1, rfl, since1, h1, out, results, rfl, out_there, count, told⟩
  straight [fun name locals => part_is (hide_sees (since1.sees there (by nofun)) (by nofun)) (State.mk locals state.globals objects1 state.world) name rfl, List.lookup, ↓made]
  have record_ := h1.stands.sees_new (more := [.record "InductiveBlock" [("levels", levels), ("parameters", .int block.parameters), ("types", .object out)]]) (object := .record "InductiveBlock" [("levels", levels), ("parameters", .int block.parameters), ("types", .object out)]) (Nat.le_refl _) (by simp)
  obtain ⟨since2, h2⟩ := h1.makes [.record "InductiveBlock" [("levels", levels), ("parameters", .int block.parameters), ("types", .object out)]]
  refine ⟨types1, since1.then since2, h2, ⟨objects1.length, levels, .object out, rfl, record_, ?_⟩, fun levels' ⟨_, _, same, there', at_⟩ => by cases same; cases there.symm.trans there'; exact ⟨_, _, rfl, record_, at_⟩⟩
  exact (told.each (fun type : WrittenType => type.turned g) out_there (by omega) (fun type value is => is.seen since2.sees)).seen since2.sees fun _ _ is => is
rests_on cases_mapped_goes
/-- A function type given its first arguments, beside objects that change. -/
theorem Beside.given_all {callee : Term} {values : List Term} {c list : Value} {held : List (Nat × Object)} {state : State} (h : Beside world types s held state.objects) (closed : ∀ value ∈ values, value.loose = 0)
    (hc : Held ((s.by held).seen state.objects) callee c) (hv : AllHeld ((s.by held).seen state.objects) values list) :
    Calls exported (key% "after_arguments (Term, list<Term>) -> Term") [c, list] state (ComesBeside world types s held state fun _ objects made => Held objects ((callee.under values.length).placed values 0) made) :=
  h.goes fun places stands sees => stands.makes (after_arguments_is (state.hiding (s.with places).own) closed (hc.seen sees) (hv.seen sees)) fun sees held => held.seen sees
/-- A term is read over what a list holds, whatever was made since. -/
def Fills (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (state : State) (values : List Term) (list : Value) : Prop :=
  ∀ (callee : Term) (c : Value) (types' : List Term) (news : List (Nat × Object)) (now : State), 0 < values.length → Beside world types' s (news ++ held) now.objects → Sees ((s.by held).seen state.objects) ((s.by (news ++ held)).seen now.objects) → Held ((s.by (news ++ held)).seen now.objects) callee c →
    Calls exported (key% "after_arguments (Term, list<Term>) -> Term") [c, list] now (ComesBeside world types' s (news ++ held) now fun _ objects made => Held objects ((callee.under values.length).placed values 0) made)
theorem AllHeld.fills {values : List Term} {list : Value} {held : List (Nat × Object)} {state : State} (closed : ∀ value ∈ values, value.loose = 0) (hv : AllHeld ((s.by held).seen state.objects) values list) : Fills world types s held state values list :=
  fun _ _ _ _ _ _ h sees hc => h.given_all closed hc (hv.seen sees)
/-- A term keeps none of its parts in a list of objects, so it is one where such a list is hidden. -/
theorem Held.aside {objects others : List Object} {term : Term} {value : Value} (sees : ∀ {address : Nat} {object : Object}, objects[address]? = some object → object ≠ .hidden → (∀ first rest, object ≠ .list (.object first :: rest)) → others[address]? = some object) (h : Held objects term value) : Held others term value := by
  have levels {list : Nat} {levels : List Level} (there : objects[list]? = some (.list (levels.map Level.held))) := sees there (by nofun) (by rintro first rest is; cases levels with | nil => cases is | cons level _ => cases level <;> simp [Level.held] at is)
  have limbs {list : Nat} {limbs : List Int} (there : objects[list]? = some (.list (limbs.map .int))) := sees there (by nofun) (by rintro first rest is; cases limbs <;> simp at is)
  induction term generalizing value with
  | bound | free | sort | numeral | quoted => obtain ⟨a, s, n, rfl, there, h⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun) (by nofun), h⟩
  | constant => obtain ⟨a, s, n, rfl, there, name, list, h, items⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun) (by nofun), name, list, h, levels items⟩
  | large => obtain ⟨a, s, n, rfl, there, number, list, h, record, items⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun) (by nofun), number, list, h, sees record (by nofun) (by nofun), limbs items⟩
  | projection _ _ _ ih =>
    obtain ⟨a, s, n, rfl, there, x, y, h, ⟨owner, name, list, hash, among, rfl, record, items⟩, hy⟩ := Held.is.mp h
    exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun) (by nofun), _, y, h, ⟨owner, name, list, hash, among, rfl, sees record (by nofun) (by nofun), levels items⟩, ih hy⟩
  | apply _ _ ih jh => obtain ⟨a, s, n, rfl, there, x, y, h, hx, hy⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun) (by nofun), x, y, h, ih hx, jh hy⟩
  | lambda _ _ ih jh | pi _ _ ih jh => obtain ⟨a, s, n, rfl, there, b, x, y, h, hx, hy⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun) (by nofun), b, x, y, h, ih hx, jh hy⟩
  | letIn _ _ _ ih jh kh => obtain ⟨a, s, n, rfl, there, b, x, y, z, h, hx, hy, hz⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun) (by nofun), b, x, y, z, h, ih hx, jh hy, kh hz⟩
/-- The variables of a list that changes later fill a term too, and the term made holds nothing of the list. -/
theorem variables_fill {keys : List Int} {items : List Value} {T : Nat} {held : List (Nat × Object)} {state : State} (long : items.length = keys.length)
    (each : ∀ (place : Nat) key, keys[place]? = some key → ∃ item, items[place]? = some item ∧ Varies ((s.by ((T, .list items) :: held)).seen state.objects) key item) : Fills world types s ((T, .list items) :: held) state (keys.map .free) (.object T) := by
  intro callee c types' news now some_ h sees hc
  let own := (s.by (news ++ (T, .list items) :: held)).own
  let open_ (address : Nat) : Bool := own address && address != T
  have there : now.objects[T]? = some (.list items) := h.is (by simp)
  have shows : Sees (hide own now.objects) (hide open_ now.objects) := fun at_ shown => let ⟨out, is⟩ := hidden_at at_ shown; shown_at is (by simp [open_, out])
  have varied : AllHeld (hide open_ now.objects) (keys.map .free) (.object T) := by
    refine ⟨T, items, rfl, shown_at there (by simp [open_]), by simpa using long, fun place term is => ?_⟩
    rw [List.getElem?_map, Option.map_eq_some_iff] at is
    obtain ⟨key, is, rfl⟩ := is
    obtain ⟨item, at_, varies⟩ := each place key is
    exact ⟨item, at_, (varies.seen (sees.then shows)).held⟩
  refine (Calls.among (after_arguments_is (now.hiding open_) (by simp [Term.loose]) (hc.seen shows) varied) (fun sees held => held.seen sees) fun address is => ?_).then ?_
  · exact h.stands.checking.inside address ((Site.own_is).mp (by simp only [open_, Bool.and_eq_true] at is; exact is.1))
  rintro _ _ ⟨value, more, rfl, rfl, is⟩
  obtain ⟨since, still⟩ := h.makes more
  refine ⟨types', _, rfl, since, still, Held.aside ?_ is⟩
  intro address object at_ shown no
  obtain ⟨out, at'⟩ := hidden_at at_ shown
  refine shown_at at' ?_
  rcases Nat.decEq address T with other | rfl
  · simpa [open_, other] using out
  · obtain rfl : object = .list items := Option.some.inj (at'.symm.trans (still.is (place := address) (object := .list items) (by simp)))
    obtain ⟨item, item_at, _, rfl, _⟩ := each 0 _ (List.getElem?_eq_getElem (by simpa using some_))
    cases items with
    | nil => simp at item_at
    | cons first rest => obtain rfl : first = _ := by simpa using item_at
                         exact absurd rfl (no _ _)
/-- A case read over terms for the block's types. -/
theorem types_given_goes {given : List Term} {held : List (Nat × Object)} {block : WrittenBlock} {w list : Value} {state : State} (h : Beside world types s held state.objects) (writes : Writes ((s.by held).seen state.objects) block w)
    (fills : Fills world types s held state given list) (long : given.length = block.types.length) :
    Calls exported (key% "types_given (InductiveBlock, list<Term>) -> InductiveBlock") [w, list] state (ComesBeside world types s held state fun _ objects value => Writes objects (block.turned (block.given · given)) value ∧ ∀ levels, Levelled ((s.by held).seen state.objects) levels w → Levelled objects levels value) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  ending cases_mapped_goes (g := (block.given · given)) (state := State.mk _ _ _ _) h writes (by
    rintro type among case - x types' news ⟨locals, _, _, _⟩ h' rfl rfl grown sees hx
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    ending fills case x _ _ (State.mk _ _ _ _) (by rw [long]; exact List.length_pos_of_mem among) h' (by exact sees) (by exact hx)
    rintro value _ ⟨types1, objects1, rfl, since1, h1, is⟩
    exact ⟨types1, objects1, rfl, since1, h1, by rw [long] at is; exact is⟩)
  rintro value _ ⟨types1, objects1, rfl, since1, h1, is⟩
  exact ⟨types1, objects1, rfl, since1, h1, is⟩
rests_on types_given_goes
rests_on variables_fill
end Language.Kernel
