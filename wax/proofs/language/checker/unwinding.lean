/- A block with nested types as a plain one: `unnested` (wax/kernel/nested.wax). -/
import restating
import joined_lists
import given_types
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)} {objects : List Object} {nesting : Nesting} {block : WrittenBlock} {plain : List WrittenType} {done : Nat} {u : Nat} {w p : Value} {T C A : Nat}

/-! ### One added type more is read -/

theorem frees_over {function : Bool} {body : Term} {id : Int} {entered : List (Int × Term)} (at_ : id ∈ (Term.over function entered body).frees) : id ∈ body.frees ∨ ∃ one ∈ entered, id ∈ one.2.frees := by
  induction entered with
  | nil => exact .inl at_
  | cons one rest ih =>
    have : id ∈ one.2.frees ∨ id ∈ ((Term.over function rest body).enclosed one.1 false 0).frees := by cases function <;> simpa [Term.over, Term.frees] using at_
    rcases this with is | is
    · exact .inr ⟨one, List.mem_cons_self, is⟩
    · exact (ih (frees_enclosed is).1).imp_right fun ⟨other, among, is⟩ => ⟨other, List.mem_cons_of_mem _ among, is⟩
/-- The cases of an added type that is not yet read are its container's, so they name no more than that does. -/
theorem Nesting.Stood.unread (h : nesting.Stood world types block plain done) (whole : world.Whole) {type : WrittenType} (at_ : plain[done]? = some type) : ∀ case ∈ type.cases, nesting.Raw case := by
  intro case among key named is
  obtain ⟨one, one_at⟩ : ∃ one, nesting.added[done]? = some one := ⟨_, List.getElem?_eq_getElem (by rw [← h.count]; exact (List.getElem?_eq_some_iff.mp at_).1)⟩
  obtain ⟨id, levels, args, owner, family, declared, container, -, -, -, -, -, long, each⟩ := (h.copies done one type one_at at_).2
  obtain ⟨place, case_at⟩ := List.getElem?_of_mem among
  obtain ⟨old, old_at⟩ : ∃ old, family.cases[place]? = some old := ⟨_, List.getElem?_eq_getElem (by rw [← long]; exact (List.getElem?_eq_some_iff.mp case_at).1)⟩
  obtain ⟨made, declares, -, raw⟩ := each place old case old_at case_at
  rw [raw (Nat.lt_irrefl _)] at named
  rcases frees_over named with named | ⟨parameter, inside, named⟩
  · rcases frees_placed_all named with named | ⟨arg, inside, named⟩
    · have named := frees_under named
      rw [frees_given] at named
      obtain ⟨_, known⟩ := (whole.types _ _ declares).known _ named
      simp [typedBy] at known
    · exact h.raw one (List.mem_append_right _ (List.mem_of_getElem? one_at)) key (by rw [container]; exact frees_applied.mpr (.inr ⟨arg, inside, named⟩)) is
  · exact h.raw parameter (List.mem_append_left _ inside) key named is
rests_on Nesting.Stood.unread

/-- The next added type with its cases restated in its place. -/
theorem Nesting.Stood.read (h : nesting.Stood world types block plain done) {one : Int × Term} {type new : WrittenType} (at_ : nesting.added[done]? = some one) (raw : nesting.Copies world (typedBy types) (done < done) one.2 type)
    (typed : typedBy types one.1 = some type.type) (restated : RestatedType nesting (typedBy types) type new) (fits : (familyKind world).fits types new) : nesting.Stood world types block (plain.set done new) (done + 1) where
  parameters := h.parameters
  long := h.long
  filled := h.filled
  headers := h.headers
  count := by simpa using h.count
  contains := h.contains
  raw := h.raw
  apart := h.apart
  copies := fun place other type' at_' at_type => by
    by_cases is : place = done
    · subst is
      cases at_.symm.trans at_'
      obtain rfl : new = type' := by
        have low := (List.getElem?_eq_some_iff.mp at_type).1
        simpa [List.getElem?_set, show place < plain.length by simpa using low] using at_type
      obtain ⟨id, levels, args, owner, family, declared, is, known, among, own, declares, header, long, each⟩ := raw
      obtain ⟨header', long', each'⟩ := restated
      refine ⟨by rw [header']; exact typed, id, levels, args, owner, family, declared, is, known, among, own, declares, header'.trans header, long'.trans long, fun at_case case written case_is written_is => ?_⟩
      obtain ⟨before, before_is⟩ : ∃ before, type.cases[at_case]? = some before := ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp written_is).1; omega)⟩
      obtain ⟨made, declares, -, raw⟩ := each at_case case before case_is before_is
      exact ⟨made, declares, raw (Nat.lt_irrefl _) ▸ each' at_case before written before_is written_is, fun no => absurd (Nat.lt_succ_self _) no⟩
    · rw [List.getElem?_set_ne (by omega)] at at_type
      have := h.copies place other type' at_' at_type
      rwa [show (place < done + 1) = (place < done) from propext (by omega)]
  fits := fun type' among => by
    rcases List.mem_or_eq_of_mem_set among with among | rfl
    · exact h.fits type' among
    · exact fits
rests_on Nesting.Stood.read

/-! ### What is made -/

theorem unnesting_made (a b c d e f : Value) (state : State) (post : Post) : Calls exported (key% "Unnesting (Checker, InductiveBlock, list<Term>, list<Term>, list<Term>, list<BlockType>) -> Unnesting") [a, b, c, d, e, f] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Unnesting" [("c", a), ("block", b), ("parameters", c), ("types", d), ("containers", e), ("added", f)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
theorem plain_block_made (a b c : Value) (state : State) (post : Post) : Calls exported (key% "InductiveBlock (list<text>, int, list<BlockType>) -> InductiveBlock") [a, b, c] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "InductiveBlock" [("levels", a), ("parameters", b), ("types", c)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
theorem unnested_made (a b c : Value) (state : State) (post : Post) : Calls exported (key% "Unnested (InductiveBlock, list<Term>, list<Term>) -> Unnested") [a, b, c] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Unnested" [("block", a), ("types", b), ("nested", c)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
list_joined block_type_list "BlockType"
list_set block_type_list "BlockType"
list_maps containers_closed term_list "Term" term_list "Term" followed

/-! ### The nesting as it begins -/

macro "unnests% " : term => `(key% "unnested (Checker, InductiveBlock, list<Term>, list<Term>) -> Unnested")
macro "unnest% " name:str : term => `(variable% $name ∈ "unnested (Checker, InductiveBlock, list<Term>, list<Term>) -> Unnested")
/-- Its record and the lists it adds to are new. -/
theorem Undone.begins {variables : List Value} (h : Beside world types s ((T, .list variables) :: held) objects) {parameters : List (Int × Term)} {keys : List Int} (written : Writes ((s.by ((T, .list variables) :: held)).seen objects) block w)
    (parameters_ : Variables ((s.by ((T, .list variables) :: held)).seen objects) (parameters.map (·.1)) p) (long : variables.length = keys.length) (each : ∀ (place : Nat) key, keys[place]? = some key → ∃ item, variables[place]? = some item ∧ Varies ((s.by ((T, .list variables) :: held)).seen objects) key item)
    (stood : (Nesting.mk parameters keys []).Stood world types block [] 0) {C A u : Nat} (C_is : C = objects.length) (A_is : A = objects.length + 1) (u_is : u = objects.length + 2) {record : Object} (record_is : record = .record "Unnesting" [("c", .object s.checker), ("block", w), ("parameters", p), ("types", .object T), ("containers", .object C), ("added", .object A)]) :
    let held' := (C, .list []) :: (u, record) :: (A, .list []) :: (T, .list variables) :: held
    let objects' := objects ++ [.list [], .list [], record]
    Beside world types s held' objects' ∧ Sees ((s.by ((T, .list variables) :: held)).seen objects) ((s.by held').seen objects') ∧ Undone world types s held' ((s.by held').seen objects') ⟨parameters, keys, []⟩ block [] 0 u w p T C A := by
  intro held' objects'
  have low : T < objects.length := (List.getElem?_eq_some_iff.mp (h.is List.mem_cons_self)).1
  have h1 := h.more [.list []] (place := C) (object := .list []) (by omega) (by simp [C_is]) (by nofun)
  have h2 := h1.more [.list []] (place := A) (object := .list []) (by simp [A_is]) (by simp [A_is]) (by nofun)
  have h3 := h2.more [record] (place := u) (object := record) (by simp [u_is]) (by simp [u_is]) (by rw [record_is]; nofun)
  have three : objects ++ [.list []] ++ [.list []] ++ [record] = objects' := by simp [objects']
  rw [three] at h3
  have apart := h3.stands.checking.apart
  rw [Site.by, Site.with_owned, List.nodup_append] at apart
  have h4 : Beside world types s held' objects' := h3.fewer (fun one is => by simp only [held', List.mem_cons] at is ⊢; grind) (by
    have apart := apart.2.1
    simp only [held', List.map_cons, List.nodup_cons, List.mem_cons, not_or] at apart ⊢
    grind)
  have sees : Sees ((s.by ((T, .list variables) :: held)).seen objects) ((s.by held').seen objects') := Site.with_more (news := [C, u, A]) (by simp; omega) _
  refine ⟨h4, sees, ⟨⟨_, by rw [← record_is]; exact List.mem_cons_of_mem _ List.mem_cons_self, fun name => rfl⟩, parameters_.seen sees, variables, by simp [held'], by simpa [Nesting.keys] using long, fun place key at_ => ?_⟩, written.seen sees, ⟨[], by simp [held'], rfl, by simp⟩, ⟨[], by simp [held'], rfl, by simp⟩, ?_, stood⟩
  · obtain ⟨item, is, varies⟩ := each place key (by simpa [Nesting.keys] using at_)
    exact ⟨item, is, varies.seen sees⟩
  · simp; omega
rests_on Undone.begins

/-! ### Changes that end -/

/-- What stays the same beside is among all that stays once it is no longer told apart. -/
theorem Since.unhides {news : List (Nat × Object)} {after last : List Object} (before : Beside world types s (news ++ held) after) (next : Since world types (s.by (news ++ held)) after types' last) (then_ : Beside world types' s (news ++ held) last) : Since world types (s.by held) after types' last := by
  refine ⟨next.1, fun {address object} there shown => ?_, then_.drops.stands⟩
  by_cases new : address ∈ news.map (·.1)
  · obtain ⟨⟨_, other⟩, among_, rfl⟩ := List.mem_map.mp new
    have old := before.outside among_
    cases old.symm.trans there
    exact then_.outside among_
  · refine Site.with_sees (fun _ is => by rw [List.map_append]; exact List.mem_append_right _ is) (next.sees (?_ : ((s.by (news ++ held)).seen after)[address]? = some object) shown) shown
    simp only [Site.seen, hide, List.getElem?_mapIdx, Option.map_eq_some_iff] at there ⊢
    obtain ⟨object', at_, is⟩ := there
    refine ⟨object', at_, ?_⟩
    have same : (s.by (news ++ held)).own address = (s.by held).own address := by
      rw [Bool.eq_iff_iff, Site.own_is, Site.own_is, Site.by, Site.by, Site.with_owned, Site.with_owned (places := held.map Prod.fst), List.map_append]
      simp only [List.mem_append]
      exact ⟨fun is => is.imp_right fun is => is.resolve_left new, fun is => is.imp_right .inr⟩
    rw [same]; exact is
theorem Only.ahead {places : List Nat} {news held held' : List (Nat × Object)} (h : Only places (news ++ held) held') (apart : ∀ one ∈ held, one.1 ∉ places) : ∃ news', news'.map (·.1) = news.map (·.1) ∧ held' = news' ++ held := by
  obtain ⟨f, keeps, rfl⟩ := h
  refine ⟨news.map fun one => (one.1, f one), by simp, ?_⟩
  rw [List.map_append]; congr 1
  exact (List.map_congr_left (f := fun one : Nat × Object => (one.1, f one)) (g := id) fun one among => Prod.ext rfl (keeps one (apart one among))).trans (List.map_id _)
theorem Matched.append {α : Type} {holds : α → Value → Prop} {all others : List α} {items more : List Value} (h : Matched holds all items) (g : Matched holds others more) : Matched holds (all ++ others) (items ++ more) := by
  refine ⟨by simp [h.1, g.1], fun place one at_ => ?_⟩
  rcases Nat.lt_or_ge place all.length with low | high
  · rw [List.getElem?_append_left low] at at_
    rw [List.getElem?_append_left (by rw [h.1]; exact low)]; exact h.2 place one at_
  · rw [List.getElem?_append_right high] at at_
    rw [List.getElem?_append_right (by rw [h.1]; exact high), h.1]; exact g.2 _ one at_
theorem Matched.set {α : Type} {holds : α → Value → Prop} {all : List α} {items : List Value} {place : Nat} {new : α} {value : Value} (h : Matched holds all items) (is : holds new value) : Matched holds (all.set place new) (items.set place value) := by
  refine ⟨by simp [h.1], fun at_ one one_is => ?_⟩
  by_cases same : place = at_
  · subst same
    have low := (List.getElem?_eq_some_iff.mp one_is).1
    simp only [List.length_set] at low
    rw [List.getElem?_set_self low] at one_is
    exact ⟨value, List.getElem?_set_self (by rw [h.1]; exact low), Option.some.inj one_is ▸ is⟩
  · rw [List.getElem?_set_ne same] at one_is ⊢; exact h.2 at_ one one_is
rests_on Since.unhides

/-! ### The block made plain -/

/-- What `unnested` gives: the block's types restated and then those added, all their variables, and each container as a function of the block's parameters. -/
structure Unwound (world : World) (before : Hypotheses) (nesting nesting' : Nesting) (block : WrittenBlock) (made plain : List WrittenType) (types : List Term) : Prop where
  grows : nesting.Grows before nesting'
  long : made.length = block.types.length
  restated : ∀ (place : Nat) type type', block.types[place]? = some type → made[place]? = some type' → RestatedType nesting' (typedBy types) type type'
  fits : ∀ type ∈ made, (familyKind world).fits types type
  stood : nesting'.Stood world types block plain plain.length
/-- An added type's container as a function of the block's parameters. -/
def Nesting.Containing (nesting : Nesting) (one : Int × Term) (objects : List Object) (value : Value) : Prop := Held objects (Term.over true nesting.parameters one.2) value
theorem Nesting.Containing.seen {one : Int × Term} {objects others : List Object} {value : Value} (sees : Sees objects others) (h : nesting.Containing one objects value) : nesting.Containing one others value := Held.seen sees h
/-- How it reads: its block is declared at the levels it was before. -/
def Unwinds (nesting : Nesting) (block : WrittenBlock) (made plain : List WrittenType) (T : Nat) (before : Value → Prop) (objects : List Object) (value : Value) : Prop := ∃ address b nested items, value = .object address ∧
  objects[address]? = some (.record "Unnested" [("block", b), ("types", .object T), ("nested", .object nested)]) ∧ Writes objects ⟨block.parameters, made ++ plain⟩ b ∧ (∀ levels, before levels → Levelled objects levels b) ∧ Variables objects nesting.keys (.object T) ∧
  objects[nested]? = some (.list items) ∧ items.length = nesting.added.length ∧ ∀ (place : Nat) item, items[place]? = some item → ∃ one, nesting.added[place]? = some one ∧ Held objects (Term.over true nesting.parameters one.2) item
/-- What stands in its loop, where so many of the types added are read. -/
def Unwinding (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (objects : List Object) (nesting : Nesting) (block : WrittenBlock) (u : Nat) (w p : Value) (T C A : Nat) (types1 : List Term) (objects1 : List Object) (nesting1 : Nesting) (restated : Value) (state now : State) : Prop :=
  ∃ types' held' objects' nesting' plain' done, Progress world types s held objects nesting block done u w p T C A types' held' objects' nesting' plain' ∧ Since world types1 (s.by held) objects1 types' objects' ∧ nesting1.Grows (typedBy types1) nesting' ∧
    now.objects = objects' ∧ now.globals = state.globals ∧ now.world = state.world ∧ now.read (unnest% "u") = some (.object u) ∧ now.read (unnest% "types") = some restated ∧ now.read (unnest% "block") = some w ∧ now.read (unnest% "at") = some (.int (done + 1)) ∧ done ≤ plain'.length
/-- `unnested`. -/
theorem unnested_goes (whole : world.Whole) (owned : world.Owned) (depth : Nat) {variables : List Value} {state : State} (h : Beside world types s ((T, .list variables) :: held) state.objects) {parameters : List (Int × Term)} {keys : List Int}
    (written : Writes ((s.by ((T, .list variables) :: held)).seen state.objects) block w) (parameters_ : Variables ((s.by ((T, .list variables) :: held)).seen state.objects) (parameters.map (·.1)) p) (long : variables.length = keys.length)
    (each : ∀ (place : Nat) key, keys[place]? = some key → ∃ item, variables[place]? = some item ∧ Varies ((s.by ((T, .list variables) :: held)).seen state.objects) key item)
    (stood : (Nesting.mk parameters keys []).Stood world types block [] 0) (fits : ∀ type ∈ block.types, (familyKind world).fits types type) :
    Calls (checking depth) unnests% [.object s.checker, w, p, .object T] state (Right fun value after => ∃ types' objects' nesting' made plain, after = { state with objects := objects' } ∧
      Since world types (s.by ((T, .list variables) :: held)) state.objects types' objects' ∧ Beside world types' s held objects' ∧ Unwound world (typedBy types) ⟨parameters, keys, []⟩ nesting' block made plain types' ∧ Unwinds nesting' block made plain T (Levelled ((s.by ((T, .list variables) :: held)).seen state.objects) · w) ((s.by held).seen objects') value) := by
  obtain ⟨address, levels, list, rfl, there, families, items, rfl, listed, count, item_⟩ := _root_.id written
  have levels_are : ∀ levels', Levelled ((s.by ((T, .list variables) :: held)).seen state.objects) levels' (.object address) → levels = levels' := fun levels' ⟨_, _, same, there', at_⟩ => by
    cases same; cases there.symm.trans there'; exact Option.some.inj at_
  have parts (less : Nat) {done C A u : Nat} : RemakesAll (familyKind world) (checking less) s block done u (.object address) p T C A (key% "λ (fn λ<Unnesting>, BlockType) -> BlockType" ∈ "unnested (Checker, InductiveBlock, list<Term>, list<Term>) -> Unnested") [(unnest% "u", .object u)] := by
    intro types held nesting plain one x state h undone hx fits raw
    refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth' _ => ?_
    straight []
    ending type_unnested_goes whole owned depth' (state := State.mk _ _ _ _) (by exact h) (by exact undone) (by exact hx) (by exact fits) raw
    rintro value _ ⟨types', held', objects', nesting', plain', made, rfl, is⟩; exact ⟨types', held', objects', nesting', plain', made, rfl, is⟩
  refine Calls.right (function := function% "unnested (Checker, InductiveBlock, list<Term>, list<Term>) -> Unnested") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [↓unnesting_made]
  generalize C_is : state.objects.length = C
  generalize u_is : C + 1 + 1 = u
  generalize A_is : C + 1 = A at u_is ⊢
  obtain ⟨h0, sees0, undone0⟩ := Undone.begins h written parameters_ long each stood (C := C) (A := A) (u := u) (by omega) (by omega) (by omega) rfl
  have since_begun {types' : List Term} {last : List Object} (since : Since world types (s.with ([C, u, A] ++ ((T, Object.list variables) :: held).map Prod.fst)) (state.objects ++ [.list [], .list [], .record "Unnesting" [("c", .object s.checker), ("block", .object address), ("parameters", p), ("types", .object T), ("containers", .object C), ("added", .object A)]]) types' last) :
      Since world types (s.by ((T, .list variables) :: held)) state.objects types' last := (Since.here h.stands).beyond (by simp; omega) since
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  generalize state.objects ++ [Object.list [], .list [], .record "Unnesting" [("c", .object s.checker), ("block", .object address), ("parameters", p), ("types", .object T), ("containers", .object C), ("added", .object A)]] = objects0 at h0 sees0 undone0 since_begun ⊢
  generalize held0_is : (C, Object.list []) :: (u, .record "Unnesting" [("c", .object s.checker), ("block", .object address), ("parameters", p), ("types", .object T), ("containers", .object C), ("added", .object A)]) :: (A, .list []) :: (T, .list variables) :: held = held0 at h0 sees0 undone0
  have start := Progress.start h0 undone0
  have there0 := sees0 there (by nofun)
  have written0 := written.seen sees0
  straight [part_is (hide_sees there0 (by nofun)), List.lookup]
  have mapped := families_restated_altering (depth := depth) (state := State.mk [(unnest% "u", Value.object u), (unnest% "c", .object s.checker), (unnest% "block", .object address), (unnest% "parameters", p), (unnest% "variables", .object T)] state.globals objects0 state.world) [u, T, C, A] (undone0.within h0) _
    (Remaking.steady (familyKind world)) (by exact h0) (by exact sees0 listed (by nofun)) (by exact Remaking.starts (familyKind world) undone0)
    fun less _ => RemakesAll.asks (familyKind world) (parts less) (items := items) (all := block.types) ⟨count, fun place one at_ => let ⟨item, is, writes⟩ := item_ place one at_; ⟨item, is, writes.seen sees0⟩⟩ fits (fun type _ case _ key _ is => by simp at is)
  onward Undone.mapped (familyKind world) count mapped
  rintro restated _ ⟨types1, held1, objects1, nesting1, plain1, made, rfl, now1, made_long, restated_, became⟩
  straight []
  refine Meets.turns (Unwinding world types s held0 objects0 ⟨parameters, keys, []⟩ block u (.object address) p T C A types1 objects1 nesting1 restated state) ?_ _
    ⟨types1, held1, objects1, nesting1, plain1, 0, now1, .here now1.since.stands, .here, rfl, rfl, rfl, by reads, by reads, by reads, by reads, Nat.zero_le _⟩
  rintro ⟨locals, _, objects2, _⟩ ⟨types2, held2, _, nesting2, plain2, done, now2, from2, grows2, rfl, rfl, rfl, u_is, types_is, block_is, at_is, within⟩
  have u_is := fun objects => (show (State.mk locals state.globals objects state.world).read _ = _ from u_is)
  have at_is := fun objects => (show (State.mk locals state.globals objects state.world).read _ = _ from at_is)
  have types_is := fun objects => (show (State.mk locals state.globals objects state.world).read _ = _ from types_is)
  have block_is := fun objects => (show (State.mk locals state.globals objects state.world).read _ = _ from block_is)
  have h2 := now2.beside
  have reads2 := fun now => now2.undone.undoing.reads h2 now
  obtain ⟨news, A_in, news_long, news_each⟩ := now2.undone.added
  turning [u_is, at_is, reads2, List.lookup]
  refine (block_type_list_count _ (by exact h2.is A_in) _).mpr ?_
  turning [↓(at_most _ _).calls]
  refine ⟨fun low => ?_, fun over => ?_⟩
  · have low : done < plain2.length := by omega
    turning [u_is, at_is, reads2, List.lookup]
    onward block_type_list_item _ _ (by exact h2.is A_in)
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega] at item_at
    obtain ⟨type, type_at⟩ : ∃ type, plain2[done]? = some type := ⟨_, List.getElem?_eq_getElem low⟩
    obtain ⟨_, item_is, type_written⟩ := news_each done type type_at
    cases item_is.symm.trans item_at
    turning []
    onward type_unnested_goes whole owned _ (state := State.mk _ _ _ _) (by exact h2) (by rw [now2.only.by]; exact now2.undone) (by rw [now2.only.by]; exact type_written) (now2.undone.stood.fits type (List.mem_of_getElem? type_at)) (now2.undone.stood.unread whole type_at)
    rintro remade _ ⟨types3, held3, objects3, nesting3, plain3, new, rfl, next, becomes, new_written, new_fits⟩
    have now3 := now2.then next
    have h3 := now3.beside
    have reads3 := fun now => now3.undone.undoing.reads h3 now
    obtain ⟨news3, A_in3, news3_long, news3_each⟩ := now3.undone.added
    turning [u_is, at_is, reads3, List.lookup]
    onward block_type_list_set _ _ _ (by exact h3.is A_in3)
    rintro _ _ ⟨place, place_is, rfl⟩
    obtain rfl : place = done := by have := place_is (by omega); omega
    obtain ⟨held4, only4, A_in4, since4, h4⟩ := h3.turned A_in3 (.list (news3.set place remade)) (by nofun)
    turning [State.listed, at_is, read_made, write_made, ↓(added _ _).calls]
    obtain ⟨one, one_at⟩ : ∃ one, nesting2.added[place]? = some one := ⟨_, List.getElem?_eq_getElem (by rw [← now2.undone.stood.count]; exact low)⟩
    have one_at3 : nesting3.added[place]? = some one := by
      obtain ⟨more, is, -⟩ := next.grows
      rw [is]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp one_at).1).trans one_at
    obtain ⟨typed, copies⟩ := now2.undone.stood.copies place one type one_at type_at
    have stood3 := now3.undone.stood.read one_at3 (copies.later next.grows next.since.extends) (next.since.extends typed) becomes new_fits
    have apart := now3.undone.apart
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
    have stays (one : Nat × Object) (is : one ∈ held3) (no : one.1 ≠ A) : one ∈ held4 := only4.stays is (by simpa using no)
    rw [now2.only.by] at new_written
    have sees4 : Sees ((s.by held0).seen objects3) ((s.by held0).seen (objects3.set A (.list (news3.set place remade)))) := by rw [← now3.only.by]; exact since4.sees
    have since4' : Since world types3 (s.by held0) objects3 types3 (objects3.set A (.list (news3.set place remade))) := by rw [← now3.only.by]; exact since4
    refine ⟨types3, held4, _, nesting3, plain3.set place new, place + 1, ⟨now3.since.then since4', now3.only.then (only4.within (by simp)), h4, now3.grows, ⟨now3.undone.undoing.moved (fun at_ among_ object is => stays _ is ?_) sees4, now3.undone.writes.seen sees4, ?_, ⟨_, A_in4, ?_⟩, now3.undone.apart, stood3⟩⟩,
      from2.then ((now2.only.by ▸ next.since).then since4'), grows2.then from2.extends next.grows, rfl, rfl, rfl, by carried (u_is state.objects), by carried (types_is state.objects), by carried (block_is state.objects), by reads, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at among_
      rcases among_ with rfl | rfl
      · exact apart.1.2.2
      · exact apart.2.1.2
    · obtain ⟨boxes, C_in, boxes_⟩ := now3.undone.containers
      exact ⟨boxes, stays _ C_in apart.2.2.1, boxes_.imp fun _ _ is => is.seen sees4⟩
    · exact ((show Matched _ plain3 news3 from ⟨news3_long, news3_each⟩).imp fun _ _ is => is.seen sees4).set (new_written.seen sees4)
    · have : plain2.length ≤ plain3.length := by
        obtain ⟨more, is, -⟩ := next.grows
        rw [now2.undone.stood.count, now3.undone.stood.count, is]; simp
      simp only [List.length_set]; omega
  · have all : done = plain2.length := by omega
    have there2 := now2.since.sees there0 (by nofun)
    have finished := now2.undone.stood
    rw [all] at finished
    turning [u_is, types_is, block_is, reads2, part_is (hide_sees there2 (by nofun)), List.lookup]
    obtain ⟨mades, mades_items, rfl, mades_there, mades_⟩ := restated_
    onward block_type_list_joined _ (by exact hide_sees (from2.sees mades_there (by nofun)) (by nofun)) (by exact h2.is A_in)
    rintro _ _ ⟨more, joined, rfl, rfl, high, joined_there⟩
    turning [↓plain_block_made]
    obtain ⟨since5, h5⟩ := h2.makes more
    obtain ⟨since6, h6⟩ := h5.makes [.record "InductiveBlock" [("levels", levels), ("parameters", .int block.parameters), ("types", .object joined)]]
    have now6 := (now2.goes_on since5 h5).goes_on since6 h6
    have plain_there := h5.stands.sees_new (more := [.record "InductiveBlock" [("levels", levels), ("parameters", .int block.parameters), ("types", .object joined)]]) (object := .record "InductiveBlock" [("levels", levels), ("parameters", .int block.parameters), ("types", .object joined)]) (Nat.le_refl _) (by simp)
    have joined_there : ((s.by held2).seen (objects2 ++ more))[joined]? = some (.list (mades_items ++ news)) := h2.stands.sees_new high joined_there
    have joined_all : Matched (WritesType ((s.by held2).seen (objects2 ++ more ++ [.record "InductiveBlock" [("levels", levels), ("parameters", .int block.parameters), ("types", .object joined)]]))) (made ++ plain2) (mades_items ++ news) := by
      have sees6 : Sees _ _ := (since5.then since6).sees
      rw [now2.only.by] at sees6 ⊢
      exact ((show Matched _ made mades_items from mades_).imp fun _ _ is => WritesType.seen sees6 (WritesType.seen from2.sees is)).append ((show Matched _ plain2 news from ⟨news_long, news_each⟩).imp fun _ _ is => WritesType.seen sees6 is)
    have joined_there := since6.sees joined_there (by nofun)
    rw [List.length_append] at plain_there
    generalize objects2.length + more.length = plain_ at plain_there ⊢
    generalize objects2 ++ more ++ [Object.record "InductiveBlock" [("levels", levels), ("parameters", .int block.parameters), ("types", .object joined)]] = objects6 at since6 h6 now6 plain_there joined_there joined_all ⊢
    have since_all := since_begun (by subst held0_is; exact now6.since)
    obtain ⟨boxes, C_in, boxes_⟩ := now6.undone.containers
    have undoing6 := now6.undone.undoing
    have apart := now6.undone.apart
    have others : ∀ one ∈ held, one.1 ∉ [u, T, C, A] := by
      have nodup := h0.stands.checking.apart
      rw [Site.by, Site.with_owned, List.nodup_append] at nodup
      have nodup := nodup.2.1
      subst held0_is
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or, not_exists, not_and] at nodup
      intro one among_
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨nodup.2.1.2.2 one among_, nodup.2.2.2.1 one among_, nodup.1.2.2.2 one among_, nodup.2.2.1.2 one among_⟩
    obtain ⟨four, four_is, rfl⟩ := Only.ahead (news := [(C, _), (u, _), (A, _), (T, _)]) (by subst held0_is; exact now6.only) others
    obtain ⟨boxes_object, record, news_object, variables_object, rfl⟩ : ∃ a b c d, four = [(C, a), (u, b), (A, c), (T, d)] := by
      match four, four_is with
      | [(_, a), (_, b), (_, c), (_, d)], is => simp at is; obtain ⟨rfl, rfl, rfl, rfl⟩ := is; exact ⟨a, b, c, d, rfl⟩
    simp only [List.cons_append, List.nil_append] at *
    have h7 := h6.drops (news := [(C, boxes_object)])
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
    have C_there := h6.outside (news := [(C, boxes_object)]) (held := (u, record) :: (A, news_object) :: (T, variables_object) :: held) List.mem_cons_self
    obtain rfl : boxes_object = .list boxes := by
      have := h6.is C_in; rw [h6.is List.mem_cons_self] at this; exact Option.some.inj this
    have less7 : Sees ((s.by ((C, Object.list boxes) :: (u, record) :: (A, news_object) :: (T, variables_object) :: held)).seen objects6) ((s.by ((u, record) :: (A, news_object) :: (T, variables_object) :: held)).seen objects6) := Site.with_sees fun _ is => List.mem_cons_of_mem _ is
    have as6 := now6.only.by (s := s)
    have undoing7 : Undoing nesting2 s ((u, record) :: (A, news_object) :: (T, variables_object) :: held) ((s.by ((u, record) :: (A, news_object) :: (T, variables_object) :: held)).seen objects6) u (.object address) p T C A := by
      rw [← as6] at undoing6
      refine undoing6.moved (fun at_ among_ object is => (List.mem_cons.mp is).resolve_left fun same => ?_) less7
      cases same
      simp only [List.mem_cons, List.not_mem_nil, or_false] at among_
      rcases among_ with is | is
      · exact apart.1.2.1 is.symm
      · exact apart.2.1.1 is.symm
    turning [u_is, undoing6.reads h6, List.lookup, read_made, write_made]
    have containing : ∀ less, less < depth → Asks (checking less) world types2 s ((u, record) :: (A, news_object) :: (T, variables_object) :: held) (State.mk ((unnest% "plain_block", .object plain_) :: locals) state.globals objects6 state.world) boxes
        (Itemwise nesting2.added nesting2.Containing) (key% "λ (fn λ<Unnesting>, Term) -> Term" ∈ "unnested (Checker, InductiveBlock, list<Term>, list<Term>) -> Unnested") [(unnest% "u", .object u)] := by
      intro less _ out results item types' now at_ h globals_ world_ more sees told
      obtain ⟨one, one_at⟩ : ∃ one, nesting2.added[results.length]? = some one := ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp at_).1; rw [boxes_.1] at this; exact this)⟩
      obtain ⟨_, item_is, box⟩ := boxes_.2 _ _ one_at
      cases at_.symm.trans item_is
      rw [← as6] at box
      obtain ⟨more, rfl⟩ := more
      refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth' _ => ?_
      straight []
      ending (over_parameters_goes (function := true) (state := State.mk _ _ _ _) (by exact h) (by exact undoing7.moved (fun _ _ _ is => List.mem_cons_of_mem _ is) sees) (fun one among => typedBy_later _ _ (now6.undone.stood.parameters one among).1) (by exact (box.seen less7).seen sees)).followed
      rintro value _ ⟨types'', objects'', rfl, since, h', is⟩
      exact ⟨types'', objects'', rfl, since, h', Itemwise.next (holds := nesting2.Containing) Nesting.Containing.seen told since.sees one_at is⟩
    onward containers_closed (depth := depth) (Itemwise nesting2.added nesting2.Containing) (Itemwise.lasts (holds := nesting2.Containing) Nesting.Containing.seen)
      (state := State.mk _ _ _ _) (by exact h7) (by exact C_there) (by intro place item at_; simp at at_) containing
    rintro nested _ ⟨types8, objects8, rfl, since8, h8, out, results, rfl, out_there, out_long, told⟩
    turning [↓unnested_made]
    obtain ⟨since9, h9⟩ := h8.makes [.record "Unnested" [("block", .object plain_), ("types", .object T), ("nested", .object out)]]
    have made_there := h8.stands.sees_new (more := [.record "Unnested" [("block", .object plain_), ("types", .object T), ("nested", .object out)]]) (object := .record "Unnested" [("block", .object plain_), ("types", .object T), ("nested", .object out)]) (Nat.le_refl _) (by simp)
    generalize objects8 ++ [Object.record "Unnested" [("block", .object plain_), ("types", .object T), ("nested", .object out)]] = objects9 at since9 h9 made_there ⊢
    have since7 := since8.then since9
    have since_last := since_all.then (Since.unhides (news := [(u, record), (A, news_object)]) (held := (T, variables_object) :: held) h7 since7 h9)
    have less9 : Sees ((s.by ((u, record) :: (A, news_object) :: (T, variables_object) :: held)).seen objects9) ((s.by held).seen objects9) := Site.with_sees fun _ is => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ is))
    have from6 : Sees ((s.by held0).seen objects6) ((s.by held).seen objects9) := by rw [← as6]; exact Sees.then less7 (Sees.then since7.sees less9)
    have grown : Later (typedBy types1) (typedBy types8) := fun is => since7.extends (since6.extends (since5.extends (from2.extends is)))
    refine ⟨types8, since_last, h9.drops (news := [(u, record), (A, news_object), (T, variables_object)]), nesting2, made, plain2, ⟨now6.grows, made_long, fun place type type' at_ at_' => ?_, fun type among => ?_, finished.still since7.extends⟩, ?_⟩
    · obtain ⟨one, is, becomes, -⟩ := became place type' at_'
      cases at_.symm.trans is
      exact (familyKind world).later becomes grows2 grown
    · obtain ⟨place, at_⟩ := List.getElem?_of_mem among
      obtain ⟨one, is, -, fits⟩ := became place type at_
      exact (familyKind world).still grown fits
    · obtain ⟨variables', T_in, variables_long, variables_each⟩ := now6.undone.undoing.types
      obtain rfl : variables_object = .list variables' := by
        have := h6.is T_in; rw [h6.is (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))] at this; exact Option.some.inj this
      rw [as6] at plain_there joined_there joined_all
      exact ⟨_, _, out, results, rfl, less9 made_there (by nofun), ⟨plain_, levels, _, rfl, from6 plain_there (by nofun), joined, _, rfl, from6 joined_there (by nofun), joined_all.1, (joined_all.imp fun _ _ is => WritesType.seen from6 is).2⟩, fun levels' is => ⟨plain_, _, rfl, from6 plain_there (by nofun), congrArg some (levels_are levels' is)⟩,
        ⟨T, variables', rfl, h9.outside (news := [(u, record), (A, news_object), (T, .list variables')]) (by simp), variables_long, fun place key at_ => let ⟨item, is, varies⟩ := variables_each place key at_; ⟨item, is, varies.seen from6⟩⟩,
        (Sees.then since9.sees less9) out_there (by nofun), out_long.trans boxes_.1, fun place item at_ => let ⟨one, is, held⟩ := told place item at_; ⟨one, is, held.seen (Sees.then since9.sees less9)⟩⟩
rests_on unnested_goes
end Language.Kernel
