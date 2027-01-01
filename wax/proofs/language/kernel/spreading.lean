/- The places of the kept big ints spread over more lists, as many again as there are (`spread_out` of wax/types/big.wax). -/
import hashing
namespace Language.Kernel.Runtime
open Language.Forms
set_option maxRecDepth 100000
theorem Signed.later {objects : List Object} {negative : Bool} {size : Nat} {value : Value} {among : Nat → Prop} (more : List Object) (h : Signed objects negative size value among) : Signed (objects ++ more) negative size value among := by
  obtain ⟨b, m, rfl, record, whole⟩ := h
  exact ⟨b, m, rfl, kept more record, whole.later more⟩
theorem Signed.among {objects : List Object} {negative : Bool} {size : Nat} {value : Value} {among other : Nat → Prop} (h : Signed objects negative size value among) (weaker : ∀ list, list < objects.length → among list → other list) : Signed objects negative size value other := by
  obtain ⟨b, m, rfl, record, whole⟩ := h
  exact ⟨b, m, rfl, record, whole.among weaker⟩
theorem Signed.beside {objects : List Object} {negative : Bool} {size out : Nat} {value : Value} {items new : List Value} {among : Nat → Prop} (h : Signed objects negative size value among) (there : objects[out]? = some (.list items)) (apart : ∀ list, among list → list ≠ out) :
    Signed (objects.set out (.list new)) negative size value among := by
  obtain ⟨b, m, rfl, record, whole⟩ := h
  refine ⟨b, m, rfl, ?_, whole.beside there apart⟩
  rw [List.getElem?_set_ne (by rintro rfl; simp [record] at there)]; exact record
/-- A number stands where all but one list is as it was. -/
theorem Whole.still {objects after : List Object} {n out : Nat} {value : Value} {items : List Value} {among other : Nat → Prop} (h : Whole objects n value among) (there : objects[out]? = some (.list items))
    (stays : ∀ (address : Nat) object, objects[address]? = some object → address ≠ out → after[address]? = some object) (weaker : ∀ list, list < objects.length → among list → list ≠ out ∧ other list) : Whole after n value other := by
  obtain ⟨limbs, ⟨address, list, is, record, held, at_⟩, rest⟩ := h
  have good := weaker list (List.getElem?_eq_some_iff.mp held).1 at_
  exact ⟨limbs, ⟨address, list, is, stays _ _ record (by rintro rfl; rw [there] at record; simp at record), stays _ _ held good.1, good.2⟩, rest⟩
theorem Signed.still {objects after : List Object} {negative : Bool} {size out : Nat} {value : Value} {items : List Value} {among other : Nat → Prop} (h : Signed objects negative size value among) (there : objects[out]? = some (.list items))
    (stays : ∀ (address : Nat) object, objects[address]? = some object → address ≠ out → after[address]? = some object) (weaker : ∀ list, list < objects.length → among list → list ≠ out ∧ other list) : Signed after negative size value other := by
  obtain ⟨b, m, is, record, whole⟩ := h
  exact ⟨b, m, is, stays _ _ record (by rintro rfl; rw [there] at record; simp at record), Whole.still whole there stays weaker⟩
section
variable {state now : State} {bigs : List Int} {list places : Nat} {values buckets : List Nat}
/-- The lists the ints are kept in are objects. -/
theorem Keeping.own (keeping : Keeping state bigs list places values buckets) : ∀ address ∈ list :: places :: buckets, address < state.objects.length ∧ ∃ items, state.objects[address]? = some (.list items) := by
  intro address held
  suffices ∃ items, state.objects[address]? = some (.list items) from ⟨(List.getElem?_eq_some_iff.mp this.choose_spec).1, this⟩
  rcases List.mem_cons.mp held with rfl | held
  · exact ⟨_, keeping.values_there⟩
  rcases List.mem_cons.mp held with rfl | held
  · exact ⟨_, keeping.buckets_there⟩
  rcases keeping.spread with ⟨rfl, _⟩ | ⟨_, lists⟩
  · simp at held
  · obtain ⟨hash, is⟩ := List.getElem?_of_mem held
    exact ⟨_, lists hash address is⟩
/-! ### The words of the lists of big ints and of places -/
theorem bigs_counted {items : List Value} {address : Nat} {post : Post} (there : state.objects[address]? = some (.list items)) (few : items.length < 2 ^ 31) :
    Calls inWords (key% "# (list<Big>) -> int") [.object address] state post ↔ post (.value (.int items.length)) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [operates_on, Program.operate, Program.outgrown, State.outgrown, inside, State.items, there, Int.natAbs_natCast _ ▸ word_said (n := (items.length : Int)) small]
theorem lists_counted {items : List Value} {address : Nat} {post : Post} (there : state.objects[address]? = some (.list items)) (few : items.length < 2 ^ 31) :
    Calls inWords (key% "# (list<list<int>>) -> int") [.object address] state post ↔ post (.value (.int items.length)) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [operates_on, Program.operate, Program.outgrown, State.outgrown, inside, State.items, there, Int.natAbs_natCast _ ▸ word_said (n := (items.length : Int)) small]
theorem list_there {items : List Value} {address place inner : Nat} {post : Post} (there : state.objects[address]? = some (.list items)) (is : items[place]? = some (.object inner)) (few : items.length < 2 ^ 31) :
    Calls inWords (key% "# (list<list<int>>, int) -> list<int>") [.object address, .int (place + 1)] state post ↔ post (.value (.object inner)) state := by
  have within := (List.getElem?_eq_some_iff.mp is).1
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [operates_on, Program.operate, Program.outgrown, State.outgrown, inside, State.items, there, is, show ¬ (place : Int) + 1 < 0 by omega, show ¬ (place : Int) < 0 by omega,
    ↓(small_below (small : inWord (place + 1) = true) (small : inWord 0 = true)).calls, ↓(small_difference (small : inWord (place + 1) = true) (small : inWord 1 = true) small).calls]
theorem list_added {items : List Value} {address : Nat} {item : Value} {post : Post} (there : state.objects[address]? = some (.list items)) (few : items.length < 2 ^ 30) :
    Calls inWords (key% "add (list<list<int>>, list<int>) -> ø") [.object address, item] state post ↔ post (.value .nothing) ⟨state.locals, state.globals, state.objects.set address (.list (items ++ [item])), state.world⟩ := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [operates_on, Program.operate, Program.outgrown, State.outgrown, inside, State.items, there, leastUnsaidLength, show ¬ 1073741824 ≤ items.length by omega]
theorem members_few (count : Nat) (bigs : List Int) (hash : Nat) : (members count bigs hash).length ≤ bigs.length := by
  simpa [members] using List.length_filter_le (fun place => decide (hashOf count (bigs.getD place 0) = hash)) (List.range bigs.length)
theorem greater_is {a b : Int} (small_a : inWord a = true) (small_b : inWord b = true) {post : Post} : Calls inWords (key% "max (int, int) -> int") [.int a, .int b] state post ↔ post (.value (.int (max a b))) state := by
  have least := in_word_is.mp small_a
  have most := in_word_is.mp small_b
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  limbs_do []
  constructor <;> intro <;> (try simp only [Outcome.value.injEq, Value.int.injEq]) <;> omega
/-- A list of lists emptied. -/
theorem lists_cleared {items : List Nat} {address : Nat} (there : state.objects[address]? = some (.list (items.map Value.object))) (few : items.length < 2 ^ 31) :
    Calls inWords (key% "clear (list<list<int>>) -> ø") [.object address] state (fun outcome after => outcome = .value .nothing ∧ after = { state with objects := state.objects.set address (.list []) }) := by
  have low := (List.getElem?_eq_some_iff.mp there).1
  have pop {left : List Nat} {last : Nat} (now : State) (post : Post) (here : now.objects[address]? = some (.list ((left ++ [last]).map Value.object))) :
      Calls inWords (key% "pop (list<list<int>>) -> list<int>") [.object address] now post ↔ post (.value (.object last)) { now with objects := now.objects.set address (.list (left.map Value.object)) } := by
    refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    body_does [operates_on, Program.operate, Program.outgrown, State.outgrown, inside, State.items, here, List.map_append]
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  limbs_do []
  refine Meets.loop (fun rest now => ∃ left : List Nat, left.length = rest ∧ rest ≤ items.length ∧ now.read (variable% "xs" ∈ "clear (list<list<int>>) -> ø") = some (.object address) ∧ now.globals = state.globals ∧ now.world = state.world ∧
    now.objects = state.objects.set address (.list (left.map Value.object))) ?_ items.length _ ⟨items, rfl, Nat.le_refl _, by reads, rfl, rfl, ?_⟩
  · rintro rest now ⟨left, length, within, xs_is, globals, world, objects⟩
    have here : now.objects[address]? = some (.list (left.map Value.object)) := by rw [objects]; exact List.getElem?_set_self low
    have counted := fun (other : State) (post : Post) there => lists_counted (state := other) (post := post) (address := address) (items := left.map Value.object) there (by simp; omega)
    rcases List.eq_nil_or_concat left with rfl | ⟨less, last, rfl⟩
    · limbs_do [xs_is, ↓counted, here]
      cases state; simp_all
    · have popped := fun (other : State) (post : Post) there => pop (left := less) (last := last) other post there
      have sized : less.length + 1 = rest := by simpa using length
      limbs_do [xs_is, ↓counted, here]
      refine (popped _ _ (by rw [← List.concat_eq_append]; exact here)).mpr ?_
      limbs_do []
      refine ⟨less.length, by omega, less, rfl, by omega, by reads [xs_is], globals, world, ?_⟩
      rw [objects, List.set_set]
  · obtain ⟨_, is⟩ := List.getElem?_eq_some_iff.mp there
    exact ((congrArg _ is.symm).trans (List.set_getElem_self low)).symm
/-- The places of so many of the big ints spread over new lists, each in the one its hash names; all else is as it was. -/
structure Spread (state now : State) (bigs : List Int) (places count lists done : Nat) : Prop where
  globals : now.globals = state.globals
  world : now.world = state.world
  length : now.objects.length = state.objects.length + lists
  places_there : now.objects[places]? = some (.list ((List.range lists).map fun hash => .object (state.objects.length + hash)))
  each : ∀ hash, hash < lists → now.objects[state.objects.length + hash]? = some (.list (numbers (members count (bigs.take done) hash)))
  stays : ∀ (address : Nat) object, state.objects[address]? = some object → address ≠ places → now.objects[address]? = some object
/-- One more empty list. -/
theorem Spread.longer {after : State} {count lists : Nat} (h : Spread state now bigs places count lists 0) (low : places < state.objects.length) (globals : after.globals = now.globals) (world : after.world = now.world)
    (objects : after.objects = (now.objects ++ [Object.list []]).set places (.list (((List.range lists).map fun hash => .object (state.objects.length + hash)) ++ [.object now.objects.length]))) : Spread state after bigs places count (lists + 1) 0 := by
  have length := h.length
  refine ⟨globals.trans h.globals, world.trans h.world, by rw [objects]; simp [length]; omega, ?_, fun hash within => ?_, fun address object there other => ?_⟩
  · rw [objects, List.getElem?_set_self (by simp; omega), List.range_succ, length]; simp
  · rw [objects, List.getElem?_set_ne (by omega)]
    by_cases last : hash = lists
    · rw [last, List.getElem?_append_right (by omega), length]; simp [members, numbers]
    · exact kept _ (h.each hash (by omega))
  · rw [objects, List.getElem?_set_ne (Ne.symm other)]; exact kept _ (h.stays _ _ there other)
/-- One more place in the list its hash names. -/
theorem Spread.fuller {after : State} {count done : Nat} (h : Spread state now bigs places count count done) (low : places < state.objects.length) (within : done < bigs.length) (few : hashOf count bigs[done] < count) (globals : after.globals = now.globals) (world : after.world = now.world)
    (objects : after.objects = now.objects.set (state.objects.length + hashOf count bigs[done]) (.list (numbers (members count (bigs.take done) (hashOf count bigs[done])) ++ [.int done]))) : Spread state after bigs places count count (done + 1) := by
  have length := h.length
  refine ⟨globals.trans h.globals, world.trans h.world, by rw [objects]; simp [length], ?_, fun hash inside => ?_, fun address object there other => ?_⟩
  · rw [objects, List.getElem?_set_ne (by omega)]; exact h.places_there
  · rw [List.take_succ_eq_append_getElem within, members_more, objects]
    have taken : (bigs.take done).length = done := by simp; omega
    by_cases same : hashOf count bigs[done] = hash
    · subst same; rw [List.getElem?_set_self (by omega)]; simp [numbers, Nat.min_eq_left (Nat.le_of_lt within)]
    · rw [List.getElem?_set_ne (by omega), h.each hash inside]; simp [same]
  · have := (List.getElem?_eq_some_iff.mp there).1
    rw [objects, List.getElem?_set_ne (by omega)]; exact h.stays _ _ there other
/-- How many lists the places are spread over once as many big ints are kept. -/
def widened (kept : Nat) : Nat := max 64 (2 * kept)
macro "spread% " name:str place:(num)? : term => `(variable% $name $[$place]? ∈ "spread_out () -> ø")
theorem spread_out_is (keeping : Keeping state bigs list places values buckets) (few : bigs.length < 2 ^ 29) (full : buckets.length = bigs.length) :
    Calls inWords (key% "spread_out () -> ø") [] state (fun outcome after => outcome = .value .nothing ∧ after.locals = state.locals ∧ Spread state after bigs places (widened bigs.length) (widened bigs.length) bigs.length) := by
  have first_hashes : Gives inWords (key% "FIRST_HASHES () -> int") [] (.int 64) := by small_does []
  have low := (List.getElem?_eq_some_iff.mp keeping.buckets_there).1
  have list_low := (List.getElem?_eq_some_iff.mp keeping.values_there).1
  have differ : list ≠ places := by have := keeping.apart; simp at this; exact this.1.1
  have wide : widened bigs.length = max 64 (2 * bigs.length) := rfl
  have counted := fun (other : State) (post : Post) there => lists_counted (state := other) (post := post) (address := places) (items := buckets.map Value.object) there (by simp; omega)
  have greatest := fun (other : State) (post : Post) => greater_is (state := other) (post := post) (a := 64) (b := 2 * (bigs.length : Int)) small small
  have most : max 64 (2 * (bigs.length : Int)) = (widened bigs.length : Nat) := by rw [wide]; omega
  have places_of := fun (now : State) (same : now.globals = state.globals) => (congrArg (·.lookup (shared% "kept_places")) same).trans keeping.places_is
  have list_of := fun (now : State) (same : now.globals = state.globals) => (congrArg (·.lookup (shared% "kept_bigs")) same).trans keeping.list_is
  generalize widened bigs.length = count at *
  have count_low : count < 2 ^ 30 := by omega
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  limbs_do [keeping.places_is, ↓counted, keeping.buckets_there, full, ↓first_hashes.calls, ↓greatest, most]
  refine (lists_cleared (items := buckets) (by exact keeping.buckets_there) (by omega)).then ?_
  rintro _ _ ⟨rfl, rfl⟩
  limbs_do []
  refine Meets.count (fun done now => now.read (spread% "first·" 1) = some (.int 0) ∧ now.read (spread% "count") = some (.int count) ∧ Spread state now bigs places count done 0) count (by omega) (by omega) ?_ ?_ ?_
  · rintro done now within ⟨first_is, count_is, spread⟩
    have added := fun (other : State) (post : Post) there => list_added (state := other) (post := post) (address := places) (items := (List.range done).map fun hash => .object (state.objects.length + hash)) (item := .object now.objects.length) there (by simp; omega)
    limbs_do [first_is, places_of _ spread.globals, ↓added, kept _ spread.places_there]
    exact ⟨⟨by reads [first_is], by reads [count_is], spread.longer low rfl rfl rfl⟩, by reads, by reads⟩
  · refine ⟨by reads [State.counting], by reads [State.counting], rfl, rfl, by simp [State.counting, written_objects], ?_, by omega, fun address object there other => ?_⟩
    · exact List.getElem?_set_self low
    · exact (List.getElem?_set_ne (Ne.symm other)).trans there
  rintro now ⟨_, count_is, spread⟩
  have values_length : (values.map Value.object).length = bigs.length := by simp [keeping.length]
  have number_of := fun (other : State) (post : Post) there => bigs_counted (state := other) (post := post) (address := list) (items := values.map Value.object) there (by omega)
  limbs_do [list_of _ spread.globals, ↓number_of, spread.stays _ _ keeping.values_there differ, values_length]
  refine Meets.count (fun done now => now.read (spread% "first·" 2) = some (.int 0) ∧ now.read (spread% "count") = some (.int count) ∧ Spread state now bigs places count count done) bigs.length (by omega) (by omega) ?_ ?_ ?_
  · rintro done now within ⟨first_is, count_is, spread⟩
    obtain ⟨big, here, _, signed⟩ := keeping.each done _ (List.getElem?_eq_getElem within)
    have big_here := fun (other : State) (post : Post) there => big_there (post := post) (state := other) (address := list) (place := done) (big := big) (items := values.map Value.object) there (by simp [here]) (by omega)
    have signed_now : Signed now.objects (bigs[done] < 0) bigs[done].natAbs (.object big) := signed.still keeping.buckets_there spread.stays fun _ _ out => ⟨by simp at out; exact out.2.1, trivial⟩
    have hash_now := fun (other : State) (post : Post) (same : other.objects = now.objects) => hash_of_is (state := other) (count := count) (by omega) (by omega) (same ▸ signed_now) (keeping.fits _ (List.getElem_mem within)) post
    have hash_few : hashOf count bigs[done] < count := hash_low (by omega) _ _
    have bucket_here := fun (other : State) (post : Post) there => list_there (post := post) (state := other) (address := places) (place := hashOf count bigs[done]) (inner := state.objects.length + hashOf count bigs[done]) (items := (List.range count).map fun hash => .object (state.objects.length + hash)) there
      (by simp [List.getElem?_range hash_few]) (by simp; omega)
    have members_low := members_few count (bigs.take done) (hashOf count bigs[done])
    have taken : (bigs.take done).length ≤ bigs.length := by simp; omega
    have place_added := fun (other : State) (there : other.objects[state.objects.length + hashOf count bigs[done]]? = some (.list (numbers (members count (bigs.take done) (hashOf count bigs[done]))))) => add_words (address := state.objects.length + hashOf count bigs[done]) (items := numbers (members count (bigs.take done) (hashOf count bigs[done]))) (by simp [numbers]; omega) (.int done) other there
    limbs_do [first_is, count_is, list_of _ spread.globals, places_of _ spread.globals, ↓big_here, spread.stays _ _ keeping.values_there differ, ↓hash_now, ↓bucket_here, spread.places_there, ↓place_added, spread.each _ hash_few]
    exact ⟨⟨by reads [first_is], by reads [count_is], spread.fuller low within hash_few rfl rfl rfl⟩, by reads, by reads⟩
  · exact ⟨by reads [State.counting], by reads [State.counting, count_is], ⟨spread.globals, spread.world, by simpa [State.counting, written_objects] using spread.length, by simpa [State.counting, written_objects] using spread.places_there, by simpa [State.counting, written_objects] using spread.each, by simpa [State.counting, written_objects] using spread.stays⟩⟩
  · rintro now ⟨_, _, spread⟩
    simp only [called]
    exact ⟨nofun, by trivial, by trivial, ⟨spread.globals, spread.world, spread.length, spread.places_there, spread.each, spread.stays⟩⟩
rests_on spread_out_is
/-- The big ints are kept as before, their places in the new lists. -/
theorem Keeping.widened (keeping : Keeping state bigs list places values buckets) {count : Nat} (some_lists : 2 ≤ count) (few_lists : count ≤ max 64 (2 * bigs.length)) (h : Spread state now bigs places count count bigs.length) :
    Keeping now bigs list places values ((List.range count).map (state.objects.length + ·)) := by
  obtain ⟨list_is, places_is, values_there, buckets_there, length, each, fits, once, _, apart, sizes⟩ := keeping
  have list_low := (List.getElem?_eq_some_iff.mp values_there).1
  have places_low := (List.getElem?_eq_some_iff.mp buckets_there).1
  have differ : list ≠ places := by simp at apart; exact apart.1.1
  have out (address : Nat) (low : address < state.objects.length) (is : address ∉ list :: places :: buckets) : address ≠ places ∧ address ∉ list :: places :: (List.range count).map (state.objects.length + ·) := by
    simp only [List.mem_cons, List.mem_map, not_or] at is ⊢
    exact ⟨is.2.1, is.1, is.2.1, by rintro ⟨_, _, rfl⟩; omega⟩
  refine ⟨h.globals ▸ list_is, h.globals ▸ places_is, h.stays _ _ values_there differ, by rw [h.places_there]; simp [Function.comp_def], length, fun place n is => ?_, fits, once, .inr ⟨by simpa using ⟨some_lists, few_lists⟩, fun hash bucket here => ?_⟩, ?_, ⟨fun value there => Whole.still (sizes.past value (h.globals ▸ there)) buckets_there h.stays out⟩⟩
  · obtain ⟨big, here, big_n, signed⟩ := each place n is
    exact ⟨big, here, big_n, signed.still buckets_there h.stays out⟩
  · obtain ⟨low, here⟩ := List.getElem?_eq_some_iff.mp here
    simp at low here; subst here
    have := h.each hash low
    rw [List.take_length] at this; simpa using this
  · rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, List.Pairwise.map _ (fun a b differ => by omega) List.nodup_range⟩
    · simp only [List.mem_cons, List.mem_map, List.mem_range, not_or]
      exact ⟨differ, by rintro ⟨_, _, rfl⟩; omega⟩
    · simp only [List.mem_map, List.mem_range]
      rintro ⟨_, _, rfl⟩; omega
end
end Language.Kernel.Runtime
