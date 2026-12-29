/- An int past the small ones becomes the place of the one kept big int equal to it (`int_of` of wax/types/big.wax). -/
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
section
variable {state now : State} {bigs : List Int} {list places : Nat} {values buckets : List Nat}
theorem Keeping.sized (keeping : Keeping state bigs list places values buckets) (more : state.objects <+: now.objects) (shares : Shares state now) (sizes : Sizes now (· ∉ list :: places :: buckets)) : Keeping now bigs list places values buckets := by
  obtain ⟨added, grown⟩ := more
  obtain ⟨list_is, places_is, values_there, buckets_there, length, each, fits, once, spread, apart, _⟩ := keeping
  refine ⟨(shares _ (by decide) (by decide)).trans list_is, (shares _ (by decide) (by decide)).trans places_is, grown ▸ kept _ values_there, grown ▸ kept _ buckets_there, length, fun place n is => ?_, fits, once, ?_, apart, sizes⟩
  · obtain ⟨big, here, big_n, signed⟩ := each place n is
    exact ⟨big, here, big_n, grown ▸ signed.later added⟩
  · exact spread.imp id fun ⟨all, held⟩ => ⟨all, fun hash bucket is => grown ▸ kept _ (held hash bucket is)⟩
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
theorem Sizes.moved {among other : Nat → Prop} (sizes : Sizes state among) (globals : now.globals = state.globals) (moves : ∀ n value, Whole state.objects n value among → Whole now.objects n value other) : Sizes now other :=
  ⟨fun value there => moves _ _ (sizes.one value (globals ▸ there)), fun value there => moves _ _ (sizes.past value (globals ▸ there))⟩
theorem Keeping.grown (keeping : Keeping state bigs list places values buckets) (more : state.objects <+: now.objects) (globals : now.globals = state.globals) : Keeping now bigs list places values buckets := keeping.sized more (.same globals) (keeping.sizes.grown more globals)
/-- The lists for the places, made when the first big int comes. -/
theorem Keeping.spread_out (keeping : Keeping state bigs list places values buckets) (none : bigs = []) (globals : now.globals = state.globals)
    (is : now.objects = (state.objects ++ List.replicate 4096 (Object.list [])).set places (.list ((List.range 4096).map fun at_ => .object (state.objects.length + at_)))) :
    Keeping now bigs list places values ((List.range 4096).map (state.objects.length + ·)) := by
  obtain ⟨list_is, places_is, values_there, buckets_there, length, each, fits, once, spread, apart, sizes⟩ := keeping
  subst none
  have list_low := (List.getElem?_eq_some_iff.mp values_there).1
  have places_low := (List.getElem?_eq_some_iff.mp buckets_there).1
  have differ : list ≠ places := by simp at apart; exact apart.1.1
  refine ⟨globals ▸ list_is, globals ▸ places_is, ?_, ?_, length, fun place n is => by simp at is, fits, once, .inr ⟨by simp, fun hash bucket here => ?_⟩, ?_, sizes.moved globals fun n value whole => ?_⟩
  · rw [is, List.getElem?_set_ne (Ne.symm differ)]; exact kept _ values_there
  · rw [is, List.getElem?_set_self (by simp; omega)]; simp [Function.comp_def]
  · obtain ⟨low, rfl⟩ : hash < 4096 ∧ state.objects.length + hash = bucket := by
      obtain ⟨low, here⟩ := List.getElem?_eq_some_iff.mp here
      simp at low here; exact ⟨low, here⟩
    rw [is, List.getElem?_set_ne (by omega), List.getElem?_append_right (by omega), List.getElem?_replicate, ite_eq_left (by omega)]
    simp [members, numbers]
  · rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_map, List.mem_range, not_or]
      exact ⟨differ, by rintro ⟨_, _, rfl⟩; omega⟩
    · simp only [List.mem_map, List.mem_range]
      rintro ⟨_, _, rfl⟩; omega
    exact List.Pairwise.map _ (fun a b differ => by omega) List.nodup_range
  · rw [is]
    refine ((whole.among fun at_ low out held => ?_).later _).beside (kept _ buckets_there) (by rintro _ out rfl; simp at out)
    simp only [List.mem_cons, List.mem_map, not_or] at out held
    rcases held with is | is | ⟨_, _, is⟩ <;> omega
/-- One more big int kept: its place goes into the list its hash names. -/
theorem Keeping.added {n : Int} {b bucket : Nat} (keeping : Keeping state bigs list places values buckets) (full : buckets.length = 4096) (is : inWord n = false) (this : Signed state.objects (n < 0) n.natAbs (.object b) (· ∉ list :: places :: buckets)) (new : n ∉ bigs) (fit : Fits n.natAbs)
    (here : buckets[hashOf n]? = some bucket) (globals : now.globals = state.globals)
    (objects : now.objects = (state.objects.set bucket (.list (numbers (members bigs (hashOf n)) ++ [.int bigs.length]))).set list (.list (values.map Value.object ++ [.object b]))) :
    Keeping now (bigs ++ [n]) list places (values ++ [b]) buckets := by
  obtain ⟨list_is, places_is, values_there, buckets_there, length, each, fits, once, spread, apart, sizes⟩ := keeping
  have held : ∀ (hash : Nat) bucket, buckets[hash]? = some bucket → state.objects[bucket]? = some (.list (numbers (members bigs hash))) := by
    rcases spread with ⟨rfl, _⟩ | ⟨_, held⟩
    · simp at full
    · exact held
  have within : bucket ∈ buckets := List.mem_of_getElem? here
  have list_low := (List.getElem?_eq_some_iff.mp values_there).1
  have bucket_low := (List.getElem?_eq_some_iff.mp (held _ _ here)).1
  have apart' := apart
  simp only [List.nodup_cons, List.mem_cons, not_or] at apart
  obtain ⟨⟨list_places, list_out⟩, places_out, distinct⟩ := apart
  have list_bucket : list ≠ bucket := fun same => list_out (same ▸ within)
  have places_bucket : places ≠ bucket := fun same => places_out (same ▸ within)
  have first_there : (state.objects.set bucket (.list (numbers (members bigs (hashOf n)) ++ [.int bigs.length])))[list]? = some (.list (values.map Value.object)) := by
    rw [List.getElem?_set_ne (Ne.symm list_bucket)]; exact values_there
  have rest_stays (size : Nat) (value : Value) (whole : Whole state.objects size value (· ∉ list :: places :: buckets)) : Whole now.objects size value (· ∉ list :: places :: buckets) := by
    rw [objects]
    exact (whole.beside (held _ _ here) (by rintro _ out rfl; simp [within] at out)).beside first_there (by rintro _ out rfl; simp at out)
  have stays {negative : Bool} {size : Nat} {value : Value} (signed : Signed state.objects negative size value (· ∉ list :: places :: buckets)) : Signed now.objects negative size value (· ∉ list :: places :: buckets) := by
    rw [objects]
    exact (signed.beside (held _ _ here) (by rintro _ out rfl; simp [within] at out)).beside first_there (by rintro _ out rfl; simp at out)
  refine ⟨globals ▸ list_is, globals ▸ places_is, ?_, ?_, by simp [length], fun place m at_ => ?_, ?_, ?_, .inr ⟨full, fun hash other other_is => ?_⟩, apart', sizes.moved globals rest_stays⟩
  · rw [objects, List.getElem?_set_self (by simpa using list_low)]; simp
  · rw [objects, List.getElem?_set_ne list_places, List.getElem?_set_ne (Ne.symm places_bucket)]; exact buckets_there
  · by_cases old : place < bigs.length
    · rw [List.getElem?_append_left old] at at_
      obtain ⟨big, big_here, big_m, signed⟩ := each place m at_
      exact ⟨big, by rw [List.getElem?_append_left (by omega)]; exact big_here, big_m, stays signed⟩
    · rw [List.getElem?_append_right (by omega)] at at_
      obtain ⟨last, rfl⟩ : place - bigs.length = 0 ∧ n = m := by
        simpa [List.getElem?_singleton] using at_
      exact ⟨b, by rw [List.getElem?_append_right (by omega), length, last]; rfl, is, stays this⟩
  · intro m in_
    rcases List.mem_append.mp in_ with old | one
    · exact fits m old
    · obtain rfl : m = n := by simpa using one
      exact fit
  · rw [List.nodup_append]; exact ⟨once, by simp, by rintro a in_ _ one rfl; simp at one; exact new (one ▸ in_)⟩
  · have other_in := List.mem_of_getElem? other_is
    rw [objects, List.getElem?_set_ne (fun same => list_out (by rw [same]; exact other_in)), members_more]
    by_cases same : hashOf n = hash
    · subst same
      obtain rfl : bucket = other := by rw [here] at other_is; exact Option.some.inj other_is
      rw [List.getElem?_set_self bucket_low]; simp [numbers]
    · rw [List.getElem?_set_ne ?_, held _ _ other_is]
      · simp [same]
      · rintro rfl
        obtain ⟨a_in, a_is⟩ := List.getElem?_eq_some_iff.mp here
        obtain ⟨b_in, b_is⟩ := List.getElem?_eq_some_iff.mp other_is
        exact same (distinct.getElem_inj.mp (a_is.trans b_is.symm))
/-! ### The words of the lists of big ints and of places -/
theorem bigs_counted {items : List Value} {address : Nat} {post : Post} (there : state.objects[address]? = some (.list items)) (few : items.length < 2 ^ 31) :
    Calls inWords (key% "# (list<Big>) -> int") [.object address] state post ↔ post (.value (.int items.length)) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [operates_on, Program.operate, Program.outgrown, State.outgrown, inside, State.items, there, Int.natAbs_natCast _ ▸ word_said (n := (items.length : Int)) small]
theorem lists_counted {items : List Value} {address : Nat} {post : Post} (there : state.objects[address]? = some (.list items)) (few : items.length < 2 ^ 31) :
    Calls inWords (key% "# (list<list<int>>) -> int") [.object address] state post ↔ post (.value (.int items.length)) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [operates_on, Program.operate, Program.outgrown, State.outgrown, inside, State.items, there, Int.natAbs_natCast _ ▸ word_said (n := (items.length : Int)) small]
theorem lists_empty {items : List Value} {address : Nat} {post : Post} (there : state.objects[address]? = some (.list items)) (few : items.length < 2 ^ 31) :
    Calls inWords (key% "empty (list<list<int>>) -> bool") [.object address] state post ↔ post (.value (.truth (items = []))) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  limbs_do []
  refine (lists_counted (by exact there) few).mpr ?_
  limbs_do []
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
theorem big_added {items : List Value} {address : Nat} {item : Value} {post : Post} (there : state.objects[address]? = some (.list items)) (few : items.length < 2 ^ 30) :
    Calls inWords (key% "add (list<Big>, Big) -> ø") [.object address, item] state post ↔ post (.value .nothing) ⟨state.locals, state.globals, state.objects.set address (.list (items ++ [item])), state.world⟩ := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [operates_on, Program.operate, Program.outgrown, State.outgrown, inside, State.items, there, leastUnsaidLength, show ¬ 1073741824 ≤ items.length by omega]
theorem nothing_missing {post : Post} : Calls inWords (key% "missing (int?) -> bool") [.nothing] state post ↔ post (.value (.truth true)) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [operates_on, Program.operate, Program.outgrown, State.outgrown, inside]
theorem int_missing {n : Int} {post : Post} : Calls inWords (key% "missing (int?) -> bool") [.int n] state post ↔ post (.value (.truth false)) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [operates_on, Program.operate, Program.outgrown, State.outgrown, inside]
theorem int_taken {n : Int} (within : -2 ^ 62 ≤ n ∧ n < 2 ^ 62) {post : Post} : Calls inWords (key% "! (int?) -> int") [.int n] state post ↔ post (.value (.int n)) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  limbs_do [↓int_missing, value_held within]
/-- What `int_of` leaves: the int's word, and the big ints kept with at most one more; nothing but their own lists is written. -/
def Stored (state : State) (bigs : List Int) (list places : Nat) (buckets : List Nat) (n : Int) : Post := fun outcome after => ∃ value more values buckets',
  outcome = .value value ∧ Keeping after (bigs ++ more) list places values buckets' ∧ (∀ m ∈ more, m = n) ∧ Stands (bigs ++ more) n value ∧ Shares state after ∧ after.world = state.world ∧
  (∀ (address : Nat) object, state.objects[address]? = some object → address ∉ list :: places :: buckets → after.objects[address]? = some object) ∧
  ∀ address ∈ buckets', address ∈ buckets ∨ state.objects.length ≤ address
theorem member_is {bigs : List Int} {hash : Nat} {item : Int} (held : item ∈ members bigs hash) : ∃ place : Nat, item = place ∧ place < bigs.length := by
  obtain ⟨place, inside, rfl⟩ := List.mem_map.mp held
  exact ⟨place, rfl, List.mem_range.mp (List.mem_filter.mp inside).1⟩
theorem members_few (bigs : List Int) (hash : Nat) : (members bigs hash).length ≤ bigs.length := by
  simpa [members] using List.length_filter_le (fun place => decide (hashOf (bigs.getD place 0) = hash)) (List.range bigs.length)
theorem member_there {bigs : List Int} {n : Int} {place : Nat} (is : bigs[place]? = some n) : (place : Int) ∈ members bigs (hashOf n) :=
  List.mem_map.mpr ⟨place, List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp is).1, by simp [List.getD_eq_getElem?_getD, is]⟩, rfl⟩
/-- A choice that only makes what may be missing: what follows meets it made either way. -/
theorem made_or_there {condition : Prop} [Decidable condition] {make : Form} {state : State} {ends : Post} (middle : State → Prop) (making : condition → ∀ ends : Post, (∀ now, middle now → ends (.value .nothing) now) → does inWords make state ends)
    (there : ¬ condition → middle state) (tail : ∀ now, middle now → ends (.value .nothing) now) : Chooses (does inWords make state ends) (does inWords .nothing state ends) (.truth condition) := by
  by_cases is : condition
  · exact (chooses_yes is).mpr (making is ends tail)
  · exact (chooses_no is).mpr (tail _ (there is))
/-- What stands once the lists for the places are made. -/
def Ready (state : State) (bigs : List Int) (list places : Nat) (values buckets : List Nat) (n : Int) (b : Nat) (globals : List (String × Value)) (now : State) : Prop := ∃ buckets',
  Keeping now bigs list places values buckets' ∧ buckets'.length = 4096 ∧ now.read (variable% "b" ∈ "int_of (Big) -> int") = some (.object b) ∧ now.globals = globals ∧ now.world = state.world ∧
  Signed now.objects (n < 0) n.natAbs (.object b) (· ∉ list :: places :: buckets') ∧ (∀ (address : Nat) object, state.objects[address]? = some object → address ∉ list :: places :: buckets → now.objects[address]? = some object) ∧
  ∀ address ∈ buckets', address ∈ buckets ∨ state.objects.length ≤ address
set_option maxHeartbeats 1000000 in
theorem int_of_is {n : Int} {b size : Nat} {negative : Bool} (keeping : Keeping state bigs list places values buckets) (few : bigs.length < 2 ^ 29)
    (this : Signed state.objects negative size (.object b) (· ∉ list :: places :: buckets)) (is : signed negative size = n) (fits : Fits size) :
    Calls inWords (key% "int_of (Big) -> int") [.object b] state (Stored state bigs list places buckets n) := by
  obtain ⟨_, m, ⟨⟩, record, whole⟩ := id this
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  limbs_do [State.part, Object.fields, record]
  refine (small_size_is (by exact keeping.sizes.grown (List.prefix_refl _) (by rfl)) (by exact fun address late held => absurd (keeping.own _ held).1 (Nat.not_lt.mpr late))).then ?_
  rintro _ ⟨locals, globals, objects, world⟩ ⟨small_size, more, rfl, locals_is, objects_is, output_is, shares, sizes, small_whole⟩
  dsimp only at locals_is objects_is output_is
  subst locals_is objects_is output_is
  have grown : Keeping { state with globals, objects := state.objects ++ more } bigs list places values buckets := keeping.sized ⟨more, rfl⟩ shares (sizes.grown (List.prefix_refl _) rfl)
  limbs_do []
  refine (sizes_compared (by exact whole.anywhere.later more) (by exact small_whole.anywhere) fits (fits_word (by decide)) _).mpr ?_
  by_cases low : inWord n = true
  · have word := in_word_is.mp low
    obtain ⟨limbs, ⟨_, limbs_at, ⟨⟩, limbs_record, limbs_there, _⟩, rfl, bounded, topped⟩ := whole
    have limbs_few := fits_few topped fits
    have small_size : standing (worth limbs) 4611686018427387904 = -1 ∨ standing (worth limbs) 4611686018427387904 = 0 ∧ negative = true := by
      cases negative <;> simp only [signed, ite_true, ite_false, Bool.false_eq_true] at is <;> unfold standing
      · left; exact ite_eq_left (by omega)
      · by_cases less : worth limbs < 4611686018427387904
        · left; exact ite_eq_left less
        · right; rw [ite_eq_right less, ite_eq_left (by omega)]; exact ⟨rfl, rfl⟩
    have record_now := kept more record
    have limbs_record_now := kept more limbs_record
    have there_now := kept more limbs_there
    rcases small_size with stands | ⟨stands, rfl⟩ <;> rw [stands] <;> limbs_do [State.part, Object.fields, record_now, limbs_record_now]
    all_goals
      refine Calls.new (turned (by exact there_now) bounded (by omega)) ?_
      rintro _ rest ⟨out, rfl, after, made⟩
      limbs_do []
      refine (small_int_is (by exact kept rest record_now) (by exact made) bounded (by omega) (is ▸ low) _).mpr ?_
      limbs_do []
      refine ⟨_, [], values, buckets, by rw [is], by simpa using grown.grown (now := { state with globals, objects := state.objects ++ (more ++ rest) }) ⟨rest, by simp⟩ rfl, by simp, .inl ⟨low, rfl⟩, shares, rfl, fun address object there _ => kept rest (kept more there), fun address held => .inl held⟩
  · have big : inWord n = false := by simpa using low
    have word : ¬ (-2 ^ 62 ≤ n ∧ n < 2 ^ 62) := fun is => low (in_word_is.mpr is)
    obtain ⟨sign, size_is, stands⟩ : negative = decide (n < 0) ∧ size = n.natAbs ∧ (standing size 4611686018427387904 = 1 ∨ standing size 4611686018427387904 = 0 ∧ negative = false) := by
      cases negative <;> simp only [signed, ite_true, ite_false, Bool.false_eq_true] at is <;> unfold standing
      · refine ⟨by simp; omega, by omega, ?_⟩
        by_cases same : size = 4611686018427387904
        · right; rw [ite_eq_right (by omega), ite_eq_left same]; exact ⟨rfl, rfl⟩
        · left; rw [ite_eq_right (by omega), ite_eq_right same]
      · exact ⟨by simp; omega, by omega, .inl (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])⟩
    subst size_is
    have this : Signed state.objects (n < 0) n.natAbs (.object b) (· ∉ list :: places :: buckets) := sign ▸ this
    rcases stands with stands | ⟨stands, plain⟩
    all_goals
      rw [stands]
      try simp only [plain] at record
      limbs_do [State.part, Object.fields, kept more record, grown.places_is]
      refine (lists_empty (by exact grown.buckets_there) ?_).mpr ?_
      · rcases keeping.spread with ⟨rfl, _⟩ | ⟨full, _⟩ <;> simp [*]
      refine made_or_there (Ready state bigs list places values buckets n b globals) ?making ?there ?tail
      case there =>
        intro some_list
        rcases keeping.spread with ⟨rfl, _⟩ | ⟨full, _⟩
        · simp at some_list
        · exact ⟨buckets, grown.grown (List.prefix_refl _) rfl, full, by reads, rfl, rfl, this.later more, fun address object there _ => kept more there, fun address held => .inl held⟩
      case making =>
        intro none ends tail
        obtain rfl : buckets = [] := by simpa using none
        have no_bigs : bigs = [] := by
          rcases keeping.spread with ⟨_, none⟩ | ⟨full, _⟩
          · exact none
          · simp at full
        have places_low := (List.getElem?_eq_some_iff.mp grown.buckets_there).1
        limbs_do [↓hashes_does.calls]
        refine Meets.count (fun done now => now.read (variable% "first·" ∈ "int_of (Big) -> int") = some (.int 0) ∧ now.read (variable% "b" ∈ "int_of (Big) -> int") = some (.object b) ∧ now.globals = globals ∧ now.world = state.world ∧
          now.objects = (state.objects ++ more ++ List.replicate done (Object.list [])).set places (.list ((List.range done).map fun at_ => .object ((state.objects ++ more).length + at_)))) 4096 rfl (by decide) ?_ ?_ ?_
        · rintro done now within ⟨first_is, b_is, globals_is, world, objects⟩
          have places_is : now.globals.lookup (shared% "kept_places") = some (.object places) := globals_is ▸ grown.places_is
          have length : now.objects.length = (state.objects ++ more).length + done := by simp [objects]; omega
          have made_there : (now.objects ++ [Object.list []])[places]? = some (.list ((List.range done).map fun at_ => .object ((state.objects ++ more).length + at_))) := by
            refine kept _ ?_
            rw [objects]; exact List.getElem?_set_self (by rw [List.length_append]; exact Nat.lt_add_right _ places_low)
          have made := fun (other : State) (post : Post) there => list_added (state := other) (post := post) (address := places) (items := (List.range done).map fun at_ => .object ((state.objects ++ more).length + at_)) (item := .object now.objects.length) there (by simp; omega)
          limbs_do [first_is, places_is, ↓made, made_there]
          refine ⟨⟨by reads [first_is], by reads [b_is], globals_is, world, ?_⟩, by reads, by reads⟩
          rw [length, objects, List.range_succ, List.map_append, List.replicate_succ', ← List.append_assoc]
          have low : places < (state.objects ++ more).length := places_low
          simp only [List.set_append_left _ _ low, List.set_append_left _ _ (show places < ((state.objects ++ more).set places _ ++ List.replicate done (Object.list [])).length by simp at low ⊢; omega), List.length_append, List.map_singleton]
          rw [List.set_append_left _ _ (by rw [List.length_set]; exact low), List.set_set]
        · refine ⟨by reads [State.counting], by reads [State.counting], rfl, rfl, ?_⟩
          obtain ⟨within, is⟩ := List.getElem?_eq_some_iff.mp grown.buckets_there
          rw [List.replicate_zero, List.append_nil]
          exact ((congrArg _ is.symm).trans (List.set_getElem_self within)).symm
        · rintro now ⟨_, b_is, globals_is, world, objects⟩
          refine tail now ⟨_, grown.spread_out no_bigs globals_is objects, by simp, b_is, globals_is, world, ?_, ?_, ?_⟩
          · rw [objects]
            refine Signed.beside (((this.among (other := (· ∉ list :: places :: (List.range 4096).map ((state.objects ++ more).length + ·))) ?_).later more).later _) (kept _ grown.buckets_there) ?_
            · intro at_ low apart held
              simp only [List.mem_cons, List.mem_map, List.not_mem_nil, or_false, not_or, List.length_append] at apart held
              rcases held with is | is | ⟨_, _, is⟩ <;> omega
            · rintro _ apart rfl; simp at apart
          · intro address object there apart
            rw [objects, List.getElem?_set_ne (by rintro rfl; simp at apart)]
            exact kept _ (kept _ there)
          · intro address held
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp held
            right; rw [List.length_append]; omega
      case tail =>
        rintro now ⟨buckets', keeping', full, b_is, rfl, world, signed, stays, old⟩
        obtain ⟨_, m, ⟨⟩, record, limbs, ⟨_, limbs_at, ⟨⟩, limbs_record, limbs_there, limbs_out⟩, worth_is, bounded, topped⟩ := id signed
        have hash_is_of : hashed (n < 0) limbs = hashOf n := by rw [hashOf, limbs_are bounded topped, worth_is]
        have hash_small : hashOf n < 4096 := hash_low _ _
        have limbs_few := fits_few topped (worth_is ▸ fits)
        obtain ⟨bucket, bucket_is⟩ : ∃ bucket, buckets'[hashOf n]? = some bucket := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have bucket_there : now.objects[bucket]? = some (.list (numbers (members bigs (hashOf n)))) := by
          rcases keeping'.spread with ⟨rfl, _⟩ | ⟨_, held⟩
          · simp at full
          · exact held _ _ bucket_is
        have few_members := members_few bigs (hashOf n)
        limbs_do [keeping'.places_is, State.part, Object.fields, b_is, record, limbs_record]
        have hashed_now (start : Int) (start_is : start = if decide (n < 0) = true then 1 else 0) (other : State) (post : Post) (there : other.objects[limbs_at]? = some (.list (digits limbs))) :
            Calls inWords (key% "fold (list<int>, int, (int, int) -> int) -> int") [.object limbs_at, .int start, .function (key% "λ (fn λ, int, int) -> int" ∈ "int_of (Big) -> int") []] other post ↔ post (.value (.int (hashOf n))) other := by
          rw [start_is, ← hash_is_of]; exact hash_is there bounded (by omega) post
        have find_is (other : State) (same : other.objects = now.objects) (globals : other.globals = now.globals) (post : Post) : Calls inWords (key% "find (list<int>, (int) -> bool) -> int?") [.object bucket, .function (key% "λ (fn λ<Big>, int) -> bool" ∈ "int_of (Big) -> int") [(variable% "b" ∈ "int_of (Big) -> int", .object b)]] other post ↔
            post (.value ((((members bigs (hashOf n)).find? fun item => decide (bigs[item.toNat]? = some n)).map Value.int).getD .nothing)) other := by
          refine found (fun item => decide (bigs[item.toNat]? = some n)) (by rw [same]; exact bucket_there) (by omega) (fun item held => ?_) (fun item held inner post objects shares => ?_) post
          · obtain ⟨place, rfl, within⟩ := member_is held
            exact in_word_is.mpr (by omega)
          · obtain ⟨place, rfl, within⟩ := member_is held
            have kept_is : (bigs[(place : Int).toNat]? = some n) = (bigs[place] = n) := by simp [List.getElem?_eq_getElem within]
            simp only [kept_is]
            exact same_kept keeping' (by omega) (signed.among fun _ _ _ => trivial) fits within (objects.trans same) (shares.trans globals) post
        by_cases negative_is : n < 0
        all_goals
          first | (have at_least := Int.not_lt.mp negative_is; limbs_do [negative_is, at_least]) | (have below := Int.not_le.mpr negative_is; limbs_do [negative_is, below])
          first | rw [hashed_now 1 (by simp [negative_is]) now _ limbs_there] | rw [hashed_now 0 (by simp [negative_is]) now _ limbs_there]
          limbs_do []
          rw [list_there (inner := bucket) (state := now) keeping'.buckets_there (by rw [List.getElem?_map, bucket_is]; rfl) (by simp; omega)]
          limbs_do [b_is]
          rw [find_is _ (written_objects ..) rfl]
          cases first : (members bigs (hashOf n)).find? (fun item => decide (bigs[item.toNat]? = some n)) with
          | none =>
            have new : n ∉ bigs := fun held => by
              obtain ⟨place, is⟩ := List.getElem?_of_mem held
              simpa [is] using List.find?_eq_none.mp first _ (member_there is)
            have bigs_there := keeping'.values_there
            have length : (values.map Value.object).length = bigs.length := by simp [keeping'.length]
            have list_out : list ≠ bucket := fun same => (List.nodup_cons.mp keeping'.apart).1 (by rw [same]; exact List.mem_cons_of_mem _ (List.mem_of_getElem? bucket_is))
            have count_is := keeping'.length
            have few_places : (numbers (members bigs (hashOf n))).length = (members bigs (hashOf n)).length := by simp [numbers]
            have counted := fun (other : State) (post : Post) there => bigs_counted (state := other) (post := post) (address := list) (items := values.map Value.object) there (by omega)
            have place_added := fun (other : State) there => add_words (address := bucket) (items := numbers (members bigs (hashOf n))) (by omega) (.int bigs.length) other there
            have big_added := fun (other : State) (post : Post) there => big_added (state := other) (post := post) (address := list) (items := values.map Value.object) (item := .object b) there (by omega)
            have counted_after := fun (other : State) (post : Post) there => bigs_counted (state := other) (post := post) (address := list) (items := values.map Value.object ++ [.object b]) there (by simp; omega)
            have list_low := (List.getElem?_eq_some_iff.mp bigs_there).1
            limbs_do [↓nothing_missing, ↓truth_not, keeping'.list_is, ↓counted, bigs_there, length, ↓place_added, bucket_there, b_is, List.getElem?_set_ne (Ne.symm list_out), ↓big_added]
            limbs_do [↓small_word_is.calls, keeping'.list_is]
            refine (counted_after _ _ ?_).mpr ?_
            · exact List.getElem?_set_self (by simpa using list_low)
            limbs_do [length, ↓kept_word (place := bigs.length) (by omega)]
            have at_ : (bigs ++ [n])[bigs.length]? = some n := by simp
            have added := keeping'.added full big signed new fits bucket_is (now := ⟨state.locals, now.globals, (now.objects.set bucket (.list (numbers (members bigs (hashOf n)) ++ [.int bigs.length]))).set list (.list (values.map Value.object ++ [.object b])), now.world⟩) rfl rfl
            refine ⟨_, [n], values ++ [b], buckets', rfl, added, by simp, .inr ⟨bigs.length, rfl, at_⟩, shares, world, fun address object there apart => ?_, old⟩
            have low := (List.getElem?_eq_some_iff.mp there).1
            have not_list : list ≠ address := fun same => apart (by simp [same])
            have not_bucket : bucket ≠ address := by
              rintro rfl
              rcases old bucket (List.mem_of_getElem? bucket_is) with held | later
              · exact apart (by simp [held])
              · omega
            rw [List.getElem?_set_ne not_list, List.getElem?_set_ne not_bucket]
            exact stays address object there apart
          | some item =>
            obtain ⟨place, rfl, within⟩ := member_is (List.mem_of_find?_eq_some first)
            have here : bigs[place]? = some n := by simpa using List.find?_some first
            have small_place : inWord (place : Int) = true := small
            have low : place.log2 < leastUnsaidBits := by simpa using word_said small_place
            have box (state : State) : inWords.operate state "box" [.int place] = (state, .value (.int place)) := by word_computes [small_place, low]
            limbs_do [↓int_missing, ↓truth_not, ↓small_word_is.calls, value_held (a := place) (by omega), box, ↓int_taken (n := place) (by omega), ↓kept_word (place := place) (by omega)]
            exact ⟨_, [], values, buckets', rfl, by simpa using keeping'.grown (now := { now with locals := state.locals }) (List.prefix_refl _) rfl, by simp,
              .inr ⟨place, rfl, by simpa using here⟩, shares, world, stays, old⟩
end
rests_on int_of_is
end Language.Kernel.Runtime
