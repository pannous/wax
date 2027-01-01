/- The hash and the search by which a big int is kept once (wax/types/big.wax), in the machine's words alone. -/
import kept
namespace Language.Kernel.Runtime
open Language.Forms
set_option maxRecDepth 100000
/-- The limbs of a number, the lowest first. -/
def limbsOf (n : Nat) : List Nat := if h : n = 0 then [] else n % 1000000000 :: limbsOf (n / 1000000000)
termination_by n
decreasing_by omega
/-- A number has one list of limbs without a zero on top. -/
theorem limbs_are {limbs : List Nat} (bounded : Bounded limbs) (topped : Topped limbs) : limbs = limbsOf (worth limbs) := by
  induction limbs with
  | nil => simp [worth, limbsOf]
  | cons limb limbs ih =>
    have low : limb < 1000000000 := bounded limb (by simp)
    have rest := ih (fun other is => bounded other (by simp [is])) (fun other is => topped other (by
      cases limbs with
      | nil => simp at is
      | cons => simpa using is))
    have some_worth : limb + 1000000000 * worth limbs ≠ 0 := by
      intro none
      have zero : limb = 0 := by omega
      have nothing : worth limbs = 0 := by omega
      rw [nothing] at rest
      have : limbs = [] := by rw [rest]; simp [limbsOf]
      subst this
      exact topped limb (by simp) zero
    rw [limbsOf, dite_eq_right (by simpa [worth] using some_worth)]
    simp only [worth]
    rw [show (limb + 1000000000 * worth limbs) % 1000000000 = limb by omega, show (limb + 1000000000 * worth limbs) / 1000000000 = worth limbs by omega, ← rest]
theorem factor_does : Gives inWords (key% "HASH_FACTOR () -> int" ∈ "λ (fn λ<int>, int, int) -> int") [] (.int 31) := by small_does []
/-- The number of the list, of so many, a big int's place is kept in. -/
def hashed (count : Nat) (negative : Bool) (limbs : List Nat) : Nat := limbs.foldl (fun hash limb => (hash * 31 + limb) % count) (if negative then 1 else 0)
theorem hash_low {count : Nat} (some_lists : 2 ≤ count) (negative : Bool) (limbs : List Nat) : hashed count negative limbs < count := by
  have : ∀ start, start < count → limbs.foldl (fun hash limb => (hash * 31 + limb) % count) start < count := by
    induction limbs with
    | nil => intro start low; exact low
    | cons limb limbs ih => intro start _; exact ih _ (Nat.mod_lt _ (by omega))
  exact this _ (by cases negative <;> simp <;> omega)
theorem hash_is {count : Nat} {negative : Bool} {limbs : List Nat} {address : Nat} {state : State} (some_lists : 2 ≤ count) (few_lists : count ≤ 2 ^ 30) (there : state.objects[address]? = some (.list (digits limbs))) (bounded : Bounded limbs) (few : limbs.length < 2 ^ 30) (post : Post) :
    Calls inWords (key% "fold (list<int>, int, (int, int) -> int) -> int") [.object address, .int (if negative then 1 else 0), .function (key% "λ (fn λ<int>, int, int) -> int" ∈ "hash_of (Big, int) -> int") [(variable% "count" ∈ "hash_of (Big, int) -> int", .int count)]] state post ↔
      post (.value (.int (hashed count negative limbs))) state := by
  have length : (limbs.map fun limb : Nat => (limb : Int)).length = limbs.length := by simp
  have numbers_are : numbers (limbs.map fun limb : Nat => (limb : Int)) = digits limbs := by simp [numbers, digits]
  have := folded (fun done => (hashed count negative (limbs.take done) : Int)) (numbers_are ▸ there) (by omega) (fun item is => by
      obtain ⟨limb, held, rfl⟩ := List.mem_map.mp is
      exact limb_small (bounded _ held)) (fun done within now post same => ?_) post (key := key% "λ (fn λ<int>, int, int) -> int" ∈ "hash_of (Big, int) -> int") (held := [(variable% "count" ∈ "hash_of (Big, int) -> int", .int count)])
  · rw [length, List.take_length] at this
    cases negative <;> simpa [hashed] using this
  rw [length] at within
  have limb_low := bounded _ (List.getElem_mem within)
  have before := hash_low some_lists negative (limbs.take done)
  have next : hashed count negative (limbs.take (done + 1)) = (hashed count negative (limbs.take done) * 31 + limbs[done]) % count := by
    rw [List.take_succ_eq_append_getElem within]; simp only [hashed, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [List.getElem_map, next]
  generalize hashed count negative (limbs.take done) = hash at *
  generalize limbs[done] = limb at *
  have lower : (hash * 31 + limb) % count < count := Nat.mod_lt _ (by omega)
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  clear next
  have big : ((hash : Int) * 31 + limb) % count = ((hash * 31 + limb) % count : Nat) := by simp
  generalize (hash * 31 + limb) % count = rest at *
  have product := small_product (a := hash) (b := 31) (by omega) (by omega) small
  limbs_do [↓factor_does.calls, ↓product.calls, big]
rests_on hash_is
/-- The number of the list an int's place is kept in. -/
def hashOf (count : Nat) (n : Int) : Nat := hashed count (n < 0) (limbsOf n.natAbs)
/-- `hash_of` of a Big that is an int. -/
theorem hash_of_is {count b : Nat} {n : Int} {among : Nat → Prop} {state : State} (some_lists : 2 ≤ count) (few_lists : count ≤ 2 ^ 30) (this : Signed state.objects (n < 0) n.natAbs (.object b) among) (fits : Fits n.natAbs) (post : Post) :
    Calls inWords (key% "hash_of (Big, int) -> int") [.object b, .int count] state post ↔ post (.value (.int (hashOf count n))) state := by
  obtain ⟨_, _, ⟨⟩, record, limbs, ⟨limbs_at, list, ⟨⟩, limbs_record, limbs_there, _⟩, worth_is, bounded, topped⟩ := this
  have limbs_few := fits_few topped (worth_is ▸ fits)
  have limbs_there : state.objects[list]? = some (.list (digits limbs)) := limbs_there
  have same : hashed count (n < 0) limbs = hashOf count n := by rw [hashOf, limbs_are bounded topped, worth_is]
  have folds := fun (now : State) (there : now.objects[list]? = some (.list (digits limbs))) => hash_is (negative := decide (n < 0)) some_lists few_lists there bounded (by omega)
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  rw [← same]
  by_cases negative : n < 0
  · have below := Int.not_le.mpr negative
    simp only [negative, decide_true, ite_true] at folds record ⊢
    limbs_do [State.part, Object.fields, record, limbs_record, ↓folds, limbs_there]
  · have at_least := Int.not_lt.mp negative
    simp only [negative, decide_false, Bool.false_eq_true, ite_false] at folds record ⊢
    limbs_do [State.part, Object.fields, record, limbs_record, ↓folds, limbs_there]
rests_on hash_of_is
/-- The places of the ints with this hash. -/
def members (count : Nat) (bigs : List Int) (hash : Nat) : List Int := ((List.range bigs.length).filter fun place => hashOf count (bigs.getD place 0) = hash).map Int.ofNat
theorem members_more (count : Nat) (bigs : List Int) (n : Int) (hash : Nat) : members count (bigs ++ [n]) hash = members count bigs hash ++ if hashOf count n = hash then [(bigs.length : Int)] else [] := by
  have before : (List.range bigs.length).filter (fun place => decide (hashOf count ((bigs ++ [n]).getD place 0) = hash)) = (List.range bigs.length).filter fun place => hashOf count (bigs.getD place 0) = hash := by
    apply List.filter_congr; intro place is
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (List.mem_range.mp is)]
  simp only [members, List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.map_append, before]
  by_cases same : hashOf count n = hash <;> simp [same]
/-- The big ints the program keeps: each once, its place in the list its hash names. The lists are the program's own, no limbs stand in them. -/
structure Keeping (state : State) (bigs : List Int) (list places : Nat) (values buckets : List Nat) : Prop where
  list_is : state.globals.lookup (shared% "kept_bigs") = some (.object list)
  places_is : state.globals.lookup (shared% "kept_places") = some (.object places)
  values_there : state.objects[list]? = some (.list (values.map Value.object))
  buckets_there : state.objects[places]? = some (.list (buckets.map Value.object))
  length : values.length = bigs.length
  each : ∀ (place : Nat) (n : Int), bigs[place]? = some n → ∃ big, values[place]? = some big ∧ inWord n = false ∧ Signed state.objects (n < 0) n.natAbs (.object big) (· ∉ list :: places :: buckets)
  fits : ∀ n ∈ bigs, Fits n.natAbs
  once : bigs.Nodup
  spread : buckets = [] ∧ bigs = [] ∨ (2 ≤ buckets.length ∧ buckets.length ≤ max 64 (2 * bigs.length)) ∧ ∀ (hash : Nat) bucket, buckets[hash]? = some bucket → state.objects[bucket]? = some (.list (numbers (members buckets.length bigs hash)))
  apart : (list :: places :: buckets).Nodup
  sizes : Sizes state (· ∉ list :: places :: buckets)
/-- The word an int is, where these are the big ints kept: its own where it is small, else 2^62 and its place among them. -/
def Stands (bigs : List Int) (n : Int) (value : Value) : Prop := (inWord n = true ∧ value = .int n) ∨ ∃ place : Nat, value = .bare (4611686018427387904 + place) ∧ bigs[place]? = some n
theorem Stands.more {bigs : List Int} {n : Int} {value : Value} (more : List Int) (h : Stands bigs n value) : Stands (bigs ++ more) n value :=
  h.imp id fun ⟨place, is, there⟩ => ⟨place, is, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1]; exact there⟩
/-- Whether the int kept at a place is this one. -/
theorem same_kept {bigs : List Int} {list places : Nat} {values buckets : List Nat} {state now : State} (keeping : Keeping state bigs list places values buckets) (few : bigs.length < 2 ^ 30)
    {n : Int} {place b : Nat} (this : Signed state.objects (n < 0) n.natAbs (.object b)) (fits : Fits n.natAbs) (within : place < bigs.length) (same : now.objects = state.objects) (globals : now.globals = state.globals) (post : Post) :
    Calls inWords (key% "λ (fn λ<Big>, int) -> bool" ∈ "int_of (Big) -> int") [.int place] now post [(variable% "b" ∈ "int_of (Big) -> int", .object b)] ↔ post (.value (.truth (bigs[place] = n))) now := by
  obtain ⟨big, here, _, a, p, ⟨⟩, arecord, awhole⟩ := keeping.each place _ (List.getElem?_eq_getElem within)
  obtain ⟨b, q, ⟨⟩, brecord, bwhole⟩ := this
  have here_now : now.objects[list]? = some (.list (values.map Value.object)) := same ▸ keeping.values_there
  have list_is : now.globals.lookup (shared% "kept_bigs") = some (.object list) := globals ▸ keeping.list_is
  have length : (values.map Value.object).length = bigs.length := by simp [keeping.length]
  have big_here := fun post now there => big_there (post := post) (state := now) (address := list) (place := place) (big := big) (items := values.map Value.object) there (by simp [here]) (by omega)
  have arecord_now := same ▸ arecord
  have brecord_now := same ▸ brecord
  have awhole_now := same ▸ awhole.anywhere
  have bwhole_now := same ▸ bwhole
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  limbs_do [State.part, Object.fields, list_is, ↓big_here, here_now, arecord_now, brecord_now, ↓truths_same]
  refine ⟨fun signs => (sizes_compared (by exact awhole_now) (by exact bwhole_now) (keeping.fits _ (List.getElem_mem within)) fits _).mpr ?_, fun signs same => signs (by rw [same])⟩
  limbs_do []
  unfold standing; split <;> (try split) <;> simp <;> omega
end Language.Kernel.Runtime
