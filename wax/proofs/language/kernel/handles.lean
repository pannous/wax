/- An int past the small ones becomes the place of the one kept big int equal to it (`int_of` of wax/types/big.wax). -/
import spreading
namespace Language.Kernel.Runtime
open Language.Forms
set_option maxRecDepth 100000
section
variable {state now : State} {bigs : List Int} {list places : Nat} {values buckets : List Nat}
theorem Keeping.sized (keeping : Keeping state bigs list places values buckets) (more : state.objects <+: now.objects) (shares : Shares state now) (sizes : Sizes now (· ∉ list :: places :: buckets)) : Keeping now bigs list places values buckets := by
  obtain ⟨added, grown⟩ := more
  obtain ⟨list_is, places_is, values_there, buckets_there, length, each, fits, once, spread, apart, _⟩ := keeping
  refine ⟨(shares _ (by decide)).trans list_is, (shares _ (by decide)).trans places_is, grown ▸ kept _ values_there, grown ▸ kept _ buckets_there, length, fun place n is => ?_, fits, once, ?_, apart, sizes⟩
  · obtain ⟨big, here, big_n, signed⟩ := each place n is
    exact ⟨big, here, big_n, grown ▸ signed.later added⟩
  · exact spread.imp id fun ⟨all, held⟩ => ⟨all, fun hash bucket is => grown ▸ kept _ (held hash bucket is)⟩
theorem Sizes.moved {among other : Nat → Prop} (sizes : Sizes state among) (globals : now.globals = state.globals) (moves : ∀ n value, Whole state.objects n value among → Whole now.objects n value other) : Sizes now other :=
  ⟨fun value there => moves _ _ (sizes.past value (globals ▸ there))⟩
theorem Keeping.grown (keeping : Keeping state bigs list places values buckets) (more : state.objects <+: now.objects) (globals : now.globals = state.globals) : Keeping now bigs list places values buckets := keeping.sized more (.same globals) (keeping.sizes.grown more globals)
/-- One more big int kept: its place goes into the list its hash names. -/
theorem Keeping.added {n : Int} {b bucket : Nat} (keeping : Keeping state bigs list places values buckets) (some_lists : 2 ≤ buckets.length) (is : inWord n = false) (this : Signed state.objects (n < 0) n.natAbs (.object b) (· ∉ list :: places :: buckets)) (new : n ∉ bigs) (fit : Fits n.natAbs)
    (here : buckets[hashOf buckets.length n]? = some bucket) (globals : now.globals = state.globals)
    (objects : now.objects = (state.objects.set bucket (.list (numbers (members buckets.length bigs (hashOf buckets.length n)) ++ [.int bigs.length]))).set list (.list (values.map Value.object ++ [.object b]))) :
    Keeping now (bigs ++ [n]) list places (values ++ [b]) buckets := by
  obtain ⟨list_is, places_is, values_there, buckets_there, length, each, fits, once, spread, apart, sizes⟩ := keeping
  have held : ∀ (hash : Nat) bucket, buckets[hash]? = some bucket → state.objects[bucket]? = some (.list (numbers (members buckets.length bigs hash))) := by
    rcases spread with ⟨rfl, _⟩ | ⟨_, held⟩
    · simp at some_lists
    · exact held
  have few_lists : buckets.length ≤ max 64 (2 * (bigs ++ [n]).length) := by
    rcases spread with ⟨rfl, _⟩ | ⟨⟨_, few⟩, _⟩
    · simp
    · simp; omega
  have within : bucket ∈ buckets := List.mem_of_getElem? here
  have list_low := (List.getElem?_eq_some_iff.mp values_there).1
  have bucket_low := (List.getElem?_eq_some_iff.mp (held _ _ here)).1
  have apart' := apart
  simp only [List.nodup_cons, List.mem_cons, not_or] at apart
  obtain ⟨⟨list_places, list_out⟩, places_out, distinct⟩ := apart
  have list_bucket : list ≠ bucket := fun same => list_out (same ▸ within)
  have places_bucket : places ≠ bucket := fun same => places_out (same ▸ within)
  have first_there : (state.objects.set bucket (.list (numbers (members buckets.length bigs (hashOf buckets.length n)) ++ [.int bigs.length])))[list]? = some (.list (values.map Value.object)) := by
    rw [List.getElem?_set_ne (Ne.symm list_bucket)]; exact values_there
  have rest_stays (size : Nat) (value : Value) (whole : Whole state.objects size value (· ∉ list :: places :: buckets)) : Whole now.objects size value (· ∉ list :: places :: buckets) := by
    rw [objects]
    exact (whole.beside (held _ _ here) (by rintro _ out rfl; simp [within] at out)).beside first_there (by rintro _ out rfl; simp at out)
  have stays {negative : Bool} {size : Nat} {value : Value} (signed : Signed state.objects negative size value (· ∉ list :: places :: buckets)) : Signed now.objects negative size value (· ∉ list :: places :: buckets) := by
    rw [objects]
    exact (signed.beside (held _ _ here) (by rintro _ out rfl; simp [within] at out)).beside first_there (by rintro _ out rfl; simp at out)
  refine ⟨globals ▸ list_is, globals ▸ places_is, ?_, ?_, by simp [length], fun place m at_ => ?_, ?_, ?_, .inr ⟨⟨some_lists, few_lists⟩, fun hash other other_is => ?_⟩, apart', sizes.moved globals rest_stays⟩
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
    by_cases same : hashOf buckets.length n = hash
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
theorem member_is {count : Nat} {bigs : List Int} {hash : Nat} {item : Int} (held : item ∈ members count bigs hash) : ∃ place : Nat, item = place ∧ place < bigs.length := by
  obtain ⟨place, inside, rfl⟩ := List.mem_map.mp held
  exact ⟨place, rfl, List.mem_range.mp (List.mem_filter.mp inside).1⟩
theorem member_there (count : Nat) {bigs : List Int} {n : Int} {place : Nat} (is : bigs[place]? = some n) : (place : Int) ∈ members count bigs (hashOf count n) :=
  List.mem_map.mpr ⟨place, List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp is).1, by simp [List.getD_eq_getElem?_getD, is]⟩, rfl⟩
/-- A choice that only makes what may be missing: what follows meets it made either way. -/
theorem made_or_there {condition : Prop} [Decidable condition] {make : Form} {state : State} {ends : Post} (middle : State → Prop) (making : condition → ∀ ends : Post, (∀ now, middle now → ends (.value .nothing) now) → does inWords make state ends)
    (there : ¬ condition → middle state) (tail : ∀ now, middle now → ends (.value .nothing) now) : Chooses (does inWords make state ends) (does inWords .nothing state ends) (.truth condition) := by
  by_cases is : condition
  · exact (chooses_yes is).mpr (making is ends tail)
  · exact (chooses_no is).mpr (tail _ (there is))
/-- What stands once the lists for the places are made. -/
def Ready (state : State) (bigs : List Int) (list places : Nat) (values buckets : List Nat) (n : Int) (b : Nat) (globals : List (String × Value)) (now : State) : Prop := ∃ buckets',
  Keeping now bigs list places values buckets' ∧ 2 ≤ buckets'.length ∧ now.read (variable% "b" ∈ "int_of (Big) -> int") = some (.object b) ∧ now.globals = globals ∧ now.world = state.world ∧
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
      have number_of := fun (other : State) (post : Post) there => bigs_counted (state := other) (post := post) (address := list) (items := values.map Value.object) there (by simp [keeping.length]; omega)
      have few_lists : buckets.length ≤ 2 ^ 30 := by rcases keeping.spread with ⟨rfl, _⟩ | ⟨⟨_, _⟩, _⟩ <;> simp <;> omega
      limbs_do [State.part, Object.fields, kept more record, grown.places_is, grown.list_is, ↓number_of, grown.values_there, grown.buckets_there, keeping.length]
      refine (lists_counted (by exact grown.buckets_there) (by simp; omega)).mpr ?_
      simp only [on_value, doesAll]
      refine ((small_same (a := (values.map Value.object).length) (b := (buckets.map Value.object).length)).calls _ _).mpr ?_
      simp only [on_value]
      refine made_or_there (Ready state bigs list places values buckets n b globals) ?making ?there ?tail
      case there =>
        intro other_count
        rw [List.length_map, List.length_map, keeping.length] at other_count
        rcases keeping.spread with ⟨rfl, rfl⟩ | ⟨⟨some_lists, _⟩, _⟩
        · simp at other_count
        · exact ⟨buckets, grown.grown (List.prefix_refl _) rfl, some_lists, by reads, rfl, rfl, this.later more, fun address object there _ => kept more there, fun address held => .inl held⟩
      case making =>
        intro same_count ends tail
        rw [List.length_map, List.length_map, keeping.length] at same_count
        limbs_do []
        refine (spread_out_is (grown.grown (by exact List.prefix_refl _) (by rfl)) few (by omega)).then ?_
        rintro _ now ⟨rfl, locals, spread⟩
        limbs_do []
        have wide : widened bigs.length = max 64 (2 * bigs.length) := rfl
        have there_places := grown.buckets_there
        have stays := spread.stays
        have places_out : ∀ at_, at_ < (state.objects ++ more).length → at_ ∉ list :: places :: buckets → at_ ≠ places ∧ at_ ∉ list :: places :: (List.range (widened bigs.length)).map ((state.objects ++ more).length + ·) := by
          intro at_ low apart
          simp only [List.mem_cons, List.mem_map, not_or] at apart ⊢
          exact ⟨apart.2.1, apart.1, apart.2.1, by rintro ⟨_, _, rfl⟩; omega⟩
        refine tail now ⟨(List.range (widened bigs.length)).map ((state.objects ++ more).length + ·), (grown.grown (by exact List.prefix_refl _) (by rfl)).widened (by omega) (by omega) spread, by rw [List.length_map, List.length_range]; omega, by unfold State.read; rw [locals]; rfl, spread.globals, spread.world, (this.later more).still there_places stays places_out, ?_, ?_⟩
        · intro address object there apart
          exact stays _ _ (kept _ there) (by rintro rfl; simp at apart)
        · intro address held
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp held
          right; show state.objects.length ≤ (state.objects ++ more).length + _; rw [List.length_append]; omega
      case tail =>
        rintro now ⟨buckets', keeping', full, b_is, rfl, world, signed, stays, old⟩
        have few_lists : buckets'.length ≤ max 64 (2 * bigs.length) := by
          rcases keeping'.spread with ⟨rfl, _⟩ | ⟨⟨_, few⟩, _⟩
          · simp
          · exact few
        obtain ⟨_, m, ⟨⟩, record, limbs, ⟨_, limbs_at, ⟨⟩, limbs_record, limbs_there, limbs_out⟩, worth_is, bounded, topped⟩ := id signed
        have hash_small : hashOf buckets'.length n < buckets'.length := hash_low full _ _
        obtain ⟨bucket, bucket_is⟩ : ∃ bucket, buckets'[hashOf buckets'.length n]? = some bucket := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have bucket_there : now.objects[bucket]? = some (.list (numbers (members buckets'.length bigs (hashOf buckets'.length n)))) := by
          rcases keeping'.spread with ⟨rfl, _⟩ | ⟨_, held⟩
          · simp at full
          · exact held _ _ bucket_is
        have few_members := members_few buckets'.length bigs (hashOf buckets'.length n)
        have hashed_now := fun (other : State) (post : Post) (same : other.objects = now.objects) => hash_of_is (state := other) (post := post) full (by omega) (same ▸ signed) fits
        have count_of := fun (other : State) (post : Post) there => lists_counted (state := other) (post := post) (address := places) (items := buckets'.map Value.object) there (by simp; omega)
        have bucket_here := fun (other : State) (post : Post) there => list_there (post := post) (state := other) (address := places) (place := hashOf buckets'.length n) (inner := bucket) (items := buckets'.map Value.object) there (by rw [List.getElem?_map, bucket_is]; rfl) (by simp; omega)
        have find_is (other : State) (same : other.objects = now.objects) (globals : other.globals = now.globals) (post : Post) : Calls inWords (key% "find (list<int>, (int) -> bool) -> int?") [.object bucket, .function (key% "λ (fn λ<Big>, int) -> bool" ∈ "int_of (Big) -> int") [(variable% "b" ∈ "int_of (Big) -> int", .object b)]] other post ↔
            post (.value ((((members buckets'.length bigs (hashOf buckets'.length n)).find? fun item => decide (bigs[item.toNat]? = some n)).map Value.int).getD .nothing)) other := by
          refine found (fun item => decide (bigs[item.toNat]? = some n)) (by rw [same]; exact bucket_there) (by omega) (fun item held => ?_) (fun item held inner post objects shares => ?_) post
          · obtain ⟨place, rfl, within⟩ := member_is held
            exact in_word_is.mpr (by omega)
          · obtain ⟨place, rfl, within⟩ := member_is held
            have kept_is : (bigs[(place : Int).toNat]? = some n) = (bigs[place] = n) := by simp [List.getElem?_eq_getElem within]
            simp only [kept_is]
            exact same_kept keeping' (by omega) (signed.among fun _ _ _ => trivial) fits within (objects.trans same) (shares.trans globals) post
        limbs_do [keeping'.places_is, b_is, ↓count_of, keeping'.buckets_there, ↓hashed_now, ↓bucket_here]
        rw [find_is _ (written_objects ..) rfl]
        cases first : (members buckets'.length bigs (hashOf buckets'.length n)).find? (fun item => decide (bigs[item.toNat]? = some n)) with
        | none =>
          have new : n ∉ bigs := fun held => by
            obtain ⟨place, is⟩ := List.getElem?_of_mem held
            simpa [is] using List.find?_eq_none.mp first _ (member_there _ is)
          have bigs_there := keeping'.values_there
          have length : (values.map Value.object).length = bigs.length := by simp [keeping'.length]
          have list_out : list ≠ bucket := fun same => (List.nodup_cons.mp keeping'.apart).1 (by rw [same]; exact List.mem_cons_of_mem _ (List.mem_of_getElem? bucket_is))
          have count_is := keeping'.length
          have few_places : (numbers (members buckets'.length bigs (hashOf buckets'.length n))).length = (members buckets'.length bigs (hashOf buckets'.length n)).length := by simp [numbers]
          have counted := fun (other : State) (post : Post) there => bigs_counted (state := other) (post := post) (address := list) (items := values.map Value.object) there (by omega)
          have place_added := fun (other : State) there => add_words (address := bucket) (items := numbers (members buckets'.length bigs (hashOf buckets'.length n))) (by omega) (.int bigs.length) other there
          have big_added := fun (other : State) (post : Post) there => big_added (state := other) (post := post) (address := list) (items := values.map Value.object) (item := .object b) there (by omega)
          have counted_after := fun (other : State) (post : Post) there => bigs_counted (state := other) (post := post) (address := list) (items := values.map Value.object ++ [.object b]) there (by simp; omega)
          have list_low := (List.getElem?_eq_some_iff.mp bigs_there).1
          limbs_do [↓nothing_missing, ↓truth_not, keeping'.list_is, ↓counted, bigs_there, length, ↓place_added, bucket_there, b_is, List.getElem?_set_ne (Ne.symm list_out), ↓big_added]
          limbs_do [↓small_word_is.calls, keeping'.list_is]
          refine (counted_after _ _ ?_).mpr ?_
          · exact List.getElem?_set_self (by simpa using list_low)
          limbs_do [length, ↓kept_word (place := bigs.length) (by omega)]
          have at_ : (bigs ++ [n])[bigs.length]? = some n := by simp
          have added := keeping'.added full big signed new fits bucket_is (now := ⟨state.locals, now.globals, (now.objects.set bucket (.list (numbers (members buckets'.length bigs (hashOf buckets'.length n)) ++ [.int bigs.length]))).set list (.list (values.map Value.object ++ [.object b])), now.world⟩) rfl rfl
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
