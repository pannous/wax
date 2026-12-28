/- How far the values of a block may be taken apart, and the record of what its checks found: the end of the kernel's `inductive_checked`. -/
import readied
import retyped
import tallying
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {written block : WrittenBlock} {held : List (Nat × Object)} {state : State} {post : Post} {keys : List Int}

/-! ### Its plain parts -/

theorem name_told {program : Program} {key : String} {value : Value} (is : state.read key = some value) (goes : post (.value value) state) : does program (.name key) state post := by unfold does; rw [is]; exact goes
theorem part_told {program : Program} {key word name : String} {address : Nat} {fields : List (String × Value)} {value : Value} (is : state.read key = some (.object address)) (there : state.objects[address]? = some (.record word fields)) (at_ : fields.lookup name = some value)
    (goes : post (.value value) state) : does program (.get (.name key) name) state post := by
  unfold does; refine name_told is ?_
  show There _ _
  rw [part_is there state name rfl, at_]; exact goes
theorem none_told {program : Program} (goes : post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.list []] }) : does program (.listed []) state post := by unfold does; unfold doesAll; exact goes

/-! ### How far -/

/-- What the check of a block found, as the record of the check and the list of its cases say it. -/
structure Tells_ (state : State) (level : Level) (indices : List Nat) (found : List (List CaseFound)) (one only : Bool) : Prop where
  check : ∃ b fields r, state.read (judging% "b") = some (.object b) ∧ state.objects[b]? = some (.record "BlockCheck" fields) ∧ fields.lookup "level" = some level.held ∧ fields.lookup "indices" = some (.object r) ∧ state.objects[r]? = some (.list (indices.map fun (count : Nat) => .int count))
  cases_ : ∃ value, state.read (judging% "cases") = some value ∧ Each state.objects (Each state.objects (FindsCase state.objects)) found value
  one_ : state.read (judging% "one") = some (.truth one)
  only_ : state.read (judging% "only_case") = some (.truth only)
  one_is : one = true ↔ found.length = 1
  only_is : only = true ↔ ∃ facts, found = [[facts]]
  count : indices.length = found.length
/-- The first case, where it is the only one. -/
theorem Each.only {objects : List Object} {found : CaseFound} {value : Value} (h : Each objects (Each objects (FindsCase objects)) [[found]] value) : ∃ outer inner address list, value = .object outer ∧ objects[outer]? = some (.list [.object inner]) ∧ objects[inner]? = some (.list [.object address]) ∧
    objects[address]? = some (.record "CaseFacts" [("fields", .int found.fields), ("recursive", .object list), ("small", .truth found.determined)]) ∧ objects[list]? = some (.list (found.recursive.map fun (place : Nat) => .int place)) := by
  obtain ⟨outer, items, rfl, there, count, each⟩ := h
  obtain ⟨_, at_, inner, items', rfl, there', count', each'⟩ := each 0 _ rfl
  obtain ⟨_, at_', address, list, rfl, there'', listed⟩ := each' 0 _ rfl
  obtain ⟨_, rfl⟩ := List.length_eq_one_iff.mp count
  obtain ⟨_, rfl⟩ := List.length_eq_one_iff.mp count'
  cases at_; cases at_'
  exact ⟨outer, inner, address, list, rfl, there, there', there'', listed⟩
theorem anywhere_told (easy : post.easy) {level : Level} {indices : List Nat} {found : List (List CaseFound)} {one only : Bool} (tells : Tells_ state level indices found one only)
    (goes : ∀ any locals, (any = true → (∀ given, level.value given ≠ 0) ∨ found = [[]] ∨ ∃ facts, found = [[facts]] ∧ facts.determined = true) → Tells_ (State.mk locals state.globals state.objects state.world) level indices found one only → post (.value (.truth any)) ⟨locals, state.globals, state.objects, state.world⟩) :
    does (checking depth) (judging_statement% 13 8) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  obtain ⟨⟨b, fields, r, b_is, b_there, level_is, indices_is, r_there⟩, ⟨value, cases_is, finds⟩, one_, only_, one_is, only_is, count⟩ := tells
  obtain ⟨never, gives, means⟩ := never_zero_is level
  have same (locals' : List (String × Value)) (a : (State.mk locals' globals objects world').read (judging% "b") = some (.object b)) (c : (State.mk locals' globals objects world').read (judging% "cases") = some value)
      (d : (State.mk locals' globals objects world').read (judging% "one") = some (.truth one)) (e : (State.mk locals' globals objects world').read (judging% "only_case") = some (.truth only)) : Tells_ (State.mk locals' globals objects world') level indices found one only :=
    ⟨⟨b, fields, r, a, b_there, level_is, indices_is, r_there⟩, ⟨value, c, finds⟩, d, e, one_is, only_is, count⟩
  turning [b_is, part_is b_there, level_is, ↓gives.calls]
  cases never
  case true =>
    turning []
    exact goes true _ (fun _ => .inl (means rfl)) (same _ (by carried b_is) (by carried cases_is) (by carried one_) (by carried only_))
  cases one
  case false =>
    turning [one_]
    exact goes false _ nofun (same _ (by carried b_is) (by carried cases_is) (by carried one_) (by carried only_))
  obtain ⟨cases_, rfl⟩ := List.length_eq_one_iff.mp (one_is.mp rfl)
  obtain ⟨outer, items, rfl, there, counted, each⟩ := id finds
  obtain ⟨_, at_, inner, items', rfl, there', count', -⟩ := each 0 _ rfl
  turning [one_, cases_is]
  onward cases_list_item _ _ (by exact there)
  rintro _ _ ⟨rfl, -, is⟩
  have is := is (by simp only [List.length_singleton] at counted; omega)
  simp only [Int.reduceSub, Int.toNat_zero] at is
  cases is.symm.trans at_
  turning []
  refine (facts_list_count _ (by exact there') _).mpr ?_
  turning [↓(same_ints _ _).calls]
  by_cases none : items' = []
  · subst none
    obtain rfl : cases_ = [] := List.eq_nil_of_length_eq_zero count'.symm
    turning []
    exact goes true _ (fun _ => .inr (.inl rfl)) (same _ (by carried b_is) (by carried cases_is) (by carried one_) (by carried only_))
  have some_ : ¬ (items'.length : Int) = 0 := by have := List.length_pos_iff.mpr none; omega
  cases only
  case false =>
    turning [some_, none, only_]
    exact goes false _ nofun (same _ (by carried b_is) (by carried cases_is) (by carried one_) (by carried only_))
  obtain ⟨facts, only_found⟩ := only_is.mp rfl
  cases only_found
  obtain ⟨_, _, address, list, same_, there1, there2, there3, -⟩ := Each.only finds
  cases same_
  turning [some_, none, only_, cases_is]
  onward cases_list_item _ _ (by exact there1)
  rintro _ _ ⟨rfl, -, is⟩
  have is := is (by simp)
  simp only [Int.reduceSub, Int.toNat_zero, List.getElem?_cons_zero, Option.some.injEq] at is
  subst is
  turning []
  onward facts_list_item _ _ (by exact there2)
  rintro _ _ ⟨rfl, -, is⟩
  have is := is (by simp)
  simp only [Int.reduceSub, Int.toNat_zero, List.getElem?_cons_zero, Option.some.injEq] at is
  subst is
  turning [part_is there3, List.lookup]
  exact goes facts.determined _ (fun yes => .inr (.inr ⟨facts, rfl, yes⟩)) (same _ (by carried b_is) (by carried cases_is) (by carried one_) (by carried only_))
rests_on anywhere_told
theorem plain_told (easy : post.easy) {level : Level} {indices : List Nat} {found : List (List CaseFound)} {one only : Bool} (tells : Tells_ state level indices found one only)
    (goes : ∀ plain, (plain = true → ∃ facts, found = [[facts]] ∧ indices = [0] ∧ facts.recursive = []) → post (.value (.truth plain)) state) : does (checking depth) (judging_statement% 13 9) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  obtain ⟨⟨b, fields, r, b_is, b_there, level_is, indices_is, r_there⟩, ⟨value, cases_is, finds⟩, one_, only_, one_is, only_is, count⟩ := tells
  cases only
  case false => turning [only_]; exact goes false nofun
  obtain ⟨facts, rfl⟩ := only_is.mp rfl
  obtain ⟨index, rfl⟩ := List.length_eq_one_iff.mp count
  obtain ⟨_, _, address, list, rfl, there1, there2, there3, there4⟩ := Each.only finds
  turning [only_, b_is, part_is b_there, indices_is]
  onward int_list_item _ _ (by exact r_there)
  rintro _ _ ⟨rfl, -, is⟩
  have is := is (by simp)
  simp only [Int.reduceSub, Int.toNat_zero, List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq] at is
  subst is
  turning [↓(same_ints _ _).calls]
  by_cases none : index = 0
  case neg => turning [show ¬ (index : Int) = 0 by omega, none]; exact goes false nofun
  subst none
  turning [cases_is]
  onward cases_list_item _ _ (by exact there1)
  rintro _ _ ⟨rfl, -, is⟩
  have is := is (by simp)
  simp only [Int.reduceSub, Int.toNat_zero, List.getElem?_cons_zero, Option.some.injEq] at is
  subst is
  turning []
  onward facts_list_item _ _ (by exact there2)
  rintro _ _ ⟨rfl, -, is⟩
  have is := is (by simp)
  simp only [Int.reduceSub, Int.toNat_zero, List.getElem?_cons_zero, Option.some.injEq] at is
  subst is
  turning [part_is there3, List.lookup]
  refine (empty_is _ (by exact there4) _).mpr ?_
  exact goes _ fun yes => ⟨facts, rfl, rfl, by simpa using yes⟩
rests_on plain_told
theorem one_case_told (easy : post.easy) {level : Level} {indices : List Nat} {found : List (List CaseFound)} {one only : Bool} (tells : Tells_ state level indices found one only)
    (goes : ∀ k, (k = true → ∃ facts, found = [[facts]] ∧ level.Same .zero ∧ facts.fields = 0) → post (.value (.truth k)) state) : does (checking depth) (judging_statement% 13 10) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  obtain ⟨⟨b, fields, r, b_is, b_there, level_is, indices_is, r_there⟩, ⟨value, cases_is, finds⟩, one_, only_, one_is, only_is, count⟩ := tells
  cases only
  case false => turning [only_]; exact goes false nofun
  obtain ⟨facts, rfl⟩ := only_is.mp rfl
  obtain ⟨_, _, address, list, rfl, there1, there2, there3, -⟩ := Each.only finds
  turning [only_, b_is, part_is b_there, level_is, ↓(is_zero_is level).calls]
  cases zero : level.isZero
  case false => turning []; exact goes false nofun
  turning [cases_is]
  onward cases_list_item _ _ (by exact there1)
  rintro _ _ ⟨rfl, -, is⟩
  have is := is (by simp)
  simp only [Int.reduceSub, Int.toNat_zero, List.getElem?_cons_zero, Option.some.injEq] at is
  subst is
  turning []
  onward facts_list_item _ _ (by exact there2)
  rintro _ _ ⟨rfl, -, is⟩
  have is := is (by simp)
  simp only [Int.reduceSub, Int.toNat_zero, List.getElem?_cons_zero, Option.some.injEq] at is
  subst is
  turning [part_is there3, List.lookup, ↓(same_ints _ _).calls]
  exact goes _ fun yes => ⟨facts, rfl, (Level.zero_is level).mp zero, by simpa using yes⟩
rests_on one_case_told

/-! ### The lists -/

theorem given_told (easy : post.easy) {w k : Value} {constants : List Term} (h : Beside world types s held state.objects) (w_is : state.read (judging% "written") = some w) (k_is : state.read (judging% "constants") = some k) (writes : Writes ((s.by held).seen state.objects) written w)
    (constants_ : AllHeld ((s.by held).seen state.objects) constants k) (closed : ∀ one ∈ constants, one.loose = 0) (long : constants.length = written.types.length)
    (goes : ∀ types' objects' value, Since world types (s.by held) state.objects types' objects' → Beside world types' s held objects' → Writes ((s.by held).seen objects') (written.turned (written.given · constants)) value → (∀ levels, Levelled ((s.by held).seen state.objects) levels w → Levelled ((s.by held).seen objects') levels value) → post (.value value) { state with objects := objects' }) :
    does (checking depth) (judging_statement% 13 0) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  turning [w_is, k_is]
  refine Calls.passes (types_given_goes (state := State.mk _ _ _ _) (by exact h) (by exact writes) (by exact constants_.fills closed) long) easy ?_
  rintro value _ ⟨types1, objects1, rfl, since1, h1, is, levelled⟩
  exact goes types1 objects1 value since1 h1 is levelled
rests_on given_told
theorem closed_told (easy : post.easy) {q : Nat} {fields : List (String × Value)} {l v : Value} (h : Beside world types s held state.objects) (c_is : state.read (judging% "c") = some (.object s.checker)) (plain_is : state.read (judging% "plain") = some (.object q))
    (plain_there : ((s.by held).seen state.objects)[q]? = some (.record "Unnested" fields)) (types_is : fields.lookup "types" = some l) (block_is : fields.lookup "block" = some v) (varies : Variables ((s.by held).seen state.objects) keys l) (writes : Writes ((s.by held).seen state.objects) block v)
    (long : keys.length = block.types.length) (apart : keys.Nodup) (known : ∀ key ∈ keys, ∃ type, typedBy types key = some type)
    (goes : ∀ types' objects' value, Since world types (s.by held) state.objects types' objects' → Beside world types' s held objects' → Writes ((s.by held).seen objects') (block.turned (Term.over false (block.entered keys))) value → (∀ levels, Levelled ((s.by held).seen state.objects) levels v → Levelled ((s.by held).seen objects') levels value) → post (.value value) { state with objects := objects' }) :
    does (checking depth) (judging_statement% 13 2) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  turning [c_is, plain_is, part_is (hide_sees plain_there (by nofun)), block_is]
  refine Calls.passes (plain_closed_goes (state := State.mk _ _ _ _) (by exact h) (by exact plain_there) types_is block_is (by exact varies) (by exact writes) long apart known) easy ?_
  rintro value _ ⟨types1, objects1, rfl, since1, h1, is, levelled⟩
  exact goes types1 objects1 value since1 h1 is levelled
rests_on closed_told
theorem nested_told (easy : post.easy) {q : Nat} {fields : List (String × Value)} {l n w k : Value} {nested constants : List Term} (h : Beside world types s held state.objects) (plain_is : state.read (judging% "plain") = some (.object q)) (w_is : state.read (judging% "written") = some w) (k_is : state.read (judging% "constants") = some k)
    (plain_there : ((s.by held).seen state.objects)[q]? = some (.record "Unnested" fields)) (types_is : fields.lookup "types" = some l) (nested_is : fields.lookup "nested" = some n) (varies : Variables ((s.by held).seen state.objects) keys l) (writes : Writes ((s.by held).seen state.objects) written w)
    (hn : AllHeld ((s.by held).seen state.objects) nested n) (hc : AllHeld ((s.by held).seen state.objects) constants k) (whole : ∀ one ∈ nested, one.loose = 0) (closed : ∀ one ∈ constants, one.loose = 0) (long : constants.length = written.types.length) (enough : written.types.length ≤ keys.length)
    (goes : ∀ types' objects' value, Since world types (s.by held) state.objects types' objects' → Beside world types' s held objects' → AllHeld ((s.by held).seen objects') (nested.map (Term.instead (keys.zip constants))) value → post (.value value) { state with objects := objects' }) :
    does (checking depth) (judging_statement% 13 3) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  turning [plain_is, w_is, k_is, part_is (hide_sees plain_there (by nofun)), nested_is]
  refine Calls.passes (nested_turned_goes (state := State.mk _ _ _ _) (by exact h) (by exact plain_there) types_is (by exact varies) (by exact writes) (by exact hn) (by exact hc) whole closed long enough).followed easy ?_
  rintro value _ ⟨types1, objects1, rfl, since1, h1, is⟩
  exact goes types1 objects1 value since1 h1 is
rests_on nested_told
theorem fields_told (easy : post.easy) {found : List (List CaseFound)} {value : Value} (h : Beside world types s held state.objects) (cases_is : state.read (judging% "cases") = some value) (finds : Each ((s.by held).seen state.objects) (Each ((s.by held).seen state.objects) (FindsCase ((s.by held).seen state.objects))) found value)
    (goes : ∀ types' objects' value, Since world types (s.by held) state.objects types' objects' → Beside world types' s held objects' → Each ((s.by held).seen objects') (PlacesHeld ((s.by held).seen objects')) (found.map fun cases => cases.map (·.fields)) value → post (.value value) { state with objects := objects' }) :
    does (checking depth) (judging_statement% 13 6) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  turning [cases_is]
  refine Calls.passes (types_fields_tallied (state := State.mk _ _ _ _) (by exact h) (by exact finds)) easy ?_
  rintro value _ ⟨types1, objects1, rfl, since1, h1, is⟩
  exact goes types1 objects1 value since1 h1 is
rests_on fields_told
theorem recursive_told (easy : post.easy) {found : List (List CaseFound)} {value : Value} (h : Beside world types s held state.objects) (cases_is : state.read (judging% "cases") = some value) (finds : Each ((s.by held).seen state.objects) (Each ((s.by held).seen state.objects) (FindsCase ((s.by held).seen state.objects))) found value)
    (goes : ∀ types' objects' value, Since world types (s.by held) state.objects types' objects' → Beside world types' s held objects' → Each ((s.by held).seen objects') (Each ((s.by held).seen objects') (PlacesHeld ((s.by held).seen objects'))) (found.map fun cases => cases.map (·.recursive)) value → post (.value value) { state with objects := objects' }) :
    does (checking depth) (judging_statement% 13 7) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  turning [cases_is]
  refine Calls.passes (types_recursive_tallied (state := State.mk _ _ _ _) (by exact h) (by exact finds)) easy ?_
  rintro value _ ⟨types1, objects1, rfl, since1, h1, is⟩
  exact goes types1 objects1 value since1 h1 is
rests_on recursive_told
theorem facts_made (a b c d e f g h i j k l : Value) (state : State) (post : Post) : Calls exported (key% "InductiveFacts (InductiveBlock, list<Term>, InductiveBlock, list<Term>, Level, list<int>, list<list<int>>, list<list<list<int>>>, bool, bool, bool, list<list<int>>) -> InductiveFacts") [a, b, c, d, e, f, g, h, i, j, k, l] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "InductiveFacts" [("block", a), ("types", b), ("plain", c), ("nested", d), ("level", e), ("indices", f), ("fields", g), ("recursive", h), ("any_motive", i), ("structure", j), ("k", k), ("cases", l)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
end Language.Kernel
