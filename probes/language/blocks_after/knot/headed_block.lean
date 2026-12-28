/- The block's parameters entered, its nested types made plain, and its headers and cases checked: the kernel's `inductive_checked` from its parameters to its cases. -/
import readied
import parametered
import unwinding
import headers
import finding
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {block : WrittenBlock} {held : List (Nat × Object)} {state : State} {post : Post} {T : Nat} {keys : List Int}

theorem parameters_made (depth : Nat) (easy : post.easy) {v : Value} (h : Beside world types s held state.objects) (c_is : state.read (judging% "c") = some (.object s.checker)) (block_is : state.read (judging% "block") = some v)
    (writes : Writes ((s.by held).seen state.objects) block v) (fits : ∀ type ∈ block.types, Fit world types 0 type.type)
    (goes : ∀ types' objects' value first entered rest, Since world types (s.by held) state.objects types' objects' → Beside world types' s held objects' → block.types[0]? = some first → Entrance world types types' first.type entered rest → entered.length = block.parameters →
      Variables ((s.by held).seen objects') (entered.map (·.1)) value → post (.value value) (({ state with objects := objects' } : State).write (judging% "parameters") value)) : does (checking depth) (judging_statement% 6) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  turning [c_is, block_is]
  onward parameters_entered_goes depth (state := State.mk _ _ _ _) (by exact h) (by exact writes) fits
  rintro value _ ⟨types1, objects1, rfl, since1, h1, first, entered, rest, is, entrance, long, varies⟩
  turning []
  exact goes types1 objects1 value first entered rest since1 h1 is entrance long varies
rests_on parameters_made

theorem plain_made (whole : world.Whole) (owned : world.Owned) (depth : Nat) (easy : post.easy) {v p : Value} {items : List Value} {parameters : List (Int × Term)} (h : Beside world types s [(T, .list items)] state.objects) (c_is : state.read (judging% "c") = some (.object s.checker))
    (block_is : state.read (judging% "block") = some v) (parameters_is : state.read (judging% "parameters") = some p) (types_is : state.read (judging% "types") = some (.object T))
    (writes : Writes ((s.by [(T, .list items)]).seen state.objects) block v) (parameters_ : Variables ((s.by [(T, .list items)]).seen state.objects) (parameters.map (·.1)) p) (long : items.length = keys.length)
    (each : ∀ (place : Nat) key, keys[place]? = some key → ∃ item, items[place]? = some item ∧ Varies ((s.by [(T, .list items)]).seen state.objects) key item)
    (stood : (Nesting.mk parameters keys []).Stood world types block [] 0) (fits : ∀ type ∈ block.types, (familyKind world).fits types type)
    (goes : ∀ types' objects' nesting made plain value, Since world types (s.by [(T, .list items)]) state.objects types' objects' → Beside world types' s [] objects' → Unwound world (typedBy types) ⟨parameters, keys, []⟩ nesting block made plain types' →
      Unwinds nesting block made plain T (Levelled ((s.by [(T, .list items)]).seen state.objects) · v) ((s.by []).seen objects') value → post (.value value) (({ state with objects := objects' } : State).write (judging% "plain") value)) : does (checking depth) (judging_statement% 7) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  turning [c_is, block_is, parameters_is, types_is]
  onward unnested_goes whole owned depth (state := State.mk _ _ _ _) (by exact h) (by exact writes) (by exact parameters_) long each stood fits
  rintro value _ ⟨types1, objects1, nesting, made, plain, rfl, since1, h1, unwound, unwinds⟩
  turning []
  exact goes types1 objects1 nesting made plain value since1 h1 unwound unwinds
rests_on plain_made

theorem block_check_made (a b c d e f : Value) (state : State) (post : Post) : Calls exported (key% "BlockCheck (InductiveBlock, Checker, list<Term>, list<Term>, Level, list<int>) -> BlockCheck") [a, b, c, d, e, f] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "BlockCheck" [("block", a), ("c", b), ("parameters", c), ("types", d), ("level", e), ("indices", f)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
theorem check_made (easy : post.easy) {q r : Nat} {c v p t n : Value} (long : state.objects.length = r) (c_is : state.read (judging% "c") = some c) (plain_is : state.read (judging% "plain") = some (.object q)) (parameters_is : state.read (judging% "parameters") = some p)
    (there : state.objects[q]? = some (.record "Unnested" [("block", v), ("types", t), ("nested", n)]))
    (goes : post (.value (.object (r + 1))) (({ state with objects := (state.objects ++ [.list []]) ++ [.record "BlockCheck" [("block", v), ("c", c), ("parameters", p), ("types", t), ("level", Level.zero.held), ("indices", .object r)]] } : State).write (judging% "b") (.object (r + 1)))) :
    does (checking depth) (judging_statement% 8) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  subst long
  turning [c_is, plain_is, parameters_is, part_is there, List.lookup]
  refine (block_check_made _ _ _ _ _ _ _ _).mpr ?_
  turning []
  simpa [Level.held] using goes
rests_on check_made

theorem headers_right (whole : world.Whole) (depth : Nat) (easy : post.easy) {parameters : List Int} {b r : Nat} {fields : List (String × Value)} {w : Value} (h : Beside world types s [(b, .record "BlockCheck" fields), (r, .list [])] state.objects) (shares : state.globals = s.shared) (b_is : state.read (judging% "b") = some (.object b))
    (enters : Enters s keys parameters ((s.by [(b, .record "BlockCheck" fields), (r, .list [])]).seen state.objects) fields) (level : fields.lookup "level" = some Level.zero.held) (indices : fields.lookup "indices" = some (.object r))
    (block_is : fields.lookup "block" = some w) (writes : Writes ((s.by [(b, .record "BlockCheck" fields), (r, .list [])]).seen state.objects) block w) (known : ∀ key ∈ parameters, ∃ type, typedBy types key = some type) (fits : ∀ type ∈ block.types, Fit world types 0 type.type)
    (goes : ∀ value types' objects', Since world types (s.by [(b, .record "BlockCheck" fields), (r, .list [])]) state.objects types' objects' → Headed world s b r fields [] keys parameters block block.types.length types' objects' → post (.value value) { state with objects := objects' }) :
    does (checking depth) (judging_statement% 9) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  turning [b_is]
  refine Calls.passes (headers_checked_goes depth (fun below _ => kernel whole below) rfl (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact enters) level indices block_is (by exact writes) known fits) easy ?_
  rintro value _ ⟨types1, objects1, rfl, since1, headed⟩
  exact goes value types1 objects1 since1 headed
rests_on headers_right

theorem cases_right (whole : world.Whole) (depth : Nat) (easy : post.easy) {frame : Frame} {b q : Nat} {fields unnested : List (String × Value)} {w : Value} (h : Beside world types s held state.objects) (at_ : (b, .record "BlockCheck" fields) ∈ held) (shares : state.globals = s.shared)
    (plain_is : state.read (judging% "plain") = some (.object q)) (b_is : state.read (judging% "b") = some (.object b)) (checks : Checks s frame ((s.by held).seen state.objects) fields)
    (block_is : fields.lookup "block" = some w) (plain_there : ((s.by held).seen state.objects)[q]? = some (.record "Unnested" unnested)) (plain_block : unnested.lookup "block" = some w) (writes : Writes ((s.by held).seen state.objects) block w)
    (known : ∀ key ∈ frame.parameters, ∃ type, typedBy types key = some type) (apart : frame.parameters.Nodup) (fits : ∀ type ∈ block.types, ∀ case ∈ type.cases, Fit world types 0 case)
    (goes : ∀ types' objects' value found, Since world types (s.by held) state.objects types' objects' → Beside world types' s held objects' → Each ((s.by held).seen objects') (Each ((s.by held).seen objects') (FindsCase ((s.by held).seen objects'))) found value →
      BlockHolds world frame block found (typedBy types') → post (.value value) (({ state with objects := objects' } : State).write (judging% "cases") value)) : does (checking depth) (judging_statement% 10) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  obtain ⟨_, _, _, rfl, there, _, items, rfl, listed, long, -⟩ := id writes
  turning [plain_is, b_is, part_is (hide_sees plain_there (by nofun)), plain_block, part_is (hide_sees there (by nofun)), List.lookup]
  refine (family_list_count _ (by exact hide_sees listed (by nofun)) _).mpr ?_
  turning []
  refine (range_makes _ _ _ _).mpr ?_
  turning []
  have made := h.makes [.record "Range" [("from", .int 1), ("last", .int items.length)]]
  have ranges := h.stands.sees_new (more := [.record "Range" [("from", .int 1), ("last", .int items.length)]]) (object := .record "Range" [("from", .int 1), ("last", .int items.length)]) (Nat.le_refl _) (by simp)
  onward (Beside.goes (state := State.mk _ _ _ _) (by exact made.2) fun places stands sees => stands.makes (range_list 1 items.length items.length (by omega) (State.hiding _ (State.mk _ _ _ _)) objects.length (sees ranges (by nofun))) fun sees is => is.seen sees)
  rintro _ _ ⟨types1, objects1, rfl, since1, h1, ints_at, rfl, ints_there⟩
  have since := made.1.then since1
  have plain_at : ∀ objects, (State.mk locals globals objects world').read (judging% "plain") = some (.object q) := fun _ => plain_is
  have b_at : ∀ objects, (State.mk locals globals objects world').read (judging% "b") = some (.object b) := fun _ => b_is
  turning [plain_at, b_at]
  onward types_checked_goes depth (fun below _ => kernel whole below) (frame := frame) (state := State.mk _ _ _ _) (by exact h1) at_ (by exact shares) (by exact checks.seen since.sees) block_is (by exact since.sees plain_there (by nofun)) plain_block (by exact writes.seen since.sees)
    (fun key is => let ⟨type, is⟩ := known key is; ⟨type, since.extends is⟩) apart (by rw [← long]; exact ints_there) (fun type among case among' => since.fits (fits type among case among'))
  rintro value _ ⟨types2, objects2, rfl, since2, h2, found, finds, holds⟩
  turning []
  exact goes types2 objects2 value found (since.then since2) h2 finds holds
rests_on cases_right

/-- Whether the block is one type, and whether that has one case. -/
theorem one_told (easy : post.easy) {q : Nat} {fields : List (String × Value)} {v : Value} (plain_is : state.read (judging% "plain") = some (.object q)) (there : state.objects[q]? = some (.record "Unnested" fields)) (block_is : fields.lookup "block" = some v) (writes : Writes state.objects block v)
    (goes : post (.value (.truth (decide (block.types.length = 1)))) (state.write (judging% "one") (.truth (decide (block.types.length = 1))))) : does (checking depth) (judging_statement% 11) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  obtain ⟨_, _, _, rfl, there', _, items, rfl, listed, long, -⟩ := writes
  turning [plain_is, part_is there, block_is, part_is there', List.lookup]
  refine (family_list_count _ (by exact listed) _).mpr ?_
  turning [↓(same_ints _ _).calls]
  have same : decide ((items.length : Int) = 1) = decide (block.types.length = 1) := by rw [long]; exact decide_eq_decide.mpr (by omega)
  simpa [same] using goes
rests_on one_told
theorem only_told (easy : post.easy) {q : Nat} {fields : List (String × Value)} {v : Value} (plain_is : state.read (judging% "plain") = some (.object q)) (one_is : state.read (judging% "one") = some (.truth (decide (block.types.length = 1)))) (there : state.objects[q]? = some (.record "Unnested" fields))
    (block_is : fields.lookup "block" = some v) (writes : Writes state.objects block v) (goes : ∀ yes, (yes = true ↔ ∃ type case, block.types = [type] ∧ type.cases = [case]) → post (.value (.truth yes)) (state.write (judging% "only_case") (.truth yes))) :
    does (checking depth) (judging_statement% 12) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  obtain ⟨_, _, _, rfl, there', _, items, rfl, listed, long, each⟩ := writes
  by_cases one : block.types.length = 1
  · obtain ⟨type, is⟩ := List.length_eq_one_iff.mp one
    obtain ⟨item, item_is, family, name, x, _, rfl, there2, hx, _, cases_, rfl, listed2, count, -⟩ := each 0 type (by simp [is])
    turning [one_is, one, plain_is, part_is there, block_is, part_is there', List.lookup]
    onward family_list_item _ _ (by exact listed)
    rintro item _ ⟨rfl, -, at_⟩
    have at_ := at_ (by omega)
    simp only [Int.reduceSub, Int.toNat_zero] at at_
    cases at_.symm.trans item_is
    turning [part_is there2, List.lookup]
    refine (case_list_count _ (by exact listed2) _).mpr ?_
    turning [↓(same_ints _ _).calls]
    have told := goes (decide (type.cases.length = 1)) (by simp only [decide_eq_true_eq, List.length_eq_one_iff, is, List.cons.injEq, and_true]; exact ⟨fun ⟨case, is⟩ => ⟨type, case, rfl, is⟩, fun ⟨_, case, same, is⟩ => ⟨case, same ▸ is⟩⟩)
    have same : decide ((cases_.length : Int) = 1) = decide (type.cases.length = 1) := by rw [count]; exact decide_eq_decide.mpr (by omega)
    simpa [same] using told
  · turning [one_is, one]
    exact goes false (by simp; rintro type is; simp [is] at one)
rests_on only_told
end Language.Kernel
