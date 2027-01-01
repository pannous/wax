/- The counts let in: `count_declared`, run from an environment that stands, leaves one that stands. -/
import counts_run
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
local notation "G" => environment_ground
variable {s : Setting} {beside : List (Nat × Object)} {globals : List (String × Value)} {objects : List Object} {world : Host.World}

theorem level_kept {state : State} (is : state.globals.lookup (shared% "TYPE_LEVEL () -> Level" ∈ "TYPE_LEVEL () -> Level") = some (Level.held (.successor .zero))) (locals : List (String × Value)) (objects : List Object) (post : Post) :
    Calls exported (key% "TYPE_LEVEL () -> Level") [] (State.mk locals state.globals objects state.world) post ↔ post (.value (Level.held (.successor .zero))) (State.mk locals state.globals objects state.world) := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  straight [is]
theorem count_word : Gives exported (key% "COUNT () -> text") [] (.text "·count") := by word_does []
theorem count_zero_word : Gives exported (key% "COUNT_ZERO () -> text") [] (.text "·count.zero") := by word_does []
theorem count_successor_word : Gives exported (key% "COUNT_SUCCESSOR () -> text") [] (.text "·count.successor") := by word_does []
theorem equal_word : Gives exported (key% "EQUAL () -> text") [] (.text "Equal") := by word_does []
theorem numberless_word : Gives exported (key% "NO_NUMBERS () -> text") [] (.text "no numbers") := by word_does []

/-- The record of the counts. -/
theorem numbers_makes (a b c d e f g h : Value) (state : State) (post : Post) : Calls exported (key% "Numbers (Term, Term, Term, Term, Term, Term, Term, list<BoundFunction>) -> Numbers") [a, b, c, d, e, f, g, h] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Numbers" [("number", a), ("zero", b), ("successor", c), ("truth", d), ("yes_case", e), ("no_case", f), ("equality", g), ("shortcuts", h)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
/-- The literals asked for are there, or the call gives nothing. -/
theorem literals_asked {value : Value} {state : State} (is : value = .nothing ∨ ∃ address, value = .object address) : Calls exported (key% "! (Literals?) -> Literals") [value] state (Right fun out after => out = value ∧ after = state ∧ ∃ address, value = .object address) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  rcases is with rfl | ⟨address, rfl⟩
  · straight [↓(tells_literals_missing (.inl ⟨rfl, rfl⟩)).calls]
    ending raises _ (State.mk _ _ _ _)
    exact fun _ _ no => no.elim
  · straight [↓(tells_literals_missing (.inr ⟨⟨address, rfl⟩, rfl⟩)).calls]
theorem literals_in {address : Nat} : Gives exported (key% "in_place (Literals) -> Literals") [.object address] (.object address) := by word_does []

theorem count_declared_goes (depth : Nat) {state : State} (fine : Fine G s beside state.globals state.objects) (none_ : s.world.counting = none) (bare : s.r.counts = []) :
    Calls (checking depth) (key% "count_declared (Environment) -> int") [.object s.r.record] state (Right fun _ after => ∃ s', Onward G s s' beside state.objects after) := by
  obtain ⟨locals, globals, objects, world⟩ := state
  have good := good_upright (world := world) fine.good
  have old := old_fine fine
  have level := good.equipped.constants.level
  refine Calls.stretched (function := function% "count_declared (Environment) -> int") (first := forms% 0, 10 from "count_declared (Environment) -> int") (more := forms% 10, 200 from "count_declared (Environment) -> int") (by decide) (by known) rfl rfl fun depth _ => ?_
  generalize ends : Ending _ _ = post
  have easy : post.easy := ends ▸ Ending.easy _ _
  straight [↓level_kept (state := State.mk _ globals _ _) (by exact level)]
  onward universe_shown (.successor .zero) (state := State.mk _ _ _ _) (by exact old)
  rintro header _ ⟨more1, rfl, header_held⟩
  have old1 := old.more (more := more1)
  straight [↓count_word.calls, ↓count_zero_word.calls, ↓count_successor_word.calls]
  onward bound_shown 0 (state := State.mk _ _ _ _) (by exact old1)
  rintro x _ ⟨more2, rfl, zero_bound⟩
  have old2 := old1.more (more := more2)
  have header_held := header_held.seen (hides_more more2)
  straight []
  onward pi_shown (state := State.mk _ _ _ _) _ (by exact old2) (by exact header_held) (by exact zero_bound)
  rintro x _ ⟨more3, rfl, zero_type⟩
  have old3 := old2.more (more := more3)
  have header_held := header_held.seen (hides_more more3)
  straight []
  onward case_shown (state := State.mk _ _ _ _) _ (by exact old3) (by exact zero_type)
  rintro zero_case _ ⟨more4, rfl, zero_case_is⟩
  have old4 := old3.more (more := more4)
  have header_held := header_held.seen (hides_more more4)
  straight [↓count_word.calls, ↓count_zero_word.calls, ↓count_successor_word.calls]
  onward bound_shown 0 (state := State.mk _ _ _ _) (by exact old4)
  rintro x _ ⟨more5, rfl, first_bound⟩
  have old5 := old4.more (more := more5)
  straight []
  onward bound_shown 1 (state := State.mk _ _ _ _) (by exact old5)
  rintro y _ ⟨more6, rfl, second_bound⟩
  have old6 := old5.more (more := more6)
  straight []
  onward pi_shown (state := State.mk _ _ _ _) _ (by exact old6) (by exact first_bound.seen (hides_more more6)) (by exact second_bound)
  rintro x _ ⟨more7, rfl, inner⟩
  have old7 := old6.more (more := more7)
  have header_held := ((header_held.seen (hides_more more5)).seen (hides_more more6)).seen (hides_more more7)
  straight []
  onward pi_shown (state := State.mk _ _ _ _) _ (by exact old7) (by exact header_held) (by exact inner)
  rintro x _ ⟨more8, rfl, successor_type⟩
  have old8 := old7.more (more := more8)
  straight []
  onward case_shown (state := State.mk _ _ _ _) _ (by exact old8) (by exact successor_type)
  rintro successor_case _ ⟨more9, rfl, successor_case_is⟩
  have header_held := (header_held.seen (hides_more more8)).seen (hides_more more9)
  have zero_case_is := ((((zero_case_is.seen (hides_more more5)).seen (hides_more more6)).seen (hides_more more7)).seen (hides_more more8)).seen (hides_more more9)
  have one := (Onward.first (now := State.mk [] globals objects world) fine).more (after := State.mk [] globals (objects ++ more1 ++ more2 ++ more3 ++ more4 ++ more5 ++ more6 ++ more7 ++ more8 ++ more9) world) (more1 ++ more2 ++ more3 ++ more4 ++ more5 ++ more6 ++ more7 ++ more8 ++ more9) rfl (by simp)
  try dsimp only at one header_held zero_case_is successor_case_is
  generalize objects ++ more1 ++ more2 ++ more3 ++ more4 ++ more5 ++ more6 ++ more7 ++ more8 ++ more9 = objects1 at one header_held zero_case_is successor_case_is ⊢
  clear old old1 old2 old3 old4 old5 old6 old7 old8 level good
  straight [↓count_word.calls, ↓count_zero_word.calls, ↓count_successor_word.calls]
  refine (type_made _ _ _ _ _).mpr ?_
  straight []
  refine (plain_block_made _ _ _ _ _).mpr ?_
  straight []
  have two := (Onward.first one.fine).more (after := State.mk [] globals (objects1 ++ [.list []] ++ [.list [zero_case, successor_case]]) world) ([.list []] ++ [.list [zero_case, successor_case]]) rfl (by simp)
  have old2 : Old (s.whole beside).own (objects1 ++ [.list []] ++ [.list [zero_case, successor_case]]) := old_fine two.fine
  have old1 : Old (s.whole beside).own objects1 := old_fine one.fine
  have old1' : Old (s.whole beside).own (objects1 ++ [.list []]) := old1.more
  have cases_there := old1'.last (object := .list [zero_case, successor_case])
  have writes := lone_block_shown (name := "·count") (levels := objects1.length) old2 ((header_held.seen (hides_more _)).seen (hides_more _))
    (each_two cases_there ((zero_case_is.seen (hides_more _)).seen (hides_more _)) ((successor_case_is.seen (hides_more _)).seen (hides_more _))) (by exact hides_more _ old1.last nofun)
  have old3 := old2.more (more := [Object.record "BlockType" [("name", .text "·count"), ("type", header), ("cases", .object (objects1.length + 1))]])
  have old4 := old3.more (more := [Object.list [.object (objects1.length + 1 + 1)]])
  have block_there := old4.last (object := .record "InductiveBlock" [("levels", .object objects1.length), ("parameters", .int 0), ("types", .object (objects1.length + 1 + 1 + 1))])
  have levels_there := old1.last (object := .list [])
  replace levels_there := hides_more [Object.list [zero_case, successor_case]] levels_there nofun
  replace levels_there := hides_more [Object.record "BlockType" [("name", .text "·count"), ("type", header), ("cases", .object (objects1.length + 1))]] levels_there nofun
  replace levels_there := hides_more [Object.list [.object (objects1.length + 1 + 1)]] levels_there nofun
  replace levels_there := hides_more [Object.record "InductiveBlock" [("levels", .object objects1.length), ("parameters", .int 0), ("types", .object (objects1.length + 1 + 1 + 1))]] levels_there nofun
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at writes block_there levels_there
  have three := two.more (after := State.mk [] globals (objects1 ++ [.list []] ++ [.list [zero_case, successor_case]] ++ [.record "BlockType" [("name", .text "·count"), ("type", header), ("cases", .object (objects1.length + 1))]] ++ [.list [.object (objects1.length + 1 + 1)]] ++ [.record "InductiveBlock" [("levels", .object objects1.length), ("parameters", .int 0), ("types", .object (objects1.length + 1 + 1 + 1))]]) world)
    ([.record "BlockType" [("name", .text "·count"), ("type", header), ("cases", .object (objects1.length + 1))]] ++ [.list [.object (objects1.length + 1 + 1)]] ++ [.record "InductiveBlock" [("levels", .object objects1.length), ("parameters", .int 0), ("types", .object (objects1.length + 1 + 1 + 1))]]) rfl (by simp)
  generalize objects1 ++ [.list []] ++ [.list [zero_case, successor_case]] ++ [.record "BlockType" [("name", .text "·count"), ("type", header), ("cases", .object (objects1.length + 1))]] ++ [.list [.object (objects1.length + 1 + 1)]] ++ [.record "InductiveBlock" [("levels", .object objects1.length), ("parameters", .int 0), ("types", .object (objects1.length + 1 + 1 + 1))]] = objects2 at three writes block_there levels_there ⊢
  generalize objects1.length + 1 + 1 + 1 + 1 = written at writes block_there ⊢
  clear old1 old1' old2 old3 old4 cases_there two
  onward (block_onward depth (now := State.mk _ _ _ _) (by exact three.fine) (written := countsWritten) (by rw [shown_whole]; exact writes) (by rw [shown_whole]; exact block_there) (by rw [shown_whole]; exact levels_there)).keeps
  rintro facts ⟨_, globals3, objects3, world3⟩ ⟨⟨larger, depends, waits, four, counting_same, signs_same, counted, holds⟩, rfl⟩
  have three := three.then four
  clear four writes block_there levels_there
  obtain ⟨number, zero, successor, plain, blocks, types, real, of_truths⟩ := holds.counting counted
  have real := real three.fine.good.settled.whole.unnamed
  straight []
  onward (building_begun (s := s.on larger depends waits) (state := State.mk _ _ _ _) (by exact three.fine)).keeps
  rintro b ⟨_, globals4, objects4, world4⟩ ⟨⟨n, more, same, four, building⟩, rfl⟩
  try dsimp only at same four building
  cases same
  have sees : Sees ((s.whole beside).seen objects3) ((((s.on larger depends waits).with ((n, .list []) :: (s.on larger depends waits).r.beside)).whole beside).seen (objects3 ++ more)) := four.seen
  have blocks := blocks.seen sees
  have types := types.seen sees
  have three := three.then four
  obtain ⟨next, next_is⟩ : ∃ next, next = (s.on larger depends waits).with ((n, .list []) :: (s.on larger depends waits).r.beside) := ⟨_, rfl⟩
  have world_is : next.world = larger := next_is ▸ rfl
  have record_is : next.r.record = s.r.record := next_is ▸ rfl
  have none_ : next.world.counting = none := (congrArg World.counting world_is).trans (counting_same.trans none_)
  have bare : next.r.counts = [] := next_is ▸ bare
  rw [← next_is] at three building blocks types
  rw [← world_is] at of_truths
  clear sees four next_is holds counted counting_same signs_same world_is
  generalize objects3 ++ more = objects4 at three building blocks types ⊢
  obtain ⟨f, fields, constants, rfl, f_there, types_is, constants_held⟩ := types
  have b_is := building
  obtain ⟨b, _, rfl, b_there, _ | ⟨e_is, _ | ⟨c_is, _ | _⟩⟩⟩ := parts_of (by decide) building
  obtain rfl := environment_of e_is
  rw [shown_whole] at b_there
  straight [part_is (hide_sees f_there nofun), types_is]
  onward constants_held.item 1 (by decide) (State.mk _ _ _ _) hide_sees
  rintro count _ ⟨rfl, _, count_at, count_held⟩
  cases count_at
  have old := old_fine three.fine
  straight []
  onward block_case_told (place := 0) (at_case := 0) (state := State.mk _ _ _ _) (by exact old) (by exact blocks) rfl rfl rfl (fun _ low => nomatch low) real (by exact count_held)
  rintro zero_case_ _ ⟨more1, rfl, zero_held⟩
  have three := three.more (after := State.mk [] globals3 (objects4 ++ more1) world3) more1 rfl rfl
  have b_is := (G).is_later b_is ((G).still _) ((G).shown_more more1)
  have blocks := blocks.seen (hides_more more1)
  have count_held := count_held.seen (hides_more more1)
  have b_there := hides_more more1 b_there nofun
  try dsimp only at b_is zero_held blocks count_held b_there three
  generalize objects4 ++ more1 = objects5 at b_is three zero_held blocks count_held b_there ⊢
  clear f_there constants_held old
  -- what is true and false
  have good := good_upright (world := world3) three.fine.good
  obtain ⟨e_fields, e_there, says⟩ := good.enrolled.facts .record
  obtain ⟨literals, numbers, quotients, literals_is, -, -, literal, -⟩ := says.speaks
  have e_there : objects5[s.r.record]? = some (.record "Environment" e_fields) := record_is ▸ e_there
  straight [part_is e_there, literals_is]
  onward literals_asked (state := State.mk _ _ _ _) (literal.imp And.left fun ⟨address, _, _, _, _, _, _, _, _, _, is, _⟩ => ⟨address, is⟩)
  rintro _ _ ⟨rfl, rfl, l, rfl⟩
  obtain missing | ⟨_, text, truth, split, yes, no, x, yes_, no_, truth_, is, l_there, text_held, yes_held, no_held, -, truths, truth_held, -, _, _, split_held, -⟩ := literal
  · cases missing.1
  cases is
  have l_is : (G).is next ((G).shown next beside objects5) (.atom "Literals") (.object l) := .atom (.literals (by rw [shown_whole]; exact l_there) (by
    rw [shown_whole]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro value (rfl | rfl | rfl | rfl | rfl) <;> first | exact ⟨_, text_held⟩ | exact ⟨_, truth_held⟩ | exact ⟨_, split_held⟩ | exact ⟨_, yes_held⟩ | exact ⟨_, no_held⟩))
  clear text_held split_held
  straight [↓literals_in.calls]
  -- the equality
  obtain ⟨id, meant⟩ := name_meant good.enrolled "Equal"
  have old := old_fine three.fine
  straight [↓equal_word.calls]
  onward named_fixed depth (State.mk _ _ _ _) (by exact meant) (by exact old) (by exact hide_sees b_there nofun) (by rfl)
  rintro equality _ ⟨more1, rfl, equality_held⟩
  have three := three.more (after := State.mk [] globals3 (objects5 ++ more1) world3) more1 rfl rfl
  have l_is := (G).is_later l_is ((G).still _) ((G).shown_more more1)
  have b_is := (G).is_later b_is ((G).still _) ((G).shown_more more1)
  have blocks := blocks.seen (hides_more more1)
  have count_held := count_held.seen (hides_more more1)
  have zero_held := zero_held.seen (hides_more more1)
  have b_there := hides_more more1 b_there nofun
  have l_there := hides_more more1 l_there nofun
  have yes_held := yes_held.seen (hides_more more1)
  have no_held := no_held.seen (hides_more more1)
  have truth_held := truth_held.seen (hides_more more1)
  have meant := meant.more more1
  have e_there := kept more1 e_there
  try dsimp only at e_there l_is b_is equality_held blocks count_held zero_held b_there l_there yes_held no_held truth_held three
  generalize objects5 ++ more1 = objects6 at e_there l_is b_is three equality_held blocks count_held zero_held b_there l_there yes_held no_held truth_held meant ⊢
  clear good says old
  have good := good_upright (world := world3) three.fine.good
  obtain ⟨prop, prop_is, prop_held⟩ := good.equipped.constants.prop
  straight [↓numberless_word.calls]
  have tells : Tells next.world (rolled (next.whole beside).own objects6) (hide (next.whole beside).own objects6) (.object next.r.record) := good.enrolled.tells
  rw [record_is] at tells
  onward equality_checked_told depth (roll := rolled (next.whole beside).own objects6) (seen := hide (next.whole beside).own objects6) (State.mk _ _ _ _) (by exact Shows.rolled) (by exact tells) (by exact equality_held) (by exact prop_is) (by exact prop_held.seen hide_sees)
  rintro _ _ ⟨more1, rfl, equality_block, equality_known, equates⟩
  clear tells prop_held good equality_held
  have three := three.more (after := State.mk [] globals3 (objects6 ++ more1) world3) more1 rfl rfl
  have l_is := (G).is_later l_is ((G).still _) ((G).shown_more more1)
  have b_is := (G).is_later b_is ((G).still _) ((G).shown_more more1)
  have blocks := blocks.seen (hides_more more1)
  have count_held := count_held.seen (hides_more more1)
  have zero_held := zero_held.seen (hides_more more1)
  have b_there := hides_more more1 b_there nofun
  have l_there := hides_more more1 l_there nofun
  have yes_held := yes_held.seen (hides_more more1)
  have no_held := no_held.seen (hides_more more1)
  have truth_held := truth_held.seen (hides_more more1)
  have meant := meant.more more1
  have e_there := kept more1 e_there
  try dsimp only at e_there l_is b_is blocks count_held zero_held b_there l_there yes_held no_held truth_held three
  generalize objects6 ++ more1 = objects7 at e_there l_is b_is three blocks count_held zero_held b_there l_there yes_held no_held truth_held meant ⊢
  -- the record of the counts
  have old := old_fine three.fine
  straight []
  onward block_case_told (place := 0) (at_case := 1) (state := State.mk _ _ _ _) (by exact old) (by exact blocks) rfl rfl rfl (fun _ low => nomatch low) real (by exact count_held)
  rintro successor_ _ ⟨more1, rfl, successor_held⟩
  have three := three.more (after := State.mk [] globals3 (objects7 ++ more1) world3) more1 rfl rfl
  have l_is := (G).is_later l_is ((G).still _) ((G).shown_more more1)
  have b_is := (G).is_later b_is ((G).still _) ((G).shown_more more1)
  have count_held := count_held.seen (hides_more more1)
  have zero_held := zero_held.seen (hides_more more1)
  have b_there := hides_more more1 b_there nofun
  have l_there := hides_more more1 l_there nofun
  have yes_held := yes_held.seen (hides_more more1)
  have no_held := no_held.seen (hides_more more1)
  have truth_held := truth_held.seen (hides_more more1)
  have meant := meant.more more1
  have e_there := kept more1 e_there
  try dsimp only at e_there l_is b_is successor_held count_held zero_held b_there l_there yes_held no_held truth_held three
  generalize objects7 ++ more1 = objects8 at e_there l_is b_is three successor_held count_held zero_held b_there l_there yes_held no_held truth_held meant ⊢
  clear blocks old
  have old := old_fine three.fine
  straight [part_is (hide_sees l_there nofun), List.lookup, ↓equal_word.calls]
  onward named_fixed depth (State.mk _ _ _ _) (by exact meant) (by exact old) (by exact hide_sees b_there nofun) (by rfl)
  rintro equality _ ⟨more1, rfl, equality_held⟩
  have three := three.more (after := State.mk [] globals3 (objects8 ++ more1) world3) more1 rfl rfl
  have l_is := (G).is_later l_is ((G).still _) ((G).shown_more more1)
  have b_is := (G).is_later b_is ((G).still _) ((G).shown_more more1)
  have count_held := count_held.seen (hides_more more1)
  have zero_held := zero_held.seen (hides_more more1)
  have successor_held := successor_held.seen (hides_more more1)
  have b_there := hides_more more1 b_there nofun
  have l_there := hides_more more1 l_there nofun
  have yes_held := yes_held.seen (hides_more more1)
  have no_held := no_held.seen (hides_more more1)
  have truth_held := truth_held.seen (hides_more more1)
  have e_there := kept more1 e_there
  try dsimp only at e_there l_is b_is equality_held successor_held count_held zero_held b_there l_there yes_held no_held truth_held three
  generalize objects8 ++ more1 = objects9 at e_there l_is b_is three equality_held successor_held count_held zero_held b_there l_there yes_held no_held truth_held ⊢
  clear old meant
  straight []
  refine (numbers_makes _ _ _ _ _ _ _ _ _ _).mpr ?_
  straight []
  rw [changed_is (kept _ (kept _ e_there)) _ _ _ rfl]
  refine ⟨nofun, ?_⟩
  obtain ⟨final, four⟩ := numbered_fine (world := world3) (counting := ⟨_, _, _, yes_, no_⟩) (held := [("number", _), ("zero", _), ("successor", _), ("truth", _), ("yes_case", _), ("no_case", _), ("equality", _), ("shortcuts", _)]) three.fine (by rw [record_is]; exact e_there) bare none_ (by rw [literals_is]; nofun) (of_truths truths) rfl
    ⟨_, rfl, by rw [shown_whole]; exact count_held⟩ ⟨_, rfl, by rw [shown_whole]; exact zero_held⟩ ⟨_, rfl, by rw [shown_whole]; exact successor_held⟩ ⟨_, rfl, by rw [shown_whole]; exact yes_held⟩ ⟨_, rfl, by rw [shown_whole]; exact no_held⟩
    ⟨_, rfl, by rw [shown_whole]; exact truth_held⟩ ⟨_, rfl, by rw [shown_whole]; exact equality_held⟩ ⟨_, [], equality_block, rfl, equality_known, equates⟩
  rw [List.append_cons, record_is] at four
  try dsimp only at four
  straight []
  have five := three.then four
  have moved : ∀ {of : Ty} {value : Value}, (G).is s ((G).shown s beside objects1) of value → (G).is final ((G).shown final beside _) of value := fun is => (G).is_later is five.grows five.sees
  have moves : ∀ {of : Ty} {value : Value}, (G).is next ((G).shown next beside objects9) of value → (G).is final ((G).shown final beside _) of value := fun is => (G).is_later is four.grows four.sees
  have sixth := one.then five
  rw [← ends]
  refine stretch_ends count_lines_typed1 count_lines_once (first := s) (next := final) ⟨sixth.grows, sixth.within, sixth.sees, sixth.fine⟩ (inside_of sixth.fine count_lines_once ?_)
  dsimp only
  simp only [List.forall_mem_cons]
  refine ⟨⟨_, by unfold count_lines_variables; among_them, moves l_is⟩, ⟨_, by unfold count_lines_variables; among_them, moves (.atom (.term (by rw [shown_whole]; exact zero_held)))⟩, ⟨_, by unfold count_lines_variables; among_them, moves (.atom (.term (by rw [shown_whole]; exact count_held)))⟩,
    ⟨_, by unfold count_lines_variables; among_them, moves b_is⟩, ⟨_, by unfold count_lines_variables; among_them, .any _⟩, ⟨_, by unfold count_lines_variables; among_them, moved (written_case_is (by rw [shown_whole]; exact successor_case_is))⟩,
    ⟨_, by unfold count_lines_variables; among_them, moved (written_case_is (by rw [shown_whole]; exact zero_case_is))⟩, ⟨_, by unfold count_lines_variables; among_them, moved (.atom (.term (by rw [shown_whole]; exact header_held)))⟩, ⟨_, by unfold count_lines_variables; among_them, moved (.atom .environment)⟩, by simp⟩
rests_on count_declared_goes
end Language.Kernel
