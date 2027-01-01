/- The ints let in: `int_declared`, run from an environment that stands, leaves one that stands, in a world that came of the first by licensed steps. -/
import ints_run
import counts_declared
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
local notation "G" => environment_ground
variable {s : Setting} {beside : List (Nat × Object)} {globals : List (String × Value)} {objects : List Object} {world : Host.World}

theorem sum_word : Gives exported (key% "SUM () -> text") [] (.text "·sum") := by word_does []
theorem minus_word : Gives exported (key% "MINUS () -> text") [] (.text "·minus") := by word_does []
theorem not_above_word : Gives exported (key% "NOT_ABOVE () -> text") [] (.text "·not_above") := by word_does []
theorem equal_integers_word : Gives exported (key% "EQUAL_INTEGERS () -> text") [] (.text "·equal_integers") := by word_does []
theorem bridge_makes (a b c d : Value) (state : State) (post : Post) : Calls exported (key% "Bridge (Term, Term, Term?, Term?) -> Bridge") [a, b, c, d] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Bridge" [("type", a), ("equality", b), ("sound", c), ("complete", d)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
theorem integers_makes (a b c d e f : Value) (state : State) (post : Post) : Calls exported (key% "Integers (Term, Term, Term, Term, Term, Term) -> Integers") [a, b, c, d, e, f] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Integers" [("type", a), ("natural", b), ("negative", c), ("sum", d), ("minus", e), ("not_above", f)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
list_words bridge_list "Bridge"
list_extended bridge_list "Bridge"

macro "int% " name:str : term => `(variable% $name ∈ "int_declared (Environment) -> int")
theorem World.Signed.further {larger : World} {one two : Term} (h : s.world.Signed one two) (within : s.world.Within larger) : larger.Signed one two :=
  let ⟨counting, int, a, b, plain, now, one_is, two_is, known⟩ := h; ⟨counting, int, a, b, plain, within.counting now, one_is, two_is, within.block known⟩
/-- The bridge of the ints and the ints themselves put to the environment. -/
theorem ints_put (depth : Nat) {locals : List (String × Value)} {b facts int : Value} {id one two : Int} {plain : Bool} {count : Term} (fine : Fine G s beside globals objects) (unsigned : s.world.signs = none)
    (e_is : (State.mk locals globals objects world).read (int% "e") = some (.object s.r.record)) (b_is : (State.mk locals globals objects world).read (int% "b") = some b) (facts_is : (State.mk locals globals objects world).read (int% "facts") = some facts) (int_is : (State.mk locals globals objects world).read (int% "int") = some int)
    (building : (G).is s ((G).shown s beside objects) Infer.building b) (blocks : Blocks ((s.whole beside).seen objects) ⟨[], 0, [⟨id, 0, [⟨one, 1, .pi count (.constant id [])⟩, ⟨two, 1, .pi count (.constant id [])⟩]⟩], plain⟩ facts) (real : id ≠ 0)
    (int_held : Held ((s.whole beside).seen objects) (.constant id []) int) (signed : s.world.Signed (.constant one []) (.constant two [])) (post : Post) (easy : post.easy) :
    doesAll (checking depth) (forms% 38, 40 from "int_declared (Environment) -> int") (State.mk locals globals objects world) (fun _ after => after.locals = locals ∧ ∃ last, Proceeds s last beside objects after) post := by
  have three := Onward.first (now := State.mk [] globals objects world) fine
  try dsimp only at three
  have b_kept := building
  obtain ⟨b, _, rfl, b_there, _ | ⟨e_of, _⟩⟩ := parts_of (by decide) building
  obtain rfl := environment_of e_of
  rw [shown_whole] at b_there
  have e_is : ∀ objects, (State.mk locals globals objects world).read (int% "e") = some (.object s.r.record) := fun _ => e_is
  have b_is : ∀ objects, (State.mk locals globals objects world).read (int% "b") = some (.object b) := fun _ => b_is
  have facts_is : ∀ objects, (State.mk locals globals objects world).read (int% "facts") = some facts := fun _ => facts_is
  have int_is : ∀ objects, (State.mk locals globals objects world).read (int% "int") = some int := fun _ => int_is
  turning [e_is, b_is, facts_is, int_is]
  obtain ⟨e_fields, e_there, says⟩ := (good_upright (world := world) fine.good).enrolled.facts .record
  obtain ⟨items, items_there⟩ := (good_upright (world := world) fine.good).enrolled.facts .bridges
  have e_there : objects[s.r.record]? = some (.record "Environment" e_fields) := e_there
  have bridges_is : e_fields.lookup "bridges" = some (.object s.r.bridges) := says.bridges
  have items_there : objects[s.r.bridges]? = some (.list items) := items_there
  turning [part_is e_there, bridges_is, ↓equal_integers_word.calls]
  obtain ⟨_, meant⟩ := name_meant (good_upright (world := world) fine.good).enrolled "·equal_integers"
  onward named_fixed depth (State.mk _ _ _ _) (by exact meant) (by exact old_fine fine) (by exact hide_sees b_there nofun) (by rfl)
  rintro equality _ ⟨more1, rfl, equality_held⟩
  turning [e_is, b_is, facts_is, int_is]
  refine (bridge_makes _ _ _ _ _ _).mpr ?_
  turning [e_is, b_is, facts_is, int_is]
  have low : s.r.bridges < objects.length := (List.getElem?_eq_some_iff.mp items_there).1
  onward bridge_list_extended (State.mk _ _ _ _) (Nat.ne_of_lt (by omega : s.r.bridges < objects.length + more1.length + 1)) (by exact kept _ (kept _ (kept _ items_there))) (by rw [show objects.length + more1.length + 1 = (objects ++ more1 ++ [Object.record "Bridge" [("type", int), ("equality", equality), ("sound", .nothing), ("complete", .nothing)]]).length by simp [Nat.add_assoc]]; exact List.getElem?_concat_length)
  rintro _ _ ⟨rfl, rfl⟩
  turning [State.listed]
  have three := three.more (after := State.mk [] globals (objects ++ more1 ++ [Object.record "Bridge" [("type", int), ("equality", equality), ("sound", .nothing), ("complete", .nothing)]] ++ [Object.list [.object (objects.length + more1.length)]]) world) (more1 ++ [Object.record "Bridge" [("type", int), ("equality", equality), ("sound", .nothing), ("complete", .nothing)]] ++ [Object.list [.object (objects.length + more1.length)]]) rfl (by simp)
  have e_there := kept [Object.list [.object (objects.length + more1.length)]] (kept [Object.record "Bridge" [("type", int), ("equality", equality), ("sound", .nothing), ("complete", .nothing)]] (kept more1 e_there))
  have items_there := kept [Object.list [.object (objects.length + more1.length)]] (kept [Object.record "Bridge" [("type", int), ("equality", equality), ("sound", .nothing), ("complete", .nothing)]] (kept more1 items_there))
  generalize objects ++ more1 ++ [Object.record "Bridge" [("type", int), ("equality", equality), ("sound", .nothing), ("complete", .nothing)]] ++ [Object.list [.object (objects.length + more1.length)]] = objects1 at three e_there items_there ⊢
  have apart : s.r.bridges ≠ s.r.record := fun same => by rw [same, e_there] at items_there; cases items_there
  rw [changed_is (by rw [List.getElem?_set_ne apart]; exact e_there) _ _ _ rfl]
  refine ⟨nofun, ?_⟩
  have three := three.then (bridged_onward (world := world) (items ++ [.object (objects.length + more1.length)]) three.fine e_there).2
  try dsimp only at three ⊢
  generalize (objects1.set s.r.bridges (.list (items ++ [.object (objects.length + more1.length)]))).set s.r.record (.record "Environment" (replaced "bridges" (.object s.r.bridges) e_fields)) = objects2 at three ⊢
  clear e_there items_there says bridges_is apart low meant equality_held
  have blocks := blocks.seen three.seen
  have int_held := int_held.seen three.seen
  have b_there := three.seen b_there nofun
  turning [e_is, b_is, facts_is, int_is]
  have old := old_fine three.fine
  have good := good_upright (world := world) three.fine.good
  obtain ⟨_, meant_sum⟩ := name_meant good.enrolled "·sum"
  obtain ⟨_, meant_minus⟩ := name_meant good.enrolled "·minus"
  obtain ⟨_, meant_above⟩ := name_meant good.enrolled "·not_above"
  obtain ⟨e_fields, e_there, says⟩ := good.enrolled.facts .record
  have e_there : objects2[s.r.record]? = some (.record "Environment" e_fields) := e_there
  onward block_case_told (place := 0) (at_case := 0) (state := State.mk _ _ _ _) (by exact old) (by exact blocks) rfl rfl rfl (fun _ low => nomatch low) real (by exact int_held)
  rintro first _ ⟨more1, rfl, first_held⟩
  have old1 := old.more (more := more1)
  turning [e_is, b_is, facts_is, int_is]
  onward block_case_told (place := 0) (at_case := 1) (state := State.mk _ _ _ _) (by exact old1) (by exact blocks.seen (hides_more more1)) rfl rfl rfl (fun _ low => nomatch low) real (by exact int_held.seen (hides_more more1))
  rintro second _ ⟨more2, rfl, second_held⟩
  have old2 := old1.more (more := more2)
  turning [e_is, b_is, facts_is, int_is, ↓sum_word.calls, ↓minus_word.calls, ↓not_above_word.calls]
  onward named_fixed depth (State.mk _ _ _ _) (by exact (meant_sum.more more1).more more2) (by exact old2) (by exact kept _ (kept _ (hide_sees b_there nofun))) (by rfl)
  rintro sum _ ⟨more3, rfl, sum_held⟩
  have old3 := old2.more (more := more3)
  turning [e_is, b_is, facts_is, int_is, ↓sum_word.calls, ↓minus_word.calls, ↓not_above_word.calls]
  onward named_fixed depth (State.mk _ _ _ _) (by exact ((meant_minus.more more1).more more2).more more3) (by exact old3) (by exact kept _ (kept _ (kept _ (hide_sees b_there nofun)))) (by rfl)
  rintro minus _ ⟨more4, rfl, minus_held⟩
  have old4 := old3.more (more := more4)
  turning [e_is, b_is, facts_is, int_is, ↓sum_word.calls, ↓minus_word.calls, ↓not_above_word.calls]
  onward named_fixed depth (State.mk _ _ _ _) (by exact (((meant_above.more more1).more more2).more more3).more more4) (by exact old4) (by exact kept _ (kept _ (kept _ (kept _ (hide_sees b_there nofun))))) (by rfl)
  rintro above _ ⟨more5, rfl, above_held⟩
  turning [e_is, b_is, facts_is, int_is]
  refine (integers_makes _ _ _ _ _ _ _ _).mpr ?_
  turning []
  have three := three.more (after := State.mk [] globals (objects2 ++ more1 ++ more2 ++ more3 ++ more4 ++ more5) world) (more1 ++ more2 ++ more3 ++ more4 ++ more5) rfl (by simp)
  have int_held := ((((int_held.seen (hides_more more1)).seen (hides_more more2)).seen (hides_more more3)).seen (hides_more more4)).seen (hides_more more5)
  have first_held := (((first_held.seen (hides_more more2)).seen (hides_more more3)).seen (hides_more more4)).seen (hides_more more5)
  have second_held := ((second_held.seen (hides_more more3)).seen (hides_more more4)).seen (hides_more more5)
  have sum_held := (sum_held.seen (hides_more more4)).seen (hides_more more5)
  have minus_held := minus_held.seen (hides_more more5)
  have e_there := kept more5 (kept more4 (kept more3 (kept more2 (kept more1 e_there))))
  try dsimp only at three int_held first_held second_held sum_held minus_held above_held ⊢
  rw [show objects2.length + more1.length + more2.length + more3.length + more4.length + more5.length = (objects2 ++ more1 ++ more2 ++ more3 ++ more4 ++ more5).length by simp [Nat.add_assoc]]
  generalize objects2 ++ more1 ++ more2 ++ more3 ++ more4 ++ more5 = objects3 at three int_held first_held second_held sum_held minus_held above_held e_there ⊢
  rw [changed_is (kept _ e_there) _ _ _ rfl]
  refine ⟨nofun, ?_⟩
  obtain ⟨final, four⟩ := signed_fine (world := world) (type := int) (first := first) (second := second) (sum := sum) (minus := minus) (above := above) three.fine e_there unsigned signed
    (by simp only [List.forall_mem_cons]; exact ⟨⟨_, int_held⟩, ⟨_, first_held⟩, ⟨_, second_held⟩, ⟨_, sum_held⟩, ⟨_, minus_held⟩, ⟨_, above_held⟩, by simp⟩) first_held second_held
  exact ⟨rfl, final, (three.proceeds.then four).on locals⟩

/-- What a typed state holds is of its variable's type further on too. -/
theorem inside_on {variables : List (String × Typing.Kind)} {next : Setting} {state after : State} (plain : ∀ one ∈ variables, ∃ of, one.2 = .plain of) (inside : Typing.Inside environment_ground variables s beside [] state) (goes : Proceeds s next beside state.objects after) (same : after.locals = state.locals) : Typing.Inside environment_ground variables next beside [] after :=
  ⟨goes.fine, by simp, fun name kind among value there => by
    obtain ⟨of, is⟩ := plain _ among
    cases is
    exact is_after goes.follows goes.sees (inside.locals name _ among value (same ▸ there))⟩
theorem int_lines_plain : ∀ one ∈ int_lines_variables, ∃ of, one.2 = .plain of := by
  unfold int_lines_variables; simp
/-- The rest of `int_declared` once the ints' block is let in: the ints' functions, the ints put to the environment, and what stands on them. -/
theorem ints_rest (depth : Nat) {next : Setting} {state : State} {b facts int : Value} {id one two : Int} {plain : Bool} {count : Term} {locals : List (String × Value)} (before : Proceeds s next beside objects state) (inside : Typing.Inside environment_ground int_lines_variables next beside [] state) (unsigned : next.world.signs = none)
    (e_is : state.locals.lookup (int% "e") = some (.object s.r.record)) (b_is : state.locals.lookup (int% "b") = some b) (facts_is : state.locals.lookup (int% "facts") = some facts) (int_is : state.locals.lookup (int% "int") = some int)
    (building : (G).is next ((G).shown next beside state.objects) Infer.building b) (blocks : Blocks ((next.whole beside).seen state.objects) ⟨[], 0, [⟨id, 0, [⟨one, 1, .pi count (.constant id [])⟩, ⟨two, 1, .pi count (.constant id [])⟩]⟩], plain⟩ facts) (real : id ≠ 0)
    (int_held : Held ((next.whole beside).seen state.objects) (.constant id []) int) (signed : next.world.Signed (.constant one []) (.constant two [])) :
    MeetsAll (checking depth) (forms% 8, 200 from "int_declared (Environment) -> int") state (fun _ after => ∃ last, Proceeds s last beside objects { after with locals }) (Ending (fun _ after => ∃ last, Proceeds s last beside objects after) locals) := by
  have record_is : next.r.record = s.r.record := by obtain ⟨_, _, is⟩ := before.follows.roll; rw [is]
  refine MeetsAll.append (some_ := forms% 8, 38 from "int_declared (Environment) -> int") (more := forms% 38, 200 from "int_declared (Environment) -> int") ?_
  refine MeetsAll.weaken (stretch_goes int_lines_typed1 int_lines_once int_lines_plain (R := fun after => ∃ last, Proceeds s last beside objects after) inside fun last after goes => ⟨last, (before.then goes.proceeds).on locals⟩) ?_
  rintro _ mid ⟨between, goes, inside_, still⟩
  have record_same : between.r.record = next.r.record := by obtain ⟨_, _, is⟩ := goes.grows.toFollows.roll; rw [is]
  refine MeetsAll.append (some_ := forms% 38, 40 from "int_declared (Environment) -> int") (more := forms% 40, 200 from "int_declared (Environment) -> int") ?_
  refine MeetsAll.weaken (doesAll_meets _ (ints_put depth (locals := mid.locals) (globals := mid.globals) (objects := mid.objects) (world := mid.world) goes.fine (goes.grows.signs.trans unsigned)
    ((still _ (by decide)).trans (e_is.trans (by rw [record_same, record_is]))) ((still _ (by decide)).trans b_is) ((still _ (by decide)).trans facts_is) ((still _ (by decide)).trans int_is)
    ((G).is_later building goes.grows goes.sees) (blocks.seen goes.seen) real (int_held.seen goes.seen) (signed.further goes.within) _ (Ending.easy _ _))) ?_
  rintro _ after ⟨same, final, puts⟩
  have all := (before.then goes.proceeds).then puts
  refine MeetsAll.weaken (stretch_goes int_lines_typed2 int_lines_once int_lines_plain (R := fun after => ∃ last, Proceeds s last beside objects after) (inside_on int_lines_plain inside_ puts same) fun last after goes => ⟨last, (all.then goes.proceeds).on locals⟩) ?_
  rintro _ after ⟨last, goes, -⟩ _ _
  exact ⟨last, (all.then goes.proceeds).on locals⟩
rests_on ints_rest
theorem cases_kept {state : State} {address : Nat} (is : state.globals.lookup (shared% "INT_CASES () -> list<text>" ∈ "INT_CASES () -> list<text>") = some (.object address)) (locals : List (String × Value)) (objects : List Object) (post : Post) :
    Calls exported (key% "INT_CASES () -> list<text>") [] (State.mk locals state.globals objects state.world) post ↔ post (.value (.object address)) (State.mk locals state.globals objects state.world) := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  straight [is]
/-- Cases written are of their type. -/
theorem written_cases_is {cases_ : List Term} {value : Value} (h : Each objects (WritesCase objects) cases_ value) : (G).is s objects (.list (.record "WrittenCase" [("name", .text), ("type", .atom "Term")])) value := by
  obtain ⟨address, items, rfl, there, long, each⟩ := h
  refine .list there fun item among => ?_
  obtain ⟨place, low, rfl⟩ := List.mem_iff_getElem.mp among
  obtain ⟨other, is, written⟩ := each place _ (List.getElem?_eq_getElem (long ▸ low))
  cases (List.getElem?_eq_getElem low).symm.trans is
  exact written_case_is written
theorem int_declared_goes (depth : Nat) {state : State} (fine : Fine G s beside state.globals state.objects) (unsigned : s.world.signs = none) :
    Calls (checking depth) (key% "int_declared (Environment) -> int") [.object s.r.record] state (Right fun _ after => ∃ s', Proceeds s s' beside state.objects after) := by
  obtain ⟨locals, globals, objects, world⟩ := state
  have good := good_upright (world := world) fine.good
  have old := old_fine fine
  have level := good.equipped.constants.level
  obtain ⟨-, cases_at, cases_is, cases_there⟩ := good.kept
  refine Calls.stretched (function := function% "int_declared (Environment) -> int") (first := forms% 0, 8 from "int_declared (Environment) -> int") (more := forms% 8, 200 from "int_declared (Environment) -> int") (by decide) (by known) rfl rfl fun depth _ => ?_
  generalize ends : Ending _ _ = post
  have easy : post.easy := ends ▸ Ending.easy _ _
  straight [↓level_kept (state := State.mk _ globals _ _) (by exact level)]
  onward universe_shown (.successor .zero) (state := State.mk _ _ _ _) (by exact old)
  rintro header _ ⟨more1, rfl, header_held⟩
  have old1 := old.more (more := more1)
  -- the number of the counts
  obtain ⟨e_fields, e_there, says⟩ := good.enrolled.facts .record
  obtain ⟨literals, numbers, quotients, -, numbers_is, -, -, speaks, -⟩ := says.speaks
  have maybe : numbers = .nothing ∨ ∃ address, numbers = .object address := by
    rcases speaks with ⟨rfl, -⟩ | ⟨_, _, address, _, _, _, _, rfl, -⟩
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
  have e_there : objects[s.r.record]? = some (.record "Environment" e_fields) := e_there
  straight [part_is (kept _ e_there), numbers_is]
  onward counts_forced maybe (State.mk _ _ _ _)
  rintro _ _ ⟨rfl, rfl, n, rfl⟩
  obtain ⟨missing, -⟩ | ⟨counting, now, told⟩ := speaks
  · cases missing
  obtain ⟨_, n_fields, number, zero, is, n_there, number_is, number_held, zero_is, zero_held⟩ := number_read (state := State.mk [] globals objects world) (own := (s.whole beside).own) told (by exact counts_show good.enrolled)
  cases is
  straight [↓(counts_in_place _).calls, part_is (kept _ n_there), number_is]
  straight [↓cases_kept (state := State.mk _ globals _ _) (by exact cases_is)]
  onward int_cases_made (state := State.mk _ _ _ _) (by exact old1) (by exact kept _ (hide_sees cases_there nofun)) (by exact header_held) (by exact number_held.seen (hides_more more1))
  rintro cases _ ⟨more2, rfl, cases_held⟩
  have old2 := old1.more (more := more2)
  have header_held := header_held.seen (hides_more more2)
  have number_held := (number_held.seen (hides_more more1)).seen (hides_more more2)
  have one := (Onward.first (now := State.mk [] globals objects world) fine).more (after := State.mk [] globals (objects ++ more1 ++ more2) world) (more1 ++ more2) rfl (by simp)
  try dsimp only at one
  generalize objects ++ more1 ++ more2 = objects1 at one header_held number_held cases_held old2 ⊢
  -- the block of the ints
  straight [↓int_word.calls]
  refine (type_made _ _ _ _ _).mpr ?_
  straight []
  refine (plain_block_made _ _ _ _ _).mpr ?_
  straight []
  have writes := lone_block_shown (name := "int") (levels := objects1.length) (old2.more (more := [.list []])) (header_held.seen (hides_more _)) (cases_held.seen (hides_more _) fun _ _ is => is.seen (hides_more _)) (by exact old2.last)
  have old3 := old2.more (more := [Object.list []])
  have old4 := old3.more (more := [Object.record "BlockType" [("name", .text "int"), ("type", header), ("cases", cases)]])
  have old5 := old4.more (more := [Object.list [.object (objects1.length + 1)]])
  have block_there := old5.last (object := .record "InductiveBlock" [("levels", .object objects1.length), ("parameters", .int 0), ("types", .object (objects1.length + 1 + 1))])
  have levels_there := old2.last (object := .list [])
  replace levels_there := hides_more [Object.record "BlockType" [("name", .text "int"), ("type", header), ("cases", cases)]] levels_there nofun
  replace levels_there := hides_more [Object.list [.object (objects1.length + 1)]] levels_there nofun
  replace levels_there := hides_more [Object.record "InductiveBlock" [("levels", .object objects1.length), ("parameters", .int 0), ("types", .object (objects1.length + 1 + 1))]] levels_there nofun
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at writes block_there levels_there
  have three := (Onward.first (now := State.mk [] globals objects1 world) one.fine).more (after := State.mk [] globals (objects1 ++ [.list []] ++ [.record "BlockType" [("name", .text "int"), ("type", header), ("cases", cases)]] ++ [.list [.object (objects1.length + 1)]] ++ [.record "InductiveBlock" [("levels", .object objects1.length), ("parameters", .int 0), ("types", .object (objects1.length + 1 + 1))]]) world)
    ([.list []] ++ [.record "BlockType" [("name", .text "int"), ("type", header), ("cases", cases)]] ++ [.list [.object (objects1.length + 1)]] ++ [.record "InductiveBlock" [("levels", .object objects1.length), ("parameters", .int 0), ("types", .object (objects1.length + 1 + 1))]]) rfl (by simp)
  generalize objects1 ++ [.list []] ++ [.record "BlockType" [("name", .text "int"), ("type", header), ("cases", cases)]] ++ [.list [.object (objects1.length + 1)]] ++ [.record "InductiveBlock" [("levels", .object objects1.length), ("parameters", .int 0), ("types", .object (objects1.length + 1 + 1))]] = objects2 at three writes block_there levels_there ⊢
  generalize objects1.length + 1 + 1 + 1 = written at writes block_there ⊢
  clear old old1 old2 old3 old4 old5
  onward (block_onward depth (now := State.mk _ _ _ _) (by exact three.fine) (written := intsWritten counting.number) (by rw [shown_whole]; exact writes) (by rw [shown_whole]; exact block_there) (by rw [shown_whole]; exact levels_there)).keeps
  rintro facts ⟨_, globals3, objects3, world3⟩ ⟨⟨larger, depends, waits, four, counting_same, signs_same, counted, holds⟩, rfl⟩
  clear writes block_there levels_there
  have three := three.then four
  have settled := three.fine.good.settled
  have same_counting := counting_same.trans now
  obtain ⟨int_id, first, second, plain, blocks, types, real, signed⟩ := holds.signed counted ((settled.whole.counting _ same_counting _ (by simp)).closed) same_counting
  have real := real settled.whole.unnamed
  straight []
  onward (building_begun (s := s.on larger depends waits) (state := State.mk _ _ _ _) (by exact three.fine)).keeps
  rintro b ⟨_, globals4, objects4, world4⟩ ⟨⟨m, more, same, four, building⟩, rfl⟩
  try dsimp only at same four building
  cases same
  have sees : Sees ((s.whole beside).seen objects3) ((((s.on larger depends waits).with ((m, .list []) :: (s.on larger depends waits).r.beside)).whole beside).seen (objects3 ++ more)) := four.seen
  have blocks := blocks.seen sees
  have types := types.seen sees
  have three := three.then four
  obtain ⟨next, next_is⟩ : ∃ next, next = (s.on larger depends waits).with ((m, .list []) :: (s.on larger depends waits).r.beside) := ⟨_, rfl⟩
  have world_is : next.world = larger := next_is ▸ rfl
  have record_is : next.r.record = s.r.record := next_is ▸ rfl
  have unsigned : next.world.signs = none := (congrArg World.signs world_is).trans (signs_same.trans unsigned)
  have same_counting : next.world.counting = some counting := (congrArg World.counting world_is).trans same_counting
  rw [← next_is] at three building blocks types
  rw [← world_is] at signed
  clear sees four next_is holds counted counting_same signs_same world_is settled
  generalize objects3 ++ more = objects4 at three building blocks types ⊢
  obtain ⟨f, fields, constants, rfl, f_there, types_is, constants_held⟩ := types
  straight [part_is (hide_sees f_there nofun), types_is]
  onward constants_held.item 1 (by decide) (State.mk _ _ _ _) hide_sees
  rintro int _ ⟨rfl, _, int_at, int_held⟩
  cases int_at
  -- the truth and the zero
  have good := good_upright (world := world3) three.fine.good
  obtain ⟨e_fields, e_there, says⟩ := good.enrolled.facts .record
  obtain ⟨literals, numbers, quotients, literals_is, numbers_is, -, literal, speaks, -⟩ := says.speaks
  have e_there : objects4[s.r.record]? = some (.record "Environment" e_fields) := record_is ▸ e_there
  straight [part_is e_there, literals_is]
  onward literals_asked (state := State.mk _ _ _ _) (literal.imp And.left fun ⟨address, _, _, _, _, _, _, _, _, _, is, _⟩ => ⟨address, is⟩)
  rintro _ _ ⟨rfl, rfl, l, rfl⟩
  obtain missing | ⟨_, text, truth, split, yes, no, x, yes_, no_, truth_, is, l_there, -, -, -, -, -, truth_held, -⟩ := literal
  · cases missing.1
  cases is
  straight [↓literals_in.calls, part_is (hide_sees l_there nofun), List.lookup]
  obtain ⟨-, missing⟩ | ⟨counting', now', told⟩ := speaks
  · exact nomatch same_counting.symm.trans missing
  cases same_counting.symm.trans now'
  obtain ⟨n, n_fields, number', zero, rfl, n_there, -, -, zero_is, zero_held⟩ := number_read (state := State.mk [] globals3 objects4 world3) (own := (next.whole beside).own) told (by exact counts_show good.enrolled)
  straight [part_is e_there, numbers_is]
  onward counts_forced (.inr ⟨_, rfl⟩) (State.mk _ _ _ _)
  rintro _ _ ⟨rfl, rfl, -⟩
  straight [↓(counts_in_place _).calls, part_is n_there, zero_is]
  rw [← ends]
  have moved : ∀ {of : Ty} {value : Value}, (G).is s ((G).shown s beside objects1) of value → (G).is next ((G).shown next beside objects4) of value := fun is => (G).is_later is three.grows three.sees
  refine ints_rest depth (next := next) ((one.proceeds.then (three.proceeds.on _))) (inside_of three.fine int_lines_once ?_) unsigned (by reads) (by reads) (by reads) (by reads) building blocks real int_held signed
  dsimp only
  simp only [List.forall_mem_cons]
  refine ⟨⟨_, by unfold int_lines_variables; among_them, .atom (.term (by rw [shown_whole]; exact zero_held))⟩, ⟨_, by unfold int_lines_variables; among_them, .atom (.term (by rw [shown_whole]; exact truth_held))⟩, ⟨_, by unfold int_lines_variables; among_them, .atom (.term (by rw [shown_whole]; exact int_held))⟩,
    ⟨_, by unfold int_lines_variables; among_them, building⟩, ⟨_, by unfold int_lines_variables; among_them, .any _⟩, ⟨_, by unfold int_lines_variables; among_them, moved (written_cases_is (by rw [shown_whole]; exact cases_held))⟩,
    ⟨_, by unfold int_lines_variables; among_them, moved (.atom (.term (by rw [shown_whole]; exact number_held)))⟩, ⟨_, by unfold int_lines_variables; among_them, moved (.atom (.term (by rw [shown_whole]; exact header_held)))⟩, ⟨_, by unfold int_lines_variables; among_them, moved (.atom .environment)⟩, by simp⟩
rests_on int_declared_goes
end Language.Kernel
