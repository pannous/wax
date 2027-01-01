/- The counts and the ints let in: `count_declared` and `int_declared`, run from an environment that stands, leave one that stands, in a world that came of the first by licensed steps. -/
import stretches
import counts_noted
import names_fixed
import counts_block
import block_cases
import written_blocks
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
local notation "G" => environment_ground
variable {s : Setting} {beside : List (Nat × Object)} {globals : List (String × Value)} {objects : List Object} {world : Host.World}

/-- The counts put to an environment that has none leave all good, in the world that has them. -/
theorem numbered_fine {counting : Counting} {fields held : List (String × Value)} {truth equality : Term} (fine : Fine G s beside globals objects) (there : objects[s.r.record]? = some (.record "Environment" fields)) (none_ : s.r.counts = []) (uncounted : s.world.counting = none)
    (literate : fields.lookup "literals" ≠ some .nothing) (of : counting.Of s.world) (shortcuts : held.lookup "shortcuts" = some (.object objects.length)) (number : Reads ((G).shown s beside objects) held "number" counting.number) (zero : Reads ((G).shown s beside objects) held "zero" counting.zero)
    (successor : Reads ((G).shown s beside objects) held "successor" counting.successor) (yes : Reads ((G).shown s beside objects) held "yes_case" counting.yes) (no : Reads ((G).shown s beside objects) held "no_case" counting.no) (truth_is : Reads ((G).shown s beside objects) held "truth" truth)
    (equality_is : Reads ((G).shown s beside objects) held "equality" equality) (equates : s.world.Equality equality) :
    ∃ s', Onward G s s' beside objects ⟨[], globals, (objects ++ [Object.list [], Object.record "Numbers" held]).set s.r.record (.record "Environment" (replaced "numbers" (.object (objects.length + 1)) fields)), world⟩ := by
  rw [shown_whole] at number zero successor yes no truth_is equality_is
  obtain ⟨⟨settled, counted, enrolled, ⟨rows, constants⟩, kept⟩, words⟩ := fine.good
  have truths : s.world.truths = some (counting.yes, counting.no) := let ⟨_, _, _, _, _, _, _, truths, _⟩ := of; truths
  obtain ⟨sees_, enrolled'⟩ := Enrolled.numbered (r := s.tells beside) (counting := counting) enrolled there none_ literate shortcuts number zero successor yes no truth_is equality_is equates truths
  have settled' := settled.numbering counted of
  let s' : Setting := ⟨s.world.numbering counting, s.r.counting (objects.length + 1) objects.length held [], s.all, s.waits⟩
  have became : s.world.Became s.all s.waits s'.world s'.all s'.waits := .counts .same uncounted of settled'
  have grows : s.Grows s' := ⟨⟨⟨_, _, rfl⟩, fun _ items is => ⟨items, is⟩, fun at_ => by (rw [none_] at at_; cases at_), fun _ is => is⟩, became, rfl⟩
  have sees : Sees ((G).shown s beside objects) ((G).shown s' beside ((objects ++ [Object.list [], Object.record "Numbers" held]).set s.r.record (.record "Environment" (replaced "numbers" (.object (objects.length + 1)) fields)))) := by
    rw [shown_whole, shown_whole]; exact sees_
  have within := World.numbering_within (counting := counting) uncounted
  refine ⟨s', grows, within, sees, fine.later (world' := s') ?_ grows sees⟩
  exact ⟨⟨settled', fun other block is family among own => (counted other block is family among own).wider within, enrolled'.known fun _ is => ⟨is.exact_, is.told, is.names, is.waits⟩, ⟨rows.imp fun _ is => ⟨is.1, is.2.seen sees_⟩, constants.seen sees_⟩, kept.seen sees_⟩, fun id is => (words id is).within within⟩
rests_on numbered_fine

/-- The environment's own places are among the objects. -/
theorem old_fine (fine : Fine G s beside globals objects) : Old (s.whole beside).own objects := fun _ is => let ⟨p, among⟩ := Roll.own_is.mp is; fine.good.enrolled.inside p _ among
theorem BlockTypes.seen {some_ others : List Object} {block : Block} {levels : List Level} {value : Value} (sees : Sees some_ others) (h : BlockTypes some_ block levels value) : BlockTypes others block levels value :=
  let ⟨address, fields, constants, is, there, at_, all⟩ := h; ⟨address, fields, constants, is, sees there (by nofun), at_, all.seen sees⟩
theorem Onward.seen {next : Setting} {now : State} (h : Onward G s next beside objects now) : Sees ((s.whole beside).seen objects) ((next.whole beside).seen now.objects) := by rw [← shown_whole, ← shown_whole]; exact h.sees
/-- A record of two fields is of its type where each field is of its. -/
theorem pair_is {word a b : String} {x y : Value} {A B : Ty} {address : Nat} (apart : (b == a) = false) (there : objects[address]? = some (.record word [(a, x), (b, y)])) (hx : (G).is s objects A x) (hy : (G).is s objects B y) : (G).is s objects (.record word [(a, A), (b, B)]) (.object address) := by
  refine .record (fun field => (List.lookup field [(a, x), (b, y)]).getD .nothing) there rfl ?_ ?_ <;>
  · intro field kind among; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at among
    rcases among with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [List.lookup, apart] <;> assumption
/-- A case written is one of its type. -/
theorem written_case_is {case : Term} {value : Value} (h : WritesCase objects case value) : (G).is s objects (.record "WrittenCase" [("name", .text), ("type", .atom "Term")]) value :=
  let ⟨_, _, _, is, there, held⟩ := h; is ▸ pair_is (by decide) there (.text _) (.atom (.term held))
/-- A building begun beside an environment, in the same world. -/
theorem building_begun {state : State} (fine : Fine G s beside state.globals state.objects) : Calls exported (key% "building (Environment) -> Building") [.object s.r.record] state (Right fun value after => ∃ (n : Nat) (more : List Object), after = { state with objects := state.objects ++ more } ∧
    Onward G s (s.with ((n, .list []) :: s.r.beside)) beside state.objects after ∧ (G).is (s.with ((n, .list []) :: s.r.beside)) ((G).shown (s.with ((n, .list []) :: s.r.beside)) beside after.objects) Infer.building value) := by
  obtain ⟨locals, globals, objects, world⟩ := state
  have one := (Onward.first (now := State.mk [] globals objects world) fine).more (after := State.mk [] globals (objects ++ [.list []]) world) [.list []] rfl rfl
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward checker_begun (names := []) (state := State.mk _ _ _ _) (by exact one.fine) (by exact List.getElem?_concat_length)
  rintro c _ ⟨n, more, rfl, grows, sees, fine', is⟩
  refine (building_made _ _ _ _).mpr ?_
  have two := (one.then (after := State.mk [] globals (objects ++ [.list []] ++ more) world) ⟨grows, grows.became.within, sees, fine'⟩).more (after := State.mk [] globals (objects ++ [.list []] ++ more ++ [.record "Building" [("e", .object s.r.record), ("c", c)]]) world) [_] rfl rfl
  refine ⟨n, [.list []] ++ more ++ [.record "Building" [("e", .object s.r.record), ("c", c)]], by simp, ⟨two.grows, two.within, two.sees, two.fine⟩, ?_⟩
  have there : (G).shown (s.with ((n, .list []) :: s.r.beside)) beside (objects ++ [.list []] ++ more ++ [.record "Building" [("e", .object s.r.record), ("c", c)]]) = _ := shown_whole
  have low : Old ((s.with ((n, .list []) :: s.r.beside)).whole beside).own (objects ++ [.list []] ++ more) := old_fine fine'
  exact pair_is (by decide) (by rw [there]; exact low.last) (.atom .environment) ((G).is_later is ((G).still _) ((G).shown_more _))

/-- A block without levels declared from an environment that stands leaves one that stands, in a world that knows the block. -/
theorem block_onward (depth : Nat) {written : WrittenBlock} {w l : Nat} {parameters types : Value} {now : State} (fine : Fine G s beside now.globals now.objects) (writes : Writes ((G).shown s beside now.objects) written (.object w))
    (there : ((G).shown s beside now.objects)[w]? = some (.record "InductiveBlock" [("levels", .object l), ("parameters", parameters), ("types", types)])) (bare : ((G).shown s beside now.objects)[l]? = some (.list [])) :
    Calls (checking depth) (key% "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts") [.object s.r.record, .object w, .truth false] now (Right fun value after => ∃ (larger : World) (all : Dependences) (waits : Int → Prop), Onward G s (s.on larger all waits) beside now.objects after ∧
      larger.counting = s.world.counting ∧ larger.signs = s.world.signs ∧ larger.Counted ∧ larger.Holds [] written ((s.whole beside).seen after.objects) value) := by
  rw [shown_whole] at writes there bare
  have good : Upright s.world (s.whole beside) s.waits s.all now := ⟨fine.good.settled, fine.good.counted, fine.good.enrolled, fine.good.equipped, fine.good.kept⟩
  refine Calls.rightly (inductive_worded good (Setting.Good.words fine.good) depth false writes ⟨w, _, rfl, there, rfl⟩ (names := []) ⟨l, rfl, bare⟩) ?_
  rintro value after ⟨-, let_in⟩
  obtain ⟨added, larger, more, within, settled, counted, holds, ⟨counting, signs⟩, vacant, blocked, goes⟩ := let_in.settled good.settled good.counted
  obtain ⟨grows, sees, fine'⟩ := onward_good fine (.block .same vacant blocked settled) signs (good.after settled counted ⟨goes.globals, goes.output, goes.sees, goes.enrolled⟩) goes
  exact ⟨larger, more, _, ⟨grows, within, sees, fine'⟩, counting, signs, counted, holds⟩
rests_on building_begun
rests_on block_onward
/-- A state is inside a function where each of its locals is of its variable's type. -/
theorem inside_of {variables : List (String × Typing.Kind)} {state : State} (fine : Fine G s beside state.globals state.objects) (single : (variables.map (·.1)).Nodup)
    (each : ∀ one ∈ state.locals, ∃ of, (one.1, Typing.Kind.plain of) ∈ variables ∧ (G).is s ((G).shown s beside state.objects) of one.2) : Typing.Inside environment_ground variables s beside [] state := by
  refine ⟨fine, by simp, fun name kind among value there => ?_⟩
  obtain ⟨of, among', is⟩ := each (name, value) (by
    clear each; revert there; induction state.locals with
    | nil => intro there; cases there
    | cons one rest ih => obtain ⟨name', value'⟩ := one; intro there; rw [List.lookup_cons] at there; split at there
                          · next same => cases there; rw [show name = name' by simpa using same]; exact .head _
                          · exact .tail _ (ih there))
  rw [Typing.one_kind single among among']; exact is
/-- A variable is among a function's. -/
macro "among_them" : tactic => `(tactic| (repeat first | exact List.Mem.head _ | refine List.Mem.tail _ ?_))
rests_on inside_of
/-- What stands after a typed stretch goes on from what stood before. -/
theorem onward_later {next : Setting} {lists : List Typing.Filled} {state after : State} (later : Typing.Later environment_ground s beside [] state.objects next beside lists after.objects) (fine : Fine G next (Typing.opened lists ++ beside) after.globals after.objects) : Onward G s next beside state.objects after :=
  have sees : Sees _ _ := Typing.closing environment_ground next beside lists after.objects
  ⟨later.grows, later.grows.became.within, Sees.then later.sees sees, fine.later (Typing.Ground.fewer environment_ground (before := []) fine.good) (Typing.Ground.still environment_ground _) sees⟩
/-- The last stretch of a function: what stands after it goes on from the function's start. -/
theorem stretch_ends {depth : Nat} {variables : List (String × Typing.Kind)} {forms : List Form} {types : List Ty} (typed : Typing.AllTypes environment_lexicon exported variables (.plain .any) forms types) (single : (variables.map (·.1)).Nodup)
    {first next : Setting} {objects : List Object} {locals : List (String × Value)} {state : State} (before : Onward G first next beside objects state) (inside : Typing.Inside environment_ground variables next beside [] state) :
    MeetsAll (checking depth) forms state (fun _ after => ∃ last, Onward G first last beside objects { after with locals }) (Ending (fun _ after => ∃ last, Onward G first last beside objects after) locals) := by
  have goes : ∀ {last : Setting} {lists : List Typing.Filled} {after : State}, Typing.Later environment_ground next beside [] state.objects last beside lists after.objects → Typing.Inside environment_ground variables last beside lists after → ∃ last, Onward G first last beside objects { after with locals } := fun later inside =>
    have all := before.then (onward_later later inside.fine); ⟨_, all.grows, all.within, all.sees, all.fine⟩
  rcases stretch_does typed single (depth := depth) inside with far | ⟨after, values, gave, _, _, later, inside'⟩ | ⟨after, outcome, stops, over, comes⟩
  · exact .inl far
  · exact .inr (.inl ⟨after, values, gave, goes later inside'⟩)
  · refine .inr (.inr ⟨after, outcome, stops, ?_⟩)
    cases outcome <;> first | exact trivial | exact over rfl | (obtain ⟨_, _, later, inside', -⟩ := comes; exact goes later inside')
rests_on stretch_ends
end Language.Kernel
