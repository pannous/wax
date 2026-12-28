/- What letting the ints in runs through: the names of their two cases made a block, typed stretches that go on into further ones, and the ints put to the environment. -/
import counts_run
import unset
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
local notation "G" => environment_ground
variable {s : Setting} {beside : List (Nat × Object)} {globals : List (String × Value)} {objects : List Object} {world : Host.World}

/-! ### What goes on, the int's cases let in too -/

/-- What stands now came of what stood by licensed steps, among them the one that lets the int's two cases in. -/
structure Proceeds (s s' : Setting) (beside : List (Nat × Object)) (objects : List Object) (now : State) : Prop where
  follows : s.Follows s'
  became : s.world.Became s.all (fun _ => False) s'.world s'.all (fun _ => False)
  sees : Sees ((G).shown s beside objects) ((G).shown s' beside now.objects)
  fine : Fine G s' beside now.globals now.objects
theorem Onward.proceeds {s' : Setting} {now : State} (h : Onward G s s' beside objects now) : Proceeds s s' beside objects now := ⟨h.grows.toFollows, h.grows.became, h.sees, h.fine⟩
theorem Setting.Follows.then {one two three : Setting} (first : one.Follows two) (next : two.Follows three) : one.Follows three :=
  ⟨by obtain ⟨_, _, a⟩ := first.roll; obtain ⟨_, _, b⟩ := next.roll; exact ⟨_, _, by rw [b, a]⟩, fun place items is => let ⟨items', is⟩ := first.lists place items is; next.lists place items' is,
    fun is => let ⟨_, _, is⟩ := first.counts is; next.counts is⟩
theorem Proceeds.then {two three : Setting} {between after : State} (first : Proceeds s two beside objects between) (next : Proceeds two three beside between.objects after) : Proceeds s three beside objects after :=
  ⟨first.follows.then next.follows, first.became.then next.became, Sees.then first.sees next.sees, next.fine⟩
theorem Proceeds.on {s' : Setting} {now : State} (h : Proceeds s s' beside objects now) (locals : List (String × Value)) : Proceeds s s' beside objects { now with locals } := ⟨h.follows, h.became, h.sees, h.fine⟩
/-- What is of a type is so still. -/
theorem is_after {s' : Setting} {objects others : List Object} {of : Ty} {value : Value} (follows : s.Follows s') (sees : Sees objects others) (h : (G).is s objects of value) : (G).is s' others of value :=
  Typing.Is.later h sees fun _ _ is => AtomOf.later follows sees is

/-! ### Typed stretches one after another -/

/-- A typed stretch, whatever comes after it: the state is inside the function still, and each variable the stretch does not write is as it was. -/
theorem stretch_goes {depth : Nat} {variables : List (String × Typing.Kind)} {forms : List Form} {types : List Ty} (typed : Typing.AllTypes environment_lexicon exported variables (.plain .any) forms types) (single : (variables.map (·.1)).Nodup)
    (plain : ∀ one ∈ variables, ∃ of, one.2 = .plain of) {locals : List (String × Value)} {state : State} {R : State → Prop} (inside : Typing.Inside environment_ground variables s beside [] state)
    (gives : ∀ last after, Onward G s last beside state.objects after → R { after with locals }) :
    MeetsAll (checking depth) forms state (fun _ after => ∃ last, Onward G s last beside state.objects after ∧ Typing.Inside environment_ground variables last beside [] after ∧ ∀ key, Form.anyWrites key forms = false → after.locals.lookup key = state.locals.lookup key)
      (Ending (fun _ => R) locals) := by
  rcases stretch_does typed single (depth := depth) inside with far | ⟨after, values, ⟨steps, ran⟩, last, lists, later, inside'⟩ | ⟨after, outcome, stops, over, comes⟩
  · exact .inl far
  · have onward_ := onward_later later inside'.fine
    refine .inr (.inl ⟨after, values, ⟨steps, ran⟩, last, onward_, ⟨onward_.fine, by simp, fun name kind among value there => ?_⟩, fun key unset => ?_⟩)
    · obtain ⟨of, is⟩ := plain _ among
      cases is
      exact (G).is_later (inside'.locals name _ among value there) ((G).still _) (Typing.closing environment_ground last beside lists after.objects)
    · have kept := runAll_keeps (key := key) (one := fun state form => run_keeps (program := checking depth) steps state form) (state := state) unset
      rw [ran] at kept; exact kept
  · refine .inr (.inr ⟨after, outcome, stops, ?_⟩)
    cases outcome <;> first | exact trivial | exact over rfl | (obtain ⟨_, _, later, inside', -⟩ := comes; exact gives _ _ (onward_later later inside'.fine))
rests_on stretch_goes
theorem MeetsAll.weaken {program : Program} {forms : List Form} {state : State} {next more : List Value → State → Prop} {post : Post} (h : MeetsAll program forms state next post) (le : ∀ values after, next values after → more values after) : MeetsAll program forms state more post :=
  h.imp id (Or.imp (fun ⟨after, values, gave, is⟩ => ⟨after, values, gave, le _ _ is⟩) id)

/-! ### The ints put to the environment -/

/-- The world has the int's two cases once the environment says them. -/
theorem signed_fine {natural negative : Term} {fields : List (String × Value)} {type first second sum minus above : Value} (fine : Fine G s beside globals objects) (there : objects[s.r.record]? = some (.record "Environment" fields)) (unsigned : s.world.signs = none)
    (of : s.world.Signed natural negative) (each : ∀ value ∈ [type, first, second, sum, minus, above], ∃ term, Held ((s.whole beside).seen objects) term value) (one : Held ((s.whole beside).seen objects) natural first) (two : Held ((s.whole beside).seen objects) negative second) :
    ∃ s', Proceeds s s' beside objects ⟨[], globals, (objects ++ [Object.record "Integers" [("type", type), ("natural", first), ("negative", second), ("sum", sum), ("minus", minus), ("not_above", above)]]).set s.r.record (.record "Environment" (replaced "integers" (.object objects.length) fields)), world⟩ := by
  obtain ⟨settled, counted, enrolled, ⟨rows, constants⟩, kept⟩ := fine.good
  obtain ⟨sees_, enrolled'⟩ := Enrolled.signed (r := s.tells beside) enrolled there unsigned each one two
  have settled' := settled.signing counted of
  have within := World.signing_within (natural := natural) (negative := negative) unsigned
  let s' : Setting := s.on (s.world.signing natural negative)
  have follows : s.Follows s' := ⟨⟨_, _, rfl⟩, fun _ items is => ⟨items, is⟩, fun is => ⟨_, _, is⟩⟩
  have became : s.world.Became s.all (fun _ => False) s'.world s'.all (fun _ => False) := .signs .same unsigned of settled'
  have sees : Sees ((G).shown s beside objects) ((G).shown s' beside ((objects ++ [Object.record "Integers" [("type", type), ("natural", first), ("negative", second), ("sum", sum), ("minus", minus), ("not_above", above)]]).set s.r.record (.record "Environment" (replaced "integers" (.object objects.length) fields)))) := by
    rw [shown_whole, shown_whole]; exact sees_
  refine ⟨s', follows, became, sees, ?_, fun key of among value is => is_after follows sees (fine.kept key of among value is)⟩
  exact ⟨settled', fun other block is family among own => (counted other block is family among own).wider within, enrolled'.known fun _ is => ⟨is.exact_, is.told, is.names, is.waits⟩, ⟨rows.imp fun _ is => ⟨is.1, is.2.seen sees_⟩, constants.seen sees_⟩, kept.seen sees_⟩
rests_on signed_fine
/-- A bridge more in the environment's list of them. -/
theorem bridged_onward {fields : List (String × Value)} (items : List Value) (fine : Fine G s beside globals objects) (there : objects[s.r.record]? = some (.record "Environment" fields)) :
    fields.lookup "bridges" = some (.object s.r.bridges) ∧ Onward G s s beside objects ⟨[], globals, (objects.set s.r.bridges (.list items)).set s.r.record (.record "Environment" (replaced "bridges" (.object s.r.bridges) fields)), world⟩ := by
  have good := good_upright (world := world) fine.good
  obtain ⟨is, goes⟩ := Enrolled.bridged (r := s.tells beside) items good.enrolled there
  have goes := goes [] globals world
  have sees : Sees ((G).shown s beside objects) ((G).shown s beside ((objects.set s.r.bridges (.list items)).set s.r.record (.record "Environment" (replaced "bridges" (.object s.r.bridges) fields)))) := by rw [shown_whole, shown_whole]; exact goes.sees
  obtain ⟨grows, _, fine'⟩ := onward_good (larger := s.world) fine .same rfl (good.after good.settled good.counted ⟨goes.globals, goes.output, goes.sees, goes.enrolled⟩) goes
  exact ⟨is, grows, .here, sees, fine'⟩
rests_on bridged_onward

/-! ### The names of the int's cases, each made a case of a count -/

theorem int_word : Gives exported (key% "INT_WORD () -> text") [] (.text "int") := by word_does []
theorem said_text (said : String) : Gives exported (key% "text (text) -> text") [.text said] (.text said) := by word_does []
/-- A case of the ints: a count makes an int. -/
def intCase (count : Term) : Term := .pi (.sort (.successor .zero)) (.pi count (.bound 1))
theorem int_case_made {own : Nat → Bool} {state : State} {count : Term} {header number : Value} (old : Old own state.objects) (hx : Held (hide own state.objects) (.sort (.successor .zero)) header) (hc : Held (hide own state.objects) count number) (name : String) :
    Calls exported (key% "λ (fn λ<Term, Term>, text) -> WrittenCase" ∈ "int_declared (Environment) -> int") [.text name] state (Adds own state (WritesCase · (intCase count))) [(variable% "header" ∈ "int_declared (Environment) -> int", header), (variable% "count" ∈ "int_declared (Environment) -> int", number)] := by
  obtain ⟨locals, globals, objects, world⟩ := state
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓int_word.calls, ↓(said_text _).calls, ↓(texts_joined _ _).calls]
  onward bound_shown 1 (state := State.mk _ _ _ _) (by exact old)
  rintro x _ ⟨more1, rfl, bound⟩
  have old1 := old.more (more := more1)
  straight []
  onward pi_shown (state := State.mk _ _ _ _) _ (by exact old1) (by exact hc.seen (hides_more more1)) (by exact bound)
  rintro x _ ⟨more2, rfl, inner⟩
  have old2 := old1.more (more := more2)
  straight []
  onward pi_shown (state := State.mk _ _ _ _) _ (by exact old2) (by exact (hx.seen (hides_more more1)).seen (hides_more more2)) (by exact inner)
  rintro x _ ⟨more3, rfl, whole⟩
  have old3 := old2.more (more := more3)
  straight []
  ending case_shown (state := State.mk _ _ _ _) ("int." ++ name) (by exact old3) (by exact whole)
  rintro case _ ⟨more4, rfl, is⟩
  exact ⟨more1 ++ more2 ++ more3 ++ more4, by simp, is⟩
rests_on int_case_made
list_news cases_of text_list "text" case_list "WrittenCase"
/-- The int's two cases as they are written. -/
theorem int_cases_made {own : Nat → Bool} {state : State} {count : Term} {header number : Value} {list : Nat} (old : Old own state.objects) (there : state.objects[list]? = some (.list [.text "natural", .text "negative"])) (hx : Held (hide own state.objects) (.sort (.successor .zero)) header) (hc : Held (hide own state.objects) count number) :
    Calls exported (key% "map (list<text>, (text) -> WrittenCase) -> list<WrittenCase>") [.object list, .function (key% "λ (fn λ<Term, Term>, text) -> WrittenCase" ∈ "int_declared (Environment) -> int") [(variable% "header" ∈ "int_declared (Environment) -> int", header), (variable% "count" ∈ "int_declared (Environment) -> int", number)]] state
      (Adds own state fun seen value => Each seen (WritesCase seen) (List.replicate 2 (intCase count)) value) := by
  refine Calls.rightly (cases_of (own := own) old (fun _ objects value => WritesCase objects (intCase count) value) (fun sees is => is.seen sees) there fun place item is now own' _ _ old' sees => ?_) ?_
  · obtain ⟨name, rfl⟩ : ∃ name, item = .text name := match place, is with | 0, rfl => ⟨_, rfl⟩ | 1, rfl => ⟨_, rfl⟩
    exact int_case_made old' (hx.seen sees) (hc.seen sees) name
  · rintro value _ ⟨more, rfl, out, results, rfl, there, count_, each⟩
    refine ⟨more, rfl, out, results, rfl, there, count_, fun place term is => ?_⟩
    obtain ⟨low, rfl⟩ := List.getElem?_eq_some_iff.mp is
    have low' : place < results.length := by rw [count_]; simpa using low
    exact ⟨_, List.getElem?_eq_getElem low', by rw [List.getElem_replicate]; exact each place _ (List.getElem?_eq_getElem low')⟩
rests_on int_cases_made
/-- The counts of an environment stand on its roll. -/
theorem counts_show {known : World} {r : Roll} (h : Enrolled known r objects) : Shows r.counts (r.seen objects) objects := ⟨hide_sees, fun one among => ((h.facts .counts).2 one among).1⟩
/-- The numbers asked for are read in their place. -/
theorem number_read {known : World} {value : Value} {state : State} {roll : List (Nat × Object)} {counting : Counting} {own : Nat → Bool} (is : Numbers known counting roll (hide own state.objects) value) (shows : Shows roll (hide own state.objects) state.objects) : ∃ address fields number zero, value = .object address ∧ state.objects[address]? = some (.record "Numbers" fields) ∧
    fields.lookup "number" = some number ∧ Held (hide own state.objects) counting.number number ∧ fields.lookup "zero" = some zero ∧ Held (hide own state.objects) counting.zero zero := by
  obtain ⟨address, fields, _, _, _, rfl, there, ⟨number, number_is, number_held⟩, ⟨zero, zero_is, zero_held⟩, -⟩ := is
  exact ⟨address, fields, number, zero, rfl, there _ shows, number_is, number_held, zero_is, zero_held⟩
end Language.Kernel
