/- The types of the texts and of the truths put to an environment: `literals_declared` keeps the environment good, by the rule that lets the literals in. -/
import truths_split
import ints_run
import counts_declared
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000
local notation "G" => environment_ground
variable {s : Setting} {beside : List (Nat × Object)} {globals : List (String × Value)} {objects : List Object} {world : Host.World} {r : Roll}

theorem Old.fresh {own : Nat → Bool} {objects : List Object} (old : Old own objects) : own objects.length = false := by
  cases is : own objects.length with
  | false => rfl
  | true => exact absurd (old _ is) (Nat.lt_irrefl _)
/-- The constant of a name, at these levels, is of the id the name stands for. -/
theorem constant_meant (depth : Nat) {own : Nat → Bool} {name : String} {id : Int} {levels : List Level} {list : Value} (state : State) (meant : Meant r state.objects name id) (old : Old own state.objects) (there : Items (hide own state.objects) (levels.map Level.held) list) :
    Calls (checking depth) (key% "constant_of (Environment, text, list<Level>) -> Term") [.object r.record, .text name, list] state (Adds own state fun seen value => Held seen (.constant id levels) value) := by
  obtain ⟨locals, globals, objects, output⟩ := state
  refine Calls.right (function := function% "constant_of (Environment, text, list<Level>) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  have meant := fun less locals => List.append_nil objects ▸ meant less locals globals output []
  straight []
  onward meant depth _
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  have made locals := constant_made (levels := levels) id name (State.hiding own (State.mk locals globals objects output)) there
  ending (Calls.adds (own := own) (holds := (Held · (.constant id levels))) (Calls.among (places := own) (state := State.mk _ globals objects output) (made _) (fun sees held => held.seen sees) old))
  rintro value _ ⟨more, rfl, held⟩
  exact ⟨more, rfl, held⟩
rests_on constant_meant
/-- The world has the literals once the environment says them. -/
theorem literals_fine {fields : List (String × Value)} {a b c d e : Value} {text : Int} {declared : Declared} {yes no truth : Term} (fine : Fine G s beside globals objects) (there : objects[s.r.record]? = some (.record "Environment" fields)) (unsaid : fields.lookup "literals" = some .nothing)
    (known : s.world.declared text = some declared) (bare : declared.levels = []) (of : declared.type = .sort (.successor .zero)) (kind : declared.kind = .postulate) (blockless : s.world.block text = none) (truths : s.world.Truths yes no)
    (ha : Held ((s.whole beside).seen objects) (.constant text []) a) (hb : Held ((s.whole beside).seen objects) truth b) (hd : Held ((s.whole beside).seen objects) yes d) (he : Held ((s.whole beside).seen objects) no e)
    (chooses : Choosing s.world ((s.whole beside).seen objects) no yes c) (cased : ∃ id kind, yes = .constant id [] ∧ s.world.declared id = some ⟨[], truth, kind⟩) :
    ∃ s', Onward G s s' beside objects ⟨[], globals, (objects ++ [Object.record "Literals" [("text", a), ("truth", b), ("split", c), ("yes_case", d), ("no_case", e)]]).set s.r.record (.record "Environment" (replaced "literals" (.object objects.length) fields)), world⟩ := by
  obtain ⟨settled, counted, enrolled, ⟨rows, constants⟩, kept⟩ := fine.good
  obtain ⟨fields', there', says⟩ := enrolled.facts .record
  obtain rfl : fields' = fields := by
    have both := there'.symm.trans there
    simpa using both
  obtain ⟨untexted, untruthed⟩ : s.world.text = none ∧ s.world.truths = none := by
    obtain ⟨_, _, _, is, -, -, ⟨rfl, none_⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, -⟩, -⟩ := says.speaks
    · exact none_
    · rw [unsaid] at is; cases is
  obtain ⟨sees_, enrolled'⟩ := Enrolled.literate (r := s.tells beside) (text := text) enrolled there unsaid id ha hb hd he chooses cased
  let larger : World := { s.world with text := some (.constant text []), truths := some (yes, no) }
  have became : s.world.Became s.all (fun _ => False) larger s.all (fun _ => False) := .literals .same untexted untruthed known bare of kind blockless id truths
  have within := became.within
  let s' : Setting := s.on larger s.all
  have grows : s.Grows s' := ⟨⟨⟨_, _, rfl⟩, fun _ items is => ⟨items, is⟩, fun is => ⟨_, _, is⟩⟩, became, rfl⟩
  have sees : Sees ((G).shown s beside objects) ((G).shown s' beside ((objects ++ [Object.record "Literals" [("text", a), ("truth", b), ("split", c), ("yes_case", d), ("no_case", e)]]).set s.r.record (.record "Environment" (replaced "literals" (.object objects.length) fields')))) := by
    rw [shown_whole, shown_whole]; exact sees_
  refine ⟨s', grows, within, sees, fine.later (world' := s') ?_ grows sees⟩
  exact ⟨settled.literals_told counted known bare truths, fun other block is family among own => (counted other block is family among own).wider within, enrolled'.known fun _ is => ⟨is.exact_, is.told, is.names, is.waits⟩, ⟨rows.imp fun _ is => ⟨is.1, is.2.seen sees_⟩, constants.seen sees_⟩, kept.seen sees_⟩
rests_on literals_fine

theorem texts_word : ∃ word, Gives exported (key% "TEXTS () -> text") [] (.text word) := ⟨"texts", by word_does []⟩
/-- The record of the literals. -/
theorem literals_makes (a b c d e : Value) (state : State) (post : Post) : Calls exported (key% "Literals (Term, Term, Term, Term, Term) -> Literals") [a, b, c, d, e] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Literals" [("text", a), ("truth", b), ("split", c), ("yes_case", d), ("no_case", e)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
set_option hygiene false in
local macro "refused_here" : tactic => `(tactic| (straight [↓(inverted _).calls]; exact ⟨refused_never (by rfl), by repeat first | exact easy | refine Post.onValue_easy ?_⟩))
/-- A type of no levels and no cases as the texts', and a type of two cases that hold nothing as the truths'. -/
theorem literals_door : Door G (key% "literals_declared (Environment, text, text) -> ø") [.atom "Environment", .text, .text] (.plain .any) := by
  refine door_deep (by known) (by rfl) fun depth _ s beside globals objects world _ fine each => ?_
  obtain _ | ⟨e_is, _ | ⟨text_is, _ | ⟨truth_is, _ | _⟩⟩⟩ := each
  obtain rfl := environment_of e_is
  obtain ⟨text_name, rfl⟩ := text_of text_is
  obtain ⟨truth_name, rfl⟩ := text_of truth_is
  have good := good_upright (world := world) fine.good
  have old := old_fine fine
  have level := good.equipped.constants.level
  obtain ⟨text, text_meant⟩ := name_meant (r := s.tells beside) good.enrolled text_name
  obtain ⟨truth, truth_meant⟩ := name_meant (r := s.tells beside) good.enrolled truth_name
  obtain ⟨split, split_meant⟩ := name_meant (r := s.tells beside) good.enrolled (truth_name ++ ".recursor")
  obtain ⟨rule, rule_is⟩ := texts_word
  have start : Onward G s s beside objects (State.mk [] globals objects world) := Onward.first (now := State.mk [] globals objects world) fine
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
  generalize ends : Ending _ _ = post
  have easy : post.easy := ends ▸ Ending.easy _ _
  straight [↓level_kept (state := State.mk _ globals _ _) (by exact level)]
  onward universe_shown (.successor .zero) (state := State.mk _ _ _ _) (by exact old)
  rintro data _ ⟨more1, rfl, data_held⟩
  have old1 := old.more (more := more1)
  straight []
  have old1' := old1.more (more := [.list []])
  onward constant_meant depth (r := s.tells beside) (levels := []) (State.mk _ _ _ _) (by exact (text_meant.more _).more _) (by exact old1') (by exact ⟨_, rfl, shown_at (by simp) (by have := old1.fresh; simpa using this)⟩)
  rintro word _ ⟨more2, rfl, word_held⟩
  have two := start.more (after := State.mk [] globals (objects ++ more1 ++ [.list []] ++ more2) world) (more1 ++ [.list []] ++ more2) rfl (by simp)
  have text_meant := ((text_meant.more more1).more [.list []]).more more2
  have truth_meant := ((truth_meant.more more1).more [.list []]).more more2
  have split_meant := ((split_meant.more more1).more [.list []]).more more2
  have data_held := (data_held.seen (hides_more [.list []])).seen (hides_more more2)
  have old2 := old1'.more (more := more2)
  try dsimp only at data_held word_held
  try dsimp only
  generalize objects ++ more1 ++ [.list []] ++ more2 = objects2 at two text_meant truth_meant split_meant data_held word_held old2 ⊢
  straight []
  have old2' := old2.more (more := [.list []])
  onward constant_meant depth (r := s.tells beside) (levels := []) (State.mk _ _ _ _) (by exact truth_meant.more _) (by exact old2') (by exact ⟨_, rfl, shown_at (by simp) (by have := old2.fresh; simpa using this)⟩)
  rintro truth_ _ ⟨more3, rfl, truth_held⟩
  have three := two.more (after := State.mk [] globals (objects2 ++ [.list []] ++ more3) world) ([.list []] ++ more3) rfl (by simp)
  have split_meant := (split_meant.more [.list []]).more more3
  have data_held := (data_held.seen (hides_more [.list []])).seen (hides_more more3)
  have word_held := (word_held.seen (hides_more [.list []])).seen (hides_more more3)
  have old3 := old2'.more (more := more3)
  try dsimp only at data_held word_held truth_held
  try dsimp only
  generalize objects2 ++ [.list []] ++ more3 = objects3 at three split_meant data_held word_held truth_held old3 ⊢
  straight [↓(recursor_word _).calls]
  have old3' := old3.more (more := [.list [.case (case% "Zero") []]])
  onward constant_meant depth (r := s.tells beside) (levels := [.zero]) (State.mk _ _ _ _) (by exact split_meant.more _) (by exact old3') (by exact ⟨_, rfl, shown_at (by simp; rfl) (by have := old3.fresh; simpa using this)⟩)
  rintro split_ _ ⟨more4, rfl, split_held⟩
  have four := three.more (after := State.mk [] globals (objects3 ++ [.list [.case (case% "Zero") []]] ++ more4) world) ([.list [.case (case% "Zero") []]] ++ more4) rfl (by simp)
  have data_held := (data_held.seen (hides_more [.list [.case (case% "Zero") []]])).seen (hides_more more4)
  have word_held := (word_held.seen (hides_more [.list [.case (case% "Zero") []]])).seen (hides_more more4)
  have truth_held := (truth_held.seen (hides_more [.list [.case (case% "Zero") []]])).seen (hides_more more4)
  have old4 := old3'.more (more := more4)
  try dsimp only at data_held word_held truth_held split_held
  try dsimp only
  generalize objects3 ++ [.list [.case (case% "Zero") []]] ++ more4 = objects4 at four data_held word_held truth_held split_held old4 ⊢
  clear old old1 old1' old2 old2' old3 old3' two three text_meant truth_meant split_meant
  have good := good_upright (world := world) four.fine.good
  have enrolled : Enrolled s.world (s.tells beside) objects4 := good.enrolled
  have tells := enrolled.tells
  straight []
  -- the type of the texts
  onward declaration_of_founds depth (State.mk _ _ _ _) (by exact Shows.rolled (own := (s.tells beside).own)) (by exact tells) (by exact word_held)
  rintro _ _ ⟨rfl, ⟨address, name, levels_, type_, kind_, rfl, opaque_there, -, blockless⟩, ⟨names, type, kind⟩, known, address', name', _, _, _, same_, opaque_there', ⟨list, rfl, list_there⟩, type_held, kinded⟩
  cases same_
  have alike := opaque_there.symm.trans opaque_there'
  simp at alike
  obtain ⟨rfl, rfl, rfl, rfl⟩ := alike
  clear opaque_there'
  have opaque_raw := hide_sees opaque_there nofun
  straight [↓rule_is.calls]
  -- the type of the truths
  onward block_of_founds depth (State.mk _ _ _ _) (by exact Shows.rolled (own := (s.tells beside).own)) (by exact tells) (by exact truth_held)
  rintro facts _ ⟨rfl, block, block_known, told⟩
  obtain ⟨fields, record_there, says⟩ := enrolled.facts .record
  have facts_of := says
  have record_raw : objects4[s.r.record]? = some (.record "Environment" fields) := record_there
  have part := part_is record_raw
  obtain ⟨literals, literals_is, absent, literals_missing, unsaid⟩ : ∃ literals, fields.lookup "literals" = some literals ∧ ∃ absent, Gives exported (key% "missing (Literals?) -> bool") [literals] (.truth absent) ∧ (absent = true → literals = .nothing) := by
    obtain ⟨literals, _, _, is, -, -, ⟨rfl, -⟩ | ⟨address, _, _, _, _, _, _, _, _, _, rfl, -⟩, -⟩ := says.speaks
    · exact ⟨_, is, true, tells_literals_missing (.inl ⟨rfl, rfl⟩), fun _ => rfl⟩
    · exact ⟨_, is, false, tells_literals_missing (.inr ⟨⟨address, rfl⟩, rfl⟩), nofun⟩
  have has_count := fun locals post => text_list_count (State.mk locals globals objects4 world) (by exact hide_sees list_there nofun) post
  have type_apart := fun locals => same_apart (own := (s.tells beside).own) (State.mk locals globals objects4 world) (by exact type_held) (by exact data_held) (by exact old4)
  obtain ⟨keys, values, promised, waits_all⟩ := enrolled.facts .promised
  cases kinded with
  | postulate =>
    straight [opaque_raw, part_is opaque_raw, List.lookup, ↓has_count, ↓(same_ints _ _).calls]
    refine ⟨fun bare => ?_, fun _ => ?_⟩
    · onward type_apart _
      rintro _ _ ⟨same, more1, rfl, rfl, alike⟩
      have part1 := part_is (kept more1 record_raw)
      cases same
      · straight [part1, literals_is, ↓literals_missing.calls, ↓(inverted _).calls]
        cases absent <;> refused_here
      have type_is := alike rfl
      straight [part1, facts_of.promised]
      onward constant_id_is (seen := hide (s.whole beside).own (objects4 ++ more1)) (State.mk _ _ (objects4 ++ more1) _) (by exact hide_sees) (by exact word_held.seen (hides_more more1))
      rintro _ _ ⟨rfl, rfl⟩
      straight []
      onward truths_has depth text (State.mk _ _ (objects4 ++ more1) _) (by exact MapHeld.seen promised fun there _ => kept more1 there)
      rintro _ _ ⟨rfl, waiting, rfl, waits_is⟩
      cases waiting
      · straight [part1, literals_is, ↓literals_missing.calls, ↓(inverted _).calls]
        cases absent
        · refused_here
        obtain rfl := unsaid rfl
        straight []
        have shown : Sees (hide (s.whole beside).own objects4) (objects4 ++ more1 ++ [.list [truth_, truth_]]) := fun there real => kept _ (kept _ (hide_sees there real))
        onward block_shaped_told (relates := .sort (.successor .zero)) (makes := [.constant truth [], .constant truth []]) (State.mk _ _ (objects4 ++ more1 ++ [.list [truth_, truth_]]) _) (by exact told.seen shown) (by exact data_held.seen shown) (by exact AllHeld.two (by simp) (truth_held.seen shown) (truth_held.seen shown))
        rintro _ _ ⟨more2, rfl, fits, rfl, shaped⟩
        cases fits
        · straight []
          refused_here
        obtain ⟨level_count, parameters_none, family, alone, both⟩ := shaped rfl
        straight [↓(inverted _).calls]
        have five := four.more (after := State.mk [] globals (objects4 ++ more1 ++ [.list [truth_, truth_]] ++ more2) world) (more1 ++ [.list [truth_, truth_]] ++ more2) rfl (by simp)
        have onto : Sees (hide (s.whole beside).own objects4) (hide (s.whole beside).own (objects4 ++ more1 ++ [.list [truth_, truth_]] ++ more2)) := fun there real => hides_more _ (hides_more _ (hides_more _ there real) real) real
        have word_held := word_held.seen onto
        have truth_held := truth_held.seen onto
        have split_held := split_held.seen onto
        have told : Blocks (hide (s.whole beside).own (objects4 ++ more1 ++ [.list [truth_, truth_]] ++ more2)) block facts := told.seen onto
        have record_raw := kept more2 (kept [.list [truth_, truth_]] (kept more1 record_raw))
        try dsimp only
        generalize objects4 ++ more1 ++ [.list [truth_, truth_]] ++ more2 = objects5 at five word_held truth_held split_held told record_raw ⊢
        have good := good_upright (world := world) five.fine.good
        have old5 := old_fine five.fine
        have enrolled : Enrolled s.world (s.tells beside) objects5 := good.enrolled
        have settled := good.settled
        obtain ⟨own_id, one, two, cases_, truths, ⟨kind, two_known⟩⟩ := Block.truths settled good.counted block_known (List.length_eq_zero_iff.mp (by omega)) (by omega) alone both
        have real : truth ≠ 0 := by
          obtain ⟨⟨_, there, -⟩, -⟩ := good.counted.bare settled block_known (by rw [alone]; exact .head _) own_id (List.length_eq_zero_iff.mp (by omega))
          intro same
          rw [same, settled.whole.unnamed] at there; cases there
        onward splits_truths_told depth (r := s.tells beside) (State.mk _ globals objects5 world) (by exact enrolled) (by exact split_held) (by exact told) alone cases_ own_id real (by exact truth_held)
        rintro _ _ ⟨more3, rfl, chosen, rfl, chooses⟩
        cases chosen
        · refused_here
        have chooses := chooses rfl
        straight [↓(inverted _).calls]
        have six := five.more (after := State.mk [] globals (objects5 ++ more3) world) more3 rfl rfl
        have word_held := word_held.seen (hides_more more3)
        have truth_held := truth_held.seen (hides_more more3)
        have split_held := split_held.seen (hides_more more3)
        have told : Blocks (hide (s.whole beside).own (objects5 ++ more3)) block facts := told.seen (hides_more more3)
        have record_raw := kept more3 record_raw
        try dsimp only
        generalize objects5 ++ more3 = objects6 at six word_held truth_held split_held told record_raw ⊢
        have old6 := old_fine six.fine
        have first_type : ∀ before < 0, ∀ other, block.families[before]? = some other → other.id ≠ truth := fun _ low => absurd low (Nat.not_lt_zero _)
        onward block_case_told (at_case := 1) (state := State.mk _ globals objects6 world) (by exact old6) (by exact told) (by rw [alone]; rfl) own_id (by rw [cases_]; rfl) first_type real (by exact truth_held)
        rintro yes_ _ ⟨more4, rfl, yes_held⟩
        have seven := six.more (after := State.mk [] globals (objects6 ++ more4) world) more4 rfl rfl
        have word_held := word_held.seen (hides_more more4)
        have truth_held := truth_held.seen (hides_more more4)
        have split_held := split_held.seen (hides_more more4)
        have told : Blocks (hide (s.whole beside).own (objects6 ++ more4)) block facts := told.seen (hides_more more4)
        have record_raw := kept more4 record_raw
        try dsimp only at yes_held ⊢
        generalize objects6 ++ more4 = objects7 at seven word_held truth_held split_held yes_held told record_raw ⊢
        have old7 := old_fine seven.fine
        straight []
        onward block_case_told (at_case := 0) (state := State.mk _ globals objects7 world) (by exact old7) (by exact told) (by rw [alone]; rfl) own_id (by rw [cases_]; rfl) first_type real (by exact truth_held)
        rintro no_ _ ⟨more5, rfl, no_held⟩
        have eight := seven.more (after := State.mk [] globals (objects7 ++ more5) world) more5 rfl rfl
        have word_held := word_held.seen (hides_more more5)
        have truth_held := truth_held.seen (hides_more more5)
        have split_held := split_held.seen (hides_more more5)
        have yes_held := yes_held.seen (hides_more more5)
        have record_raw := kept more5 record_raw
        try dsimp only at no_held ⊢
        generalize objects7 ++ more5 = objects8 at eight word_held truth_held split_held yes_held no_held record_raw ⊢
        straight []
        refine (literals_makes _ _ _ _ _ _ _).mpr ?_
        straight []
        rw [changed_is (kept _ record_raw) _ _ _ rfl]
        obtain ⟨final, nine⟩ := literals_fine (world := world) eight.fine record_raw literals_is known bare type_is rfl (blockless fun _ is => by simp at is) truths (by exact word_held) (by exact truth_held) (by exact yes_held) (by exact no_held) ⟨_, _, by exact split_held, chooses⟩ ⟨_, kind, rfl, two_known⟩
        have ten := eight.then nine
        straight []
        rw [← ends]
        exact ten.left (.any _)
      · straight [part1, literals_is, ↓literals_missing.calls, ↓(inverted _).calls]
        cases absent <;> refused_here
    · straight [part, literals_is, ↓literals_missing.calls, ↓(inverted _).calls]
      cases absent <;> refused_here
  | _ =>
    straight [opaque_raw, part_is opaque_raw, List.lookup, part, literals_is, ↓literals_missing.calls, ↓(inverted _).calls]
    cases absent <;> refused_here
rests_on literals_door
end Language.Kernel
