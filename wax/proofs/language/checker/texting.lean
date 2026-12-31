/- The operations on two texts, by the table of their rows. -/
import making
import leveled
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types : List Term} {s : Site}

/-! ### The table -/

/-- Where an operation's row is, counted from 1, or 0. -/
def rowPlace (operation : String) : Nat := if operation = "text.equal" then 1 else if operation = "text.join" then 2 else 0
theorem row_placed (depth : Nat) {seen : List Object} {rows : Value} (h : TextRows seen rows) (operation : String) (state : State) (sees : Sees seen state.objects) :
    Calls (checking depth) (key% "key_place (map<text, text>, text) -> int") [rows, .text operation] state (Right fun value after => after = state ∧ value = .int (rowPlace operation)) := by
  obtain ⟨map, keys, values, slots, rfl, there, keys_there, -, slots_there⟩ := h
  have part := part_is (sees there (by nofun))
  have counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) (sees slots_there (by nofun)) post
  have keys_is : ∀ locals post, Calls exported (key% "held_keys (map<text, text>) -> list<text>") [.object map] (State.mk locals state.globals state.objects state.world) post ↔ post (.value (.object keys)) _ := fun locals post => by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    body_does [part, List.lookup]
  have slots_is : ∀ locals post, Calls exported (key% "held_slots (map<text, text>) -> list<int>") [.object map] (State.mk locals state.globals state.objects state.world) post ↔ post (.value (.object slots)) _ := fun locals post => by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    body_does [part, List.lookup]
  have empty_is : ∀ locals post, Calls exported (key% "empty (list<int>) -> bool") [.object slots] (State.mk locals state.globals state.objects state.world) post ↔ post (.value (.truth true)) _ := fun locals post => by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    body_does [↓counts, ↓(same_ints _ _).calls]
  refine Calls.right (function := function% "key_place (map<text, text>, text) -> int") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [↓keys_is, ↓slots_is, ↓empty_is]
  refine (text_placed (names := ["text.equal", "text.join"]) (state := State.mk _ _ _ _) operation ⟨_, rfl, (by exact sees keys_there (by nofun))⟩ _).mpr ?_
  simp only [Post.onValue, List.mem_cons, List.idxOf_cons, List.not_mem_nil, rowPlace]
  by_cases one : operation = "text.equal"
  · subst one; straight []
  · by_cases two : operation = "text.join"
    · subst two; straight []
    · straight [one, two]
/-! ### Texts folded -/

theorem quoted_made (value : String) (state : State) : Makes (key% "quoted (text) -> Term") [.text value] state (.quoted value) := by
  have tag : Gives exported (key% "QUOTED_HASH () -> int") [] (.int 21) := by word_does []
  have size : Gives exported (key% "NAME_HASHES () -> int") [] (.int 16777216) := by word_does []
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does [↓tag.calls, ↓size.calls, ↓(mixes _ _).calls, ↓(text_hashed _).calls]
  makes made (.quoted value) rfl rfl rfl rfl
theorem quoted_comes (value : String) {state : State} (h : Stands world types s state.objects) :
    Calls exported (key% "quoted (text) -> Term") [.text value] state (Comes world types s state fun _ => (Held · (.quoted value))) :=
  h.makes (quoted_made value _) fun sees held => held.seen sees
optional_words literals "Literals"
theorem truth_is (holds : Bool) (state : State) (h : Stands world types s state.objects) :
    Calls exported (key% "truth (Checker, bool) -> Term?") [.object s.checker, .truth holds] state (Right fun value after => after = state ∧ (value = .nothing ∨ ∃ yes no, world.truths = some (yes, no) ∧ Held (s.seen state.objects) (if holds then yes else no) value)) := by
  obtain ⟨steps, budget, depth_, fields⟩ := h.reads
  obtain ⟨address, words, log, items, environment_is, environment, -, -, -, ⟨literals, numbers, quotients, literals_is, -, -, speaks, -, -⟩, -⟩ := h.tells
  have part := part_is (environment _ h.shows)
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  rcases speaks with ⟨rfl, -⟩ | ⟨record, text, truth, _, yes, no, b, y, n, _, rfl, there, -, hy, hn, -, known, -⟩
  · straight [fields, Site.fields, List.lookup, environment_is, part, literals_is, ↓literals_absent.calls]
  have part' := part_is (hide_sees there (by nofun))
  cases holds <;> straight [fields, Site.fields, List.lookup, environment_is, part, literals_is, ↓(literals_there _).calls, part'] <;> first | exact .inr ⟨y, ⟨n, known⟩, hy⟩ | exact .inr ⟨n, ⟨y, known⟩, hn⟩ | (right; simp [known]; exact ⟨y, n, ⟨rfl, rfl⟩, hn⟩)
/-- What two texts put to an operation give. -/
def folded (operation one other : String) (yes no : Term) : Term := if operation = "text.join" then .quoted (one ++ other) else if one = other then yes else no
theorem row_has (depth : Nat) {seen : List Object} {rows : Value} (h : TextRows seen rows) (operation : String) (state : State) (sees : Sees seen state.objects) :
    Calls (checking depth) (key% "has (map<text, text>, text) -> bool") [rows, .text operation] state (Right fun value after => after = state ∧ value = .truth (decide (rowPlace operation > 0))) := by
  refine Calls.right (function := function% "has (map<text, text>, text) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward row_placed depth h operation (State.mk _ _ _ _) (by exact sees)
  rintro _ _ ⟨rfl, rfl⟩
  straight [↓(above _ _).calls]
theorem row_there (depth : Nat) {seen : List Object} {rows : Value} (h : TextRows seen rows) {operation : String} (is : operation = "text.equal" ∨ operation = "text.join") (state : State) (sees : Sees seen state.objects) :
    Calls (checking depth) (key% "# (map<text, text>, text) -> text") [rows, .text operation] state (Right fun value after => after = state ∧ value = .text (if operation = "text.join" then "joined(text, text)" else "equal(text, text)")) := by
  have placed := fun depth locals => row_placed depth h operation (State.mk locals state.globals state.objects state.world) sees
  obtain ⟨map, keys, values, slots, rfl, there, keys_there, values_there, slots_there⟩ := h
  have part := part_is (sees there (by nofun))
  have values_is : ∀ locals post, Calls exported (key% "held_values (map<text, text>) -> list<text>") [.object map] (State.mk locals state.globals state.objects state.world) post ↔ post (.value (.object values)) _ := fun locals post => by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    body_does [part, List.lookup]
  refine Calls.right (function := function% "# (map<text, text>, text) -> text") (by known) (by known) (by rfl) fun depth _ => ?_
  have values_there := sees values_there (by nofun)
  straight []
  onward placed depth _
  rintro _ _ ⟨rfl, rfl⟩
  rcases is with rfl | rfl
  · straight [rowPlace, ↓values_is, ↓(same_ints _ _).calls]
    refine (pick_text _ _ _ ⟨_, rfl, (by exact values_there)⟩ 0 (.text _) (by rfl) _ (by rfl) _).mpr ?_
    straight []
  · straight [rowPlace, ↓values_is, ↓(same_ints _ _).calls]
    refine (pick_text _ _ _ ⟨_, rfl, (by exact values_there)⟩ 1 (.text _) (by rfl) _ (by rfl) _).mpr ?_
    straight []
theorem texts_joined (a b : String) : Gives exported (key% "+ (text, text) -> text") [.text a, .text b] (.text (a ++ b)) := by word_does []
theorem texts_folded_comes (depth : Nat) {operation : String} (is : operation = "text.equal" ∨ operation = "text.join") {one other : Term} {x y : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared)
    (hx : Held (s.seen state.objects) one x) (hy : Held (s.seen state.objects) other y) :
    Calls (checking depth) (key% "texts_folded (Checker, text, Term, Term) -> Term?") [.object s.checker, .text operation, x, y] state (Comes world types s state fun _ objects value => value = .nothing ∨
      ∃ a b yes no, one = .quoted a ∧ other = .quoted b ∧ (operation = "text.equal" → world.truths = some (yes, no)) ∧ Held objects (folded operation a b yes no) value) := by
  obtain ⟨rows, shared_is, rows_there⟩ := h.rows
  refine Calls.right (function := function% "texts_folded (Checker, text, Term, Term) -> Term?") (by known) (by known) (by rfl) fun depth _ => ?_
  obtain ⟨shape, shaped, reads⟩ := hx.sight hide_sees
  obtain ⟨shape', shaped', reads'⟩ := hy.sight hide_sees
  have looks := fun locals globals => row_there depth rows_there is (State.mk locals globals state.objects state.world) (by exact hide_sees)
  have joining : Gives exported (key% "TEXT_JOINING () -> text") [] (.text "joined(text, text)") := by word_does []
  have none : Since world types s state.objects types state.objects := .here h
  cases one
  case quoted a =>
    simp only [Shaped] at shaped; subst shaped
    cases other
    case quoted b =>
      simp only [Shaped] at shaped'; subst shaped'
      straight [reads, reads', shares, shared_is]
      onward looks _ _
      rintro _ _ ⟨rfl, rfl⟩
      straight [↓joining.calls, ↓(same_texts _ _).calls, ↓(texts_joined _ _).calls]
      rcases is with rfl | rfl
      · refine ⟨fun bad => by simp at bad, fun _ => ?_⟩
        refine (truth_is _ (State.mk _ _ _ _) (by exact h)).ends_so ?_
        rintro value _ ⟨rfl, found⟩
        refine ⟨types, _, by rw [shares], none, found.imp _root_.id fun ⟨yes, no, known, held⟩ => ⟨a, b, yes, no, rfl, rfl, fun _ => known, ?_⟩⟩
        simpa [folded] using held
      · refine ⟨fun _ => ?_, fun bad => (bad rfl).elim⟩
        refine (quoted_comes _ (state := State.mk _ _ _ _) (by exact h)).ends_so ?_
        rintro value _ ⟨types1, objects1, rfl, since1, held⟩
        exact ⟨types1, _, by rw [shares], since1, .inr ⟨a, b, .free 0, .free 0, rfl, rfl, by nofun, held⟩⟩
    all_goals
      simp only [Shaped] at shaped'
      first
        | subst shaped'
        | obtain ⟨_, _, rfl, _⟩ := shaped'
        | obtain ⟨_, _, _, rfl, _⟩ := shaped'
        | obtain ⟨_, _, _, _, rfl, _⟩ := shaped'
      straight [reads, reads']
      exact ⟨types, none⟩
  all_goals
    simp only [Shaped] at shaped
    first
      | subst shaped
      | obtain ⟨_, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
    straight [reads]
    exact ⟨types, none⟩
rests_on texts_folded_comes

/-! ### The step -/

theorem Kinded.rows {objects : List Object} {value : Value} {kind : Kind} {operation : String} (h : Kinded objects value kind) (is : value = .case (case% "Row") [.text operation]) :
    (operation ≠ "text.equal" ∧ operation ≠ "text.join") ∨ (operation = "text.join" ∧ kind = .texts .joined) ∨ (operation = "text.equal" ∧ kind = .texts .equal) := by
  cases h <;> simp at is <;> subst is
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr ⟨rfl, rfl⟩)
  · rename_i a b; exact .inl ⟨b, a⟩

theorem row_comes (depth : Nat) (whole : world.Whole) (less : Below world depth) {id : Int} {names : List String} {type : Term} {kind : Kind} {levels : List Level} {given : List Term} {operation : String} {x : Value} {state : State}
    (known : world.declared id = some ⟨names, type, kind⟩) (kinded : Kinded (s.seen state.objects) (.case (case% "Row") [.text operation]) kind)
    (h : Stands world types s state.objects) (shares : state.globals = s.shared) (hg : AllHeld (s.seen state.objects) given x) (fits : ∀ value ∈ given, Fit world types 0 value) :
    Calls (checking depth) (key% "row_step (Checker, text, list<Term>) -> Term?") [.object s.checker, .text operation, x] state (Comes world types s state (Perhaps (Result world ((Term.constant id levels).applied given)))) := by
  obtain ⟨rows, shared_is, rows_there⟩ := h.rows
  refine Calls.right (function := function% "row_step (Checker, text, list<Term>) -> Term?") (by known) (by known) (by rfl) fun depth _ => ?_
  have counts := fun locals globals post => hg.counts (State.mk locals globals state.objects state.world) hide_sees post
  have has := fun locals globals => row_has depth rows_there operation (State.mk locals globals state.objects state.world) (by exact hide_sees)
  have none : Since world types s state.objects types state.objects := .here h
  have kinds : (operation ≠ "text.equal" ∧ operation ≠ "text.join") ∨ ((operation = "text.equal" ∨ operation = "text.join") ∧ ∀ hypotheses a b yes no, (operation = "text.equal" → world.truths = some (yes, no)) →
      Becomes world hypotheses ((Term.constant id levels).applied [.quoted a, .quoted b]) (folded operation a b yes no)) := by
    rcases kinded.rows rfl with no | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl no
    · exact .inr ⟨.inr rfl, fun _ _ _ _ _ _ => .joined known⟩
    · exact .inr ⟨.inl rfl, fun _ _ _ _ _ truths => .compared known (truths rfl)⟩
  by_cases two : given.length = 2
  case neg =>
    have two : ¬ (given.length : Int) = 2 := by omega
    straight [shares, shared_is, ↓counts, two, ↓(differ _ _).calls, ↓(inverted _).calls]
    exact ⟨types, none, .inl rfl⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b, given = [a, b] := by
    match given, two with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  rcases kinds with ⟨no, no'⟩ | ⟨is, gives⟩
  · straight [shares, shared_is, ↓counts, List.length_cons, List.length_nil, ↓(differ _ _).calls]
    onward has _ _
    rintro _ _ ⟨rfl, rfl⟩
    straight [rowPlace, no, no', ↓(inverted _).calls]
    exact ⟨types, _, ⟨shares.symm, rfl⟩, none, .inl rfl⟩
  have there : rowPlace operation > 0 := by rcases is with rfl | rfl <;> simp [rowPlace]
  straight [shares, shared_is, ↓counts, List.length_cons, List.length_nil, ↓(differ _ _).calls]
  onward has _ _
  rintro _ _ ⟨rfl, rfl⟩
  straight [there, ↓(inverted _).calls]
  onward hg.item 1 (by omega) (State.mk _ _ _ _) (by exact hide_sees)
  rintro x1 _ ⟨rfl, one, is_one, h1⟩
  cases is_one
  straight []
  onward (less depth (by omega)).computed (by exact h) (by rfl) h1 (fits _ (by simp))
  rintro y1 _ ⟨types1, objects1, rfl, since1, a', ha, a_is⟩
  straight []
  onward (hg.seen since1.sees).item 2 (by omega) (State.mk _ _ _ _) (by exact hide_sees)
  rintro x2 _ ⟨rfl, other, is_other, h2⟩
  cases is_other
  straight []
  onward (less depth (by omega)).computed (by exact since1.stands) (by rfl) h2 (since1.fits (fits _ (by simp)))
  rintro y2 _ ⟨types2, objects2, rfl, since2, b', hb, b_is⟩
  straight []
  onward (texts_folded_comes depth is (state := State.mk _ _ _ _) (by exact since2.stands) (by rfl) (ha.seen since2.sees) hb)
  rintro value _ ⟨types3, objects3, rfl, since3, rfl | ⟨a, b, yes, no, rfl, rfl, truths, held⟩⟩ <;> straight []
  · exact ⟨types3, _, ⟨shares.symm, rfl⟩, (since1.then since2).then since3, .inl rfl⟩
  refine ⟨types3, _, ⟨shares.symm, rfl⟩, (since1.then since2).then since3, .inr ⟨held.address, _, held, ?_⟩⟩
  have a_is := (a_is.since since2).since since3
  have b_is := b_is.since since3
  refine ⟨.past (fun _ at_ => by simp [Term.applied, Term.frees] at at_) (.apply (.apply (.here _) a_is.1) b_is.1) (gives _ a b yes no truths), ?_, .bare ?_, fun idle => (idle : False).elim⟩ <;> unfold folded
  · split
    · trivial
    · have good := whole.truths yes no (truths (is.resolve_right (by assumption)))
      split
      · exact good.1.anywhere _
      · exact good.2.anywhere _
  · split
    · rfl
    · have good := whole.truths yes no (truths (is.resolve_right (by assumption)))
      split
      · exact good.1.names_none
      · exact good.2.names_none
rests_on row_comes
rests_on row_there
rests_on truth_is
rests_on quoted_comes
rests_on row_placed
end Language.Kernel
