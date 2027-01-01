/- The type an operation on texts is declared of: the checker makes it of the environment's own texts and truths. -/
import texting
import bounds
import slotting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types : List Term} {s : Site}

/-- Such a type is whole. -/
theorem Texts.type_fits (whole : world.Whole) {text truth : Term} (known : world.text = some text) (of : world.Truth truth) (operation : Texts) : Fit world [] 0 (operation.type text truth) := by
  obtain ⟨_, _, _, -, there⟩ := of
  have one := whole.literals _ known
  have two := whole.types _ _ there
  refine ⟨one, one.deeper (by omega), ?_⟩
  cases operation
  · exact one.deeper (by omega)
  · exact two.deeper (by omega)
rests_on Texts.type_fits

theorem row_get (depth : Nat) {seen : List Object} {rows : Value} (h : TextRows seen rows) (operation : String) (state : State) (sees : Sees seen state.objects) :
    Calls (checking depth) (key% "get (map<text, text>, text) -> text?") [rows, .text operation] state (Right fun value after => after = state ∧ (operation ≠ "text.equal" ∧ operation ≠ "text.join" ∧ value = .nothing ∨
      (operation = "text.equal" ∨ operation = "text.join") ∧ value = .text (if operation = "text.join" then "joined(text, text)" else "equal(text, text)"))) := by
  have placed := fun depth locals => row_placed depth h operation (State.mk locals state.globals state.objects state.world) sees
  obtain ⟨map, keys, values, slots, rfl, there, keys_there, values_there, slots_there⟩ := h
  have part := part_is (sees there (by nofun))
  have values_is : ∀ locals post, Calls exported (key% "held_values (map<text, text>) -> list<text>") [.object map] (State.mk locals state.globals state.objects state.world) post ↔ post (.value (.object values)) _ := fun locals post => by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    body_does [part, List.lookup]
  refine Calls.right (function := function% "get (map<text, text>, text) -> text?") (by known) (by known) (by rfl) fun depth _ => ?_
  have values_there := sees values_there (by nofun)
  straight []
  onward placed depth _
  rintro _ _ ⟨rfl, rfl⟩
  by_cases one : operation = "text.equal"
  · subst one
    straight [rowPlace, ↓values_is, ↓(above _ _).calls]
    refine (pick_text _ _ _ ⟨_, rfl, (by exact values_there)⟩ 0 (.text _) (by rfl) _ (by rfl) _).mpr ?_
    straight []
  · by_cases two : operation = "text.join"
    · subst two
      straight [rowPlace, ↓values_is, ↓(above _ _).calls]
      refine (pick_text _ _ _ ⟨_, rfl, (by exact values_there)⟩ 1 (.text _) (by rfl) _ (by rfl) _).mpr ?_
      straight []
    · straight [rowPlace, one, two, ↓(above _ _).calls]
/-- Nothing is taken from what is missing. -/
theorem literals_taken_from_nothing (state : State) : Calls exported (key% "! (Literals?) -> Literals") [.nothing] state (Right fun _ _ => False) := by
  refine Calls.plainly (function := function% "! (Literals?) -> Literals") (by known) (by rfl) ?_
  straight [↓(literals_missing (value := .nothing) (.inl ⟨rfl, rfl⟩)).calls]
  ending raises _ _
  exact fun _ _ bad => bad
/-- The type the checker makes for a row: that of the operation on texts, or none where the row is another. -/
theorem text_row_comes (depth : Nat) (operation : String) {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared) :
    Calls (checking depth) (key% "text_row (Environment, text) -> Term?") [s.environment, .text operation] state (Comes world types s state fun _ objects value =>
      operation ≠ "text.equal" ∧ operation ≠ "text.join" ∧ value = .nothing ∨
      ∃ of text truth address, value = .object address ∧ (operation = "text.join" ∧ of = .joined ∨ operation = "text.equal" ∧ of = .equal) ∧ world.text = some text ∧ world.Truth truth ∧ Held objects (Texts.type of text truth) value) := by
  obtain ⟨rows, shared_is, rows_there⟩ := h.rows
  obtain ⟨address, words, log, items, environment_is, environment, -, -, -, ⟨literals, numbers, quotients, literals_is, -, -, speaks, -, -⟩, -⟩ := h.tells
  have part := part_is (environment _ h.shows)
  have joining : Gives exported (key% "TEXT_JOINING () -> text") [] (.text "joined(text, text)") := by word_does []
  have kept_ (value : Value) : Gives exported (key% "in_place (Literals) -> Literals") [value] value := by word_does []
  have whole_is (address : Nat) : Gives exported (key% "! (Literals?) -> Literals") [.object address] (.object address) := by word_does [↓(literals_missing (.inr ⟨⟨address, rfl⟩, rfl⟩)).calls]
  refine Calls.right (function := function% "text_row (Environment, text) -> Term?") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [shares, shared_is]
  onward row_get depth rows_there operation (State.mk _ _ _ _) (by exact hide_sees)
  rintro _ _ ⟨rfl, ⟨a, b, rfl⟩ | ⟨is, rfl⟩⟩
  · straight [↓none_there.calls]
    exact ⟨types, _, ⟨shares.symm, rfl⟩, .here h, a, b⟩
  rcases speaks with ⟨rfl, -⟩ | ⟨record, x, y, _, _, _, b, _, _, t, rfl, there, hx, -, -, known, -, hy, of, -⟩
  · rcases is with rfl | rfl <;> straight [environment_is, ↓(name_there _).calls, optional_text, part, literals_is]
    all_goals
      onward literals_taken_from_nothing _
      rintro _ _ bad
      exact bad.elim
  have part' := part_is (hide_sees there (by nofun))
  have made {domain body : Term} {x y : Value} (binder : String) {types' : List Term} {locals : List (String × Value)} {globals} {objects : List Object} (since : Since world types s state.objects types' objects) (hx : Held (s.seen objects) domain x) (hy : Held (s.seen objects) body y) :
      Calls exported (key% "pi (text, Term, Term) -> Term") [.text binder, x, y] (State.mk locals globals objects state.world) (Comes world types' s (State.mk locals globals objects state.world) fun _ => (Held · (.pi domain body))) :=
    (since.stands.makes (pi_made binder _ (by exact hx) (by exact hy)) fun sees held => held.seen sees)
  rcases is with rfl | rfl <;>
  straight [environment_is, ↓(name_there _).calls, optional_text, part, literals_is, ↓(whole_is _).calls, ↓(kept_ _).calls, part', ↓joining.calls, ↓(same_texts _ _).calls]
  all_goals
    first
      | onward made "b" (.here h) hx hy
      | onward made "b" (.here h) hx hx
    rintro inner _ ⟨types1, objects1, rfl, since1, inner_held⟩
    straight []
    onward made "a" since1 (hx.seen since1.sees) inner_held
    rintro outer _ ⟨types2, objects2, rfl, since2, held⟩
    straight []
    obtain ⟨address', rfl⟩ := held.address
  · exact ⟨types2, _, ⟨shares.symm, rfl⟩, since1.then since2, ⟨address', rfl⟩, b, known, t, of, held⟩
  · exact ⟨types2, _, ⟨shares.symm, rfl⟩, since1.then since2, ⟨address', rfl⟩, b, known, t, of, held⟩
rests_on text_row_comes
end Language.Kernel
