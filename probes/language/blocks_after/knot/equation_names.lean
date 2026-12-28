/- The names an equation's declarations get: texts, one for each place. -/
import names_meant
import enlarged
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem fixing_name_is (name : String) (n : Int) (state : State) : Calls exported (key% "fixing_name (text, int) -> text") [.text name, .int n] state (Right fun value after => after = state ∧ ∃ text, value = .text text) := by
  obtain ⟨word, fixed⟩ : ∃ word, Gives exported (key% "FIXED () -> text") [] (.text word) := ⟨" fixed ", by word_does []⟩
  have same (one : String) : Gives exported (key% "text (text) -> text") [.text one] (.text one) := by word_does []
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓fixed.calls, ↓(same _).calls, ↓(texts_joined _ _).calls]
  onward text_of_int n _
  rintro _ _ ⟨rfl, digits, rfl⟩
  straight [↓(texts_joined _ _).calls]
/-- The places from 1 to the last, in a list. -/
theorem places_counted (count range : Nat) (state : State) (there : Ranges state.objects range 1 count) : Calls exported (key% "list (Range) -> list<int>") [.object range] state
    (Right fun value after => ∃ (more : List Object) (list : Nat), after = { state with objects := state.objects ++ more } ∧ value = .object list ∧ after.objects[list]? = some (.list (ints 1 count))) := by
  refine Calls.new (range_list 1 count count (by omega) state range there) ?_
  rintro _ more ⟨list, rfl, listed⟩
  exact ⟨more, list, rfl, rfl, listed⟩
/-- A text for each place. -/
theorem equation_names (name : String) {count list : Nat} (state : State) {own : Nat → Bool} (old : Old own state.objects) (listed : state.objects[list]? = some (.list (ints 1 count))) :
    Calls exported (key% "map (list<int>, (int) -> text) -> list<text>") [.object list, .function (key% "λ (fn λ<text>, int) -> text" ∈ "shortcut_fixed (Building, Shortcut, text, list<text>) -> ø") [(variable% "function" ∈ "shortcut_fixed (Building, Shortcut, text, list<text>) -> ø", .text name)]] state
      (Right fun value after => ∃ (more : List Object) (texts : List String), after = { state with objects := state.objects ++ more } ∧ texts.length = count ∧ Items (hide own after.objects) (texts.map .text) value) := by
  refine Calls.rightly (texts_of_places (own := own) (state := state) old (fun _ _ value => ∃ text, value = .text text) (fun _ is => is) (by exact listed) ?_) ?_
  · intro place item is now own' globals world old' _
    obtain ⟨n, rfl⟩ : ∃ n : Int, item = .int n := by
      have among := List.mem_of_getElem? is
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp among; exact ⟨_, rfl⟩
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    ending fixing_name_is name n _
    rintro _ _ ⟨rfl, text, rfl⟩
    exact ⟨[], by simp, text, rfl⟩
  · rintro _ _ ⟨more2, rfl, out, results, rfl, there', long, each⟩
    obtain ⟨texts, rfl⟩ : ∃ texts : List String, results = texts.map .text := by
      clear there' long
      induction results with
      | nil => exact ⟨[], rfl⟩
      | cons one results ih =>
        obtain ⟨text, rfl⟩ := each 0 _ rfl
        obtain ⟨texts, rfl⟩ := ih fun place result is => each (place + 1) result (by simpa using is)
        exact ⟨text :: texts, rfl⟩
    exact ⟨more2, texts, rfl, by simpa [ints] using long, out, rfl, there'⟩
rests_on equation_names
end Language.Kernel
