/- The names of a level's parameters, and each of them looked up in the declaration's. -/
import joined_lists
import searched
import endings
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

list_joined text_list "text"
theorem text_contained {names : List String} {list : Value} (name : String) (state : State) (there : Items state.objects (names.map .text) list) (post : Post) :
    Calls exported (key% "contains (list<text>, text) -> bool") [list, .text name] state post ↔ post (.value (.truth (names.contains name))) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  straight []
  refine (any_text (fun other => decide (other = name)) (by exact there) (fun other _ more now post same => ?_) _).mpr ?_
  · refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    straight [↓(same_texts _ _).calls]
  · straight []
    rw [← Bool.decide_coe (names.any _)]; exact decide_eq_decide.mpr (by simp)
rests_on text_contained

/-- A new list of names. -/
def Names (state : State) (value : Value) (after : State) : Prop := ∃ names : List String, Joined state (names.map .text) value after
theorem unique_names {names : List String} {address : Nat} (state : State) (there : state.objects[address]? = some (.list (names.map .text))) :
    Calls exported (key% "unique (list<text>) -> list<text>") [.object address] state (Right (Names state)) := by
  have walks (value : Value) : Gives exported (key% "walked (list<text>) -> list<text>") [value] value := by word_does []
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(walks _).calls]
  refine (text_list_count _ (by exact kept _ there) _).mpr ?_
  refine ⟨_, rfl, Meets.each (fun _ now => now.read (variable% "held·" ∈ "unique (list<text>) -> list<text>") = some (.object address) ∧ now.read (variable% "out" ∈ "unique (list<text>) -> list<text>") = some (.object state.objects.length) ∧ now.globals = state.globals ∧ now.world = state.world ∧
    ∃ taken : List String, now.objects = state.objects ++ [.list (taken.map .text)]) (names.map Value.text).length rfl ?_ ⟨by reads, by reads, rfl, rfl, [], rfl⟩ ?_⟩
  · rintro done ⟨locals, _, _, _⟩ within ⟨held_is, out_is, rfl, rfl, taken, rfl⟩
    turning [held_is, out_is]
    onward text_list_item _ _ (by exact kept _ there)
    rintro item _ ⟨rfl, among, -⟩
    obtain ⟨name, -, rfl⟩ := List.mem_map.mp among
    have here : (state.objects ++ [Object.list (taken.map .text)])[state.objects.length]? = some (.list (taken.map .text)) := by simp
    turning [held_is, out_is]
    refine (text_contained (names := taken) name _ ⟨_, rfl, by exact here⟩ _).mpr ?_
    turning [↓(inverted _).calls, held_is, out_is]
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    rotate_left 1
    · exact ⟨⟨taken, rfl⟩, rfl⟩
    onward text_list_add _ _ (by exact here)
    rintro _ _ rfl
    turning [read_made, write_made, State.listed]
    exact ⟨⟨held_is, out_is, taken ++ [name], by simp⟩, rfl⟩
  · rintro ⟨locals, _, _, _⟩ ⟨held_is, out_is, rfl, rfl, taken, rfl⟩
    turning [out_is]
    exact ⟨taken, .new _⟩
rests_on unique_names
theorem level_parameters_is (level : Level) : ∀ state, Calls exported (key% "level_parameters (Level) -> list<text>") [level.held] state (Right (Names state)) := by
  have both (left right : Level) (one : ∀ state, Calls exported (key% "level_parameters (Level) -> list<text>") [left.held] state (Right (Names state))) (other : ∀ state, Calls exported (key% "level_parameters (Level) -> list<text>") [right.held] state (Right (Names state)))
      {level : Level} (is : level = .max left right ∨ level = .imax left right) (state : State) : Calls exported (key% "level_parameters (Level) -> list<text>") [level.held] state (Right (Names state)) := by
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    rcases is with rfl | rfl
    all_goals
      straight [Level.held]
      onward one _
      rintro _ _ ⟨names, more, a, rfl, rfl, high, there⟩
      straight []
      onward other _
      rintro _ _ ⟨names', more', b, rfl, rfl, high', there'⟩
      straight []
      onward text_list_joined _ (by exact kept more' there) (by exact there')
      rintro _ _ ⟨more'', c, rfl, rfl, high'', there''⟩
      rw [← List.map_append] at there''
      straight []
      ending unique_names _ (by exact there'')
      rintro _ _ ⟨names'', more3, d, rfl, rfl, high3, there3⟩
      exact ⟨names'', more ++ more' ++ more'' ++ more3, d, by simp, rfl, by simp only [List.length_append] at high3; omega, by simpa using there3⟩
  induction level with
  | zero => intro state; refine Calls.plainly (function := _) (by known) (by rfl) ?_; straight [Level.held]; exact ⟨[], .new _⟩
  | parameter name => intro state; refine Calls.plainly (function := _) (by known) (by rfl) ?_; straight [Level.held]; exact ⟨[name], .new _⟩
  | successor of ih => intro state; refine Calls.plainly (function := _) (by known) (by rfl) ?_; straight [Level.held]; ending ih _; rintro _ _ ⟨names, more, a, rfl, rfl, high, there⟩; exact ⟨names, more, a, rfl, rfl, high, there⟩
  | max left right ih jh => exact both left right ih jh (.inl rfl)
  | imax left right ih jh => exact both left right ih jh (.inr rfl)
rests_on level_parameters_is
end Language.Kernel
