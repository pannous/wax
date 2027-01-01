/- The names of a level's parameters, and each of them looked up in the declaration's. -/
import rules
import joined_lists
import searched
import endings
import once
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

/-- A new list of names, all of these among them. -/
def Names (all : List String) (state : State) (value : Value) (after : State) : Prop := ∃ names : List String, Joined state (names.map .text) value after ∧ ∀ name ∈ all, name ∈ names
map_words known bool_list "text" "bool"
once_words known "text"
theorem unique_names (depth : Nat) {names : List String} {address : Nat} (state : State) (there : state.objects[address]? = some (.list (names.map .text))) :
    Calls (checking depth) (key% "unique (list<text>) -> list<text>") [.object address] state (Right (Names names state)) :=
  (text_once depth state there).rightly fun _ _ ⟨keys, joined, same⟩ => ⟨keys, joined, fun name => (same name).mpr⟩
rests_on unique_names
theorem level_parameters_is (level : Level) : ∀ (depth : Nat) state, Calls (checking depth) (key% "level_parameters (Level) -> list<text>") [level.held] state (Right (Names level.parameters state)) := by
  have both (left right : Level) (one : ∀ (depth : Nat) state, Calls (checking depth) (key% "level_parameters (Level) -> list<text>") [left.held] state (Right (Names left.parameters state))) (other : ∀ (depth : Nat) state, Calls (checking depth) (key% "level_parameters (Level) -> list<text>") [right.held] state (Right (Names right.parameters state)))
      {level : Level} (is : level = .max left right ∨ level = .imax left right) (depth : Nat) (state : State) : Calls (checking depth) (key% "level_parameters (Level) -> list<text>") [level.held] state (Right (Names level.parameters state)) := by
    refine Calls.right (function := function% "level_parameters (Level) -> list<text>") (by known) (by known) (by rfl) fun depth _ => ?_
    rcases is with rfl | rfl
    all_goals
      straight [Level.held]
      onward one _ _
      rintro _ _ ⟨names, ⟨more, a, rfl, rfl, high, there⟩, covers⟩
      straight []
      onward other _ _
      rintro _ _ ⟨names', ⟨more', b, rfl, rfl, high', there'⟩, covers'⟩
      straight []
      onward text_list_joined _ (by exact kept more' there) (by exact there')
      rintro _ _ ⟨more'', c, rfl, rfl, high'', there''⟩
      rw [← List.map_append] at there''
      straight []
      ending unique_names _ _ (by exact there'')
      rintro _ _ ⟨names'', ⟨more3, d, rfl, rfl, high3, there3⟩, covers''⟩
      exact ⟨names'', ⟨more ++ more' ++ more'' ++ more3, d, by simp, rfl, by simp only [List.length_append] at high3; omega, by simpa using there3⟩,
        fun name among => covers'' name (List.mem_append.mpr ((List.mem_append.mp among).imp (covers name) (covers' name)))⟩
  induction level with
  | zero => intro depth state; refine Calls.right (function := function% "level_parameters (Level) -> list<text>") (by known) (by known) (by rfl) fun depth _ => ?_; straight [Level.held]; exact ⟨[], .new _, by simp [Level.parameters]⟩
  | parameter name => intro depth state; refine Calls.right (function := function% "level_parameters (Level) -> list<text>") (by known) (by known) (by rfl) fun depth _ => ?_; straight [Level.held]; exact ⟨[name], .new _, by simp [Level.parameters]⟩
  | successor of ih => intro depth state; refine Calls.right (function := function% "level_parameters (Level) -> list<text>") (by known) (by known) (by rfl) fun depth _ => ?_; straight [Level.held]; ending ih _ _; rintro _ _ ⟨names, ⟨more, a, rfl, rfl, high, there⟩, covers⟩; exact ⟨names, ⟨more, a, rfl, rfl, high, there⟩, covers⟩
  | max left right ih jh => exact both left right ih jh (.inl rfl)
  | imax left right ih jh => exact both left right ih jh (.inr rfl)
rests_on level_parameters_is
end Language.Kernel
