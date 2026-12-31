/- What is true and false let in: `logic_declared`, run from an environment that stands, leaves one that stands. Its first lines do as their types say;
   the last two put the two names in core's scope, each for the id the logic gave it. -/
import ints_run
import texting
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
local notation "G" => environment_ground
variable {s : Setting} {beside : List (Nat × Object)} {globals : List (String × Value)} {objects : List Object} {world : Host.World}

/-- A short name is no recursor's. -/
theorem short_promisable {name : String} (short : name.length < 9) (apart : name ∉ Quotients.names) : Promisable name :=
  ⟨fun type is => by have := congrArg String.length is; rw [String.length_append, show ".recursor".length = 9 by decide] at this; omega, apart⟩
/-- The id of a name, 0 where nothing has it: the name fits it. -/
theorem place_told {world : World} {r : Roll} (depth : Nat) (name : String) (state : State) (h : Enrolled world r state.objects) :
    Calls (checking depth) (key% "place (Environment, text) -> int") [.object r.record, .text name] state (Right fun value after => after = state ∧ ∃ n : Int, value = .int n ∧ r.Fits world name n) := by
  refine Calls.right (function := function% "place (Environment, text) -> int") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward named_told depth name _ (by exact h)
  rintro _ _ ⟨rfl, called, rfl | ⟨n, rfl⟩⟩
  · straight [↓id_absent.calls]
    exact .inl rfl
  · straight [↓(id_there _).calls]
    exact h.fitting called
rests_on place_told

/-- The mark before the logic's own names. -/
theorem logic_mark : Gives exported (key% "LOGIC_MARK () -> text") [] (.text "·") := by word_does []
/-- The two names of the logic, asked the first time or again. -/
theorem false_asked (state : State) : Calls exported (key% "FALSE () -> text") [] state (Right fun _ _ => True) := by
  obtain ⟨locals, globals, objects, world⟩ := state
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  cases is : globals.lookup (shared% "FALSE () -> text" ∈ "FALSE () -> text") <;> straight [is, ↓logic_mark.calls, ↓(said_text _).calls, ↓(texts_joined _ _).calls]
theorem true_asked (state : State) : Calls exported (key% "TRUE () -> text") [] state (Right fun _ _ => True) := by
  obtain ⟨locals, globals, objects, world⟩ := state
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  cases is : globals.lookup (shared% "TRUE () -> text" ∈ "TRUE () -> text") <;> straight [is, ↓logic_mark.calls, ↓(said_text _).calls, ↓(texts_joined _ _).calls]

/-- An id put in core's scope under a name it fits. -/
theorem core_named (depth : Nat) {n : Int} {name : String} {state : State} (fine : Fine G s beside state.globals state.objects) (fit : (s.tells beside).Fits s.world name n) :
    Calls (checking depth) (key% "set (int, map<text, int>, text) -> ø") [.int n, .object s.r.core.1, .text name] state (Right fun _ after => Onward G s s beside state.objects after) := by
  have good := good_upright (world := state.world) fine.good
  refine Calls.rightly (name_put (r := s.tells beside) depth (m := s.r.core) .core (.inr ⟨rfl, rfl⟩) n name state fit good.enrolled) fun _ after goes => ?_
  obtain ⟨grows, sees, fine'⟩ := onward_good (larger := s.world) fine .same rfl (good.after good.settled good.counted ⟨goes.globals, goes.output, goes.sees, goes.enrolled⟩) goes
  exact ⟨grows, .here, sees, fine'⟩
rests_on core_named

macro "logic% " name:str : term => `(variable% $name ∈ "logic_declared (Environment) -> ø")
theorem logic_lines_plain : ∀ one ∈ logic_lines_variables, ∃ of, one.2 = .plain of := by
  unfold logic_lines_variables; simp
set_option hygiene false in
/-- One such line: the name asked, its place looked up, and that put in core's scope under the plain name. -/
local macro "one_named " asked:ident name:str : tactic => `(tactic| (
  onward Calls.typed (gives := .plain .text) (by constructor) (by exact three.fine) .nil ($asked (State.mk _ _ _ _))
  rintro _ ⟨_, globals1, objects1, world1⟩ ⟨-, same, left⟩
  cases same
  obtain ⟨s1, one, is⟩ := Onward.of_left left
  obtain ⟨said, rfl⟩ := text_of is
  have three := three.then one
  have record_is : s1.r.record = s.r.record := by obtain ⟨_, _, is⟩ := three.grows.toFollows.roll; rw [is]
  have good := good_upright (world := world1) three.fine.good
  obtain ⟨fields, there, says⟩ := good.enrolled.facts .record
  turning [e_is]
  rw [← record_is]
  onward (place_told (r := s1.tells beside) depth said (State.mk _ _ _ _) (by exact good.enrolled)).keeps
  rintro _ _ ⟨⟨rfl, n, rfl, fit⟩, -⟩
  have core_is : ∀ locals, (State.mk locals globals1 objects1 world1).part "core" (.object s1.r.record) = some (.object s1.r.core.1) := fun _ => (part_is there _ _ rfl).trans says.core
  turning [e_is, ← record_is, core_is]
  onward (core_named depth (name := $name) (state := State.mk _ _ _ _) (by exact three.fine) (fit.imp id fun ⟨known, _⟩ => ⟨known, fun _ => short_promisable (by decide) (by decide)⟩)).keeps
  rintro _ ⟨_, globals2, objects2, world2⟩ ⟨next, same⟩
  cases same
  have three := three.then next))
/-- `True` and `False` put in core's scope. -/
theorem truths_named (depth : Nat) {locals : List (String × Value)} (fine : Fine G s beside globals objects) (e_is : (State.mk locals globals objects world).read (logic% "e") = some (.object s.r.record)) (post : Post) (easy : post.easy) :
    doesAll (checking depth) (forms% 7, 200 from "logic_declared (Environment) -> ø") (State.mk locals globals objects world) (fun _ after => after.locals = locals ∧ ∃ last, Onward G s last beside objects after) post := by
  have e_is : ∀ globals objects world, (State.mk locals globals objects world).read (logic% "e") = some (.object s.r.record) := fun _ _ _ => e_is
  have three := Onward.first (now := State.mk locals globals objects world) fine
  turning [e_is]
  one_named false_asked "False"
  turning [e_is]
  one_named true_asked "True"
  turning []
  exact ⟨_, three⟩
rests_on truths_named
/-- The whole of it. -/
theorem logic_declared_goes (depth : Nat) {state : State} (fine : Fine G s beside state.globals state.objects) :
    Calls (checking depth) (key% "logic_declared (Environment) -> ø") [.object s.r.record] state (Right fun _ after => ∃ last, Onward G s last beside state.objects after) := by
  refine Calls.stretched (function := function% "logic_declared (Environment) -> ø") (first := forms% 0, 0 from "logic_declared (Environment) -> ø") (more := forms% 0, 200 from "logic_declared (Environment) -> ø") (by decide) (by known) rfl rfl fun depth _ => ?_
  simp only [doesAll]
  refine MeetsAll.append (some_ := forms% 0, 7 from "logic_declared (Environment) -> ø") (more := forms% 7, 200 from "logic_declared (Environment) -> ø") ?_
  refine MeetsAll.weaken (stretch_goes logic_lines_typed1 logic_lines_once logic_lines_plain (R := fun after => ∃ last, Onward G s last beside state.objects after) (inside_of (by exact fine) logic_lines_once ?_) fun last after goes => ⟨last, goes.on _⟩) ?_
  · dsimp only
    simp only [List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons]
    exact ⟨⟨_, by unfold logic_lines_variables; among_them, .atom .environment⟩, by simp⟩
  rintro _ mid ⟨between, goes, inside, still⟩
  have record_is : between.r.record = s.r.record := by obtain ⟨_, _, is⟩ := goes.grows.toFollows.roll; rw [is]
  refine MeetsAll.weaken (doesAll_meets _ (truths_named depth (locals := mid.locals) (globals := mid.globals) (objects := mid.objects) (world := mid.world) goes.fine ((still _ (by decide)).trans (by rw [record_is]; rfl)) _ (Ending.easy _ _))) ?_
  rintro _ after ⟨_, last, puts⟩ _
  exact ⟨last, (goes.then puts).on _⟩
rests_on logic_declared_goes
end Language.Kernel
