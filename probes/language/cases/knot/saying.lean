/- What `bytes_written` does, whatever the host answers: the bytes are passed on in as many writes as the host takes them in, or the program ends after the first of them. -/
import printing
namespace Language.Kernel
open Language.Forms Language.Host
set_option maxRecDepth 100000
variable {kept : List Int}
theorem on_on {state : State} {one other : World} : (state.on one).on other = state.on other := rfl
theorem bytes_said {place count file : Nat} (state : State) (cells : 16 ≤ place) (inside : place + count ≤ state.world.memory.length) (few : place + count < 2 ^ 31) (little : file < 2 ^ 32) :
    Calls (onMachine kept) (key% "bytes_written (int, int, int) -> ø") [.int place, .int count, .int file] state (Told (UInt32.ofNat file) (state.world.part place count) state) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  machine_does []
  refine Meets.rounds (fun rest now => ∃ done events, rest + done = count ∧ now.read (variable% "done" ∈ "bytes_written (int, int, int) -> ø") = some (.int done) ∧ now.read (variable% "at" ∈ "bytes_written (int, int, int) -> ø") = some (.int place) ∧
    now.read (variable% "count" ∈ "bytes_written (int, int, int) -> ø") = some (.int count) ∧ now.read (variable% "file" ∈ "bytes_written (int, int, int) -> ø") = some (.int file) ∧ now.globals = state.globals ∧ now.objects = state.objects ∧
    now.world.memory.length = state.world.memory.length ∧ (∀ from_ length, 16 ≤ from_ → now.world.part from_ length = state.world.part from_ length) ∧
    now.world.seen = state.world.seen ++ events ∧ Passed (UInt32.ofNat file) (state.world.part place done) events) ?_ count _ ?_
  · rintro rest now ⟨done, events, whole, done_is, at_, count_is, file_is, globals, objects, length, parts, seen, passed⟩ next ended goes stops
    have to := machine_sum (kept := kept) (a := place) (b := done) small
    have left := machine_difference (kept := kept) (a := count) (b := done) small
    round_there [done_is, at_, count_is, file_is, ↓machine_below.calls, ↓to.calls, ↓left.calls]
    refine ⟨fun more => ?_, fun all => ?_⟩
    · have some_left : (count : Int) - done = ((count - done : Nat) : Int) := by omega
      rw [some_left, show (place : Int) + done = ((place + done : Nat) : Int) by omega]
      refine (named_iovec (by omega) (by omega) (by omega) _).mpr ?_
      obtain ⟨portion, portion_is⟩ : ∃ portion, portion = min (count - done) atOnce := ⟨_, rfl⟩
      rw [← portion_is]
      obtain ⟨after, error, taken, moved, wrote, first, seen', _, length', parts', moved_is, moved_few, whole'⟩ :=
        written_once (file := UInt32.ofNat file) (world := now.world) (address := place + done) (count := portion) (by omega) (by omega) (by omega) (by omega)
      round_there [on_read, file_is, ↓iovec_cell.calls, ↓moved_cell.calls]
      refine (written_by (state := now.on _) little wrote _).mpr ?_
      rw [on_on]
      round_there [on_read, ↓moved_cell.calls]
      have reach : state.world.part place count = state.world.part place done ++ state.world.part (place + done) (count - done) := by
        rw [← part_more, show done + (count - done) = count by omega]
      have first' : taken <+: state.world.part (place + done) (count - done) := by
        rw [parts _ _ (by omega)] at first
        rw [show count - done = portion + (count - done - portion) by omega, part_more]
        exact first.trans (List.prefix_append _ _)
      have said_first : state.world.part place done ++ taken <+: state.world.part place count := by
        rw [reach]; exact (List.prefix_append_right_inj _).mpr first'
      have short : taken.length ≤ count - done := Nat.le_trans first'.length_le (by simp [World.part]; omega)
      have pieces := passed.more (Passed.one (file := UInt32.ofNat file) (bytes := taken))
      have ends : ∀ (last : State) (more : List Event), last.globals = now.globals → last.objects = now.objects → last.world.seen = after.seen ++ more →
          (more = [.ended 141] ∨ ∃ shown, shown <+: bytesOf failure ∧ more = [.wrote 2 shown, .ended 1]) → next over last := by
        intro last more same_globals same_objects also how
        refine goes _ _ ?_
        simp only [on_rounds_stopped, on_stopped, called_stopped]
        refine ⟨by simp, last.world, events ++ [.wrote (UInt32.ofNat file) taken] ++ more, ?_, by rw [also, seen', seen]; simp, .inr ⟨rfl, _, _, said_first, pieces, ?_⟩⟩
        · rw [same_globals, same_objects, globals, objects]
        · rcases how with is | ⟨shown, part, is⟩
          · exact .inl (by rw [is])
          · exact .inr ⟨shown, part, by rw [is]⟩
      refine (word_read (place := 8) (word := moved) (by omega) moved_few (by simp only [write_output]; exact moved_is) _).mpr ?_
      have failing : ∀ {a c : String} {b d : Value} (outcome : Outcome) (last : State), (outcome = over ∧ ∃ world shown, last = ((now.on after).write a b |>.write c d).on world ∧ shown <+: bytesOf failure ∧
          world.seen = after.seen ++ [.wrote 2 shown, .ended 1]) → next outcome last := by
        intro _ _ _ _ outcome last ⟨is, world, shown, left, part, also⟩
        rw [is, left]
        exact ends _ _ rfl rfl also (.inr ⟨shown, part, rfl⟩)
      by_cases closed : error.toNat = 64
      · round_there [closed, ↓closed_pipe_error.calls, ↓machine_same.calls, ↓closed_pipe_status.calls]
        refine (exits 141 (by omega) _).mpr (ends _ [.ended 141] rfl rfl ?_ (.inl rfl))
        simp only [write_output, World.exit]; rfl
      by_cases failed : error.toNat = 0
      · by_cases nothing : moved = 0
        · round_there [failed, nothing, ↓closed_pipe_error.calls, ↓machine_same.calls, ↓machine_differs.calls, ↓machine_at_most.calls]
          refine (fails _).then ?_
          rintro _ _ ⟨rfl, h⟩
          exact failing over _ ⟨rfl, h⟩
        · have all_told := whole' (by apply UInt32.toNat_inj.mp; simpa using failed)
          have on_ := machine_sum (kept := kept) (a := done) (b := moved) small
          round_there [failed, ↓closed_pipe_error.calls, ↓machine_same.calls, ↓machine_differs.calls, ↓machine_at_most.calls, done_is, on_read, ↓on_.calls]
          refine goes _ _ ⟨rest - moved, ?_, done + moved, events ++ [.wrote (UInt32.ofNat file) taken], ?_⟩
          · omega
          · simp only [read_write, write_output, write_globals, written_objects]
            refine ⟨by omega, by simp, by simp [on_read, at_], by simp [on_read, count_is], by simp [on_read, file_is], globals, objects, length'.trans length, fun place length far => (parts' _ _ far).trans (parts _ _ far), by rw [seen', seen, List.append_assoc], ?_⟩
            rw [part_more, all_told]
            have there := List.prefix_iff_eq_take.mp first'
            simp only [World.part, List.take_take, Nat.min_eq_left short] at there
            rw [show state.world.part (place + done) taken.length = taken from there.symm]
            exact pieces
      · round_there [↓closed_pipe_error.calls, ↓machine_same.calls, ↓machine_differs.calls]
        refine (fails _).then ?_
        rintro _ _ ⟨rfl, h⟩
        exact failing over _ ⟨rfl, h⟩
    · have : done = count := by omega
      subst this
      refine stops _ _ ⟨now.world, events, ?_, seen, .inl ⟨rfl, passed⟩⟩
      simp only [globals, objects]
  · exact ⟨0, [], by simp, by simp [State.read, List.lookup], by simp [State.read, List.lookup], by simp [State.read, List.lookup], by simp [State.read, List.lookup], rfl, rfl, rfl, fun _ _ _ => rfl, by simp, by simp [World.part]; exact .none⟩

/-- Who ends after the first of these bytes ends after the first of more, and so after others passed on before. -/
theorem Ended.of_more {file : UInt32} {bytes others : List UInt8} {events : List Event} (h : Ended file bytes events) : Ended file (bytes ++ others) events := by
  obtain ⟨said, pieces, first, passed, how⟩ := h
  exact ⟨said, pieces, first.trans (List.prefix_append _ _), passed, how⟩
theorem Ended.next {file : UInt32} {bytes others : List UInt8} {before events : List Event} (passed : Passed file bytes before) (h : Ended file others events) : Ended file (bytes ++ others) (before ++ events) := by
  obtain ⟨said, pieces, first, more, how⟩ := h
  refine ⟨bytes ++ said, before ++ pieces, (List.prefix_append_right_inj _).mpr first, passed.more more, ?_⟩
  rcases how with rfl | ⟨shown, part, rfl⟩
  · exact .inl (by simp)
  · exact .inr ⟨shown, part, by simp⟩

theorem few_bytes {t : String} {most : Nat} (few : t.toUTF8.size < most) : (bytesOf t).length < most := by rw [show (bytesOf t).length = _ from byte_size t]; exact few
/-- A text placed in the memory and passed on. -/
theorem text_said {file : Nat} (t : String) (state : State) (few : (bytesOf t).length < 2 ^ 30) (little : file < 2 ^ 32) :
    Calls (onMachine kept) (key% "bytes_placed (text) -> int") [.text t] state (fun outcome after => outcome = .value (.int 16) ∧ ∃ world, after = state.on world ∧
      Calls (onMachine kept) (key% "bytes_written (int, int, int) -> ø") [.int 16, .int (bytesOf t).length, .int file] after (Told (UInt32.ofNat file) (bytesOf t) state)) := by
  refine (bytes_there t state few).then ?_
  rintro _ _ ⟨rfl, world, rfl, longer, inside, seen, answers, part⟩
  refine ⟨rfl, world, rfl, (bytes_said (place := 16) (state.on world) (by omega) (by simpa using inside) (by omega) little).then ?_⟩
  rintro outcome _ ⟨last, events, rfl, seen', how⟩
  simp only [part, seen] at seen' how
  exact ⟨last, events, rfl, seen', how⟩

theorem writes {file : Nat} (t : String) (state : State) (few : (bytesOf t).length < 2 ^ 30) (little : file < 2 ^ 32) :
    Calls (onMachine kept) (key% "write (text, int, bool) -> ø") [.text t, .int file, .truth true] state (Told (UInt32.ofNat file) (bytesOf t ++ bytesOf "\n") state) := by
  have size := fun (t : String) => (byte_size t : (bytesOf t).length = t.toUTF8.size)
  have counted : ∀ t : String, (bytesOf t).length < 2 ^ 30 → Gives (onMachine kept) (key% "byte_count (text) -> int") [.text t] (.int (bytesOf t).length) := fun t few => by
    rw [size] at few ⊢; exact machine_size t (by omega)
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  machine_does []
  refine (text_said (file := file) t (State.mk _ _ _ _) few little).then ?_
  rintro _ _ ⟨rfl, world, rfl, said⟩
  machine_does [↓(counted t few).calls]
  refine said.then ?_
  rintro _ _ ⟨first, before, rfl, seen, ⟨rfl, passed⟩ | ⟨rfl, ended⟩⟩
  · machine_does [↓line_end.calls]
    refine (text_said (file := file) "\n" (State.mk _ _ _ _) (few_bytes (by decide)) little).then ?_
    rintro _ _ ⟨rfl, world, rfl, said⟩
    machine_does [↓line_end.calls, ↓(counted "\n" (few_bytes (by decide))).calls]
    refine said.then ?_
    rintro _ _ ⟨second, more, rfl, seen', ⟨rfl, last⟩ | ⟨rfl, ended⟩⟩
    · machine_does []
      exact ⟨second, before ++ more, rfl, by rw [seen', seen, List.append_assoc], .inl ⟨rfl, passed.more last⟩⟩
    · simp only [on_stopped, called_stopped]
      exact ⟨by simp, second, before ++ more, rfl, by rw [seen', seen, List.append_assoc], .inr ⟨rfl, ended.next passed⟩⟩
  · simp only [on_stopped, called_stopped]
    exact ⟨by simp, first, before, rfl, seen, .inr ⟨rfl, ended.of_more⟩⟩

/-- `print` of a text: the text's bytes and a line end go to the standard output, or the program ends after the first of them. -/
theorem prints (t : String) (state : State) (few : (bytesOf t).length < 2 ^ 30) :
    Calls (onMachine kept) (key% "print (text) -> ø") [.text t] state (Told 1 (bytesOf t ++ bytesOf "\n") state) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  machine_does [↓standard_output.calls]
  refine (writes (file := 1) t (State.mk _ _ _ _) few (by omega)).then ?_
  rintro _ _ ⟨world, events, rfl, seen, ⟨rfl, passed⟩ | ⟨rfl, ended⟩⟩
  · machine_does []
    exact ⟨world, events, rfl, seen, .inl ⟨rfl, passed⟩⟩
  · simp only [called_stopped]
    exact ⟨by simp, world, events, rfl, seen, .inr ⟨rfl, ended⟩⟩

/-- What a yes or no is printed as. -/
def answered (b : Bool) : String := if b then "yes" else "no"
theorem answer_text (b : Bool) : Gives (onMachine kept) (key% "text (bool) -> text") [.truth b] (.text (answered b)) := by cases b <;> gives_there [answered]
theorem prints_answer (b : Bool) (state : State) : Calls (onMachine kept) (key% "print (bool) -> ø") [.truth b] state (Told 1 (bytesOf (answered b) ++ bytesOf "\n") state) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  machine_does [↓(answer_text b).calls]
  refine (prints (answered b) (State.mk _ _ _ _) (few_bytes (by cases b <;> decide))).then ?_
  rintro _ _ ⟨world, events, rfl, seen, ⟨rfl, passed⟩ | ⟨rfl, ended⟩⟩
  · machine_does []
    exact ⟨world, events, rfl, seen, .inl ⟨rfl, passed⟩⟩
  · simp only [called_stopped]
    exact ⟨by simp, world, events, rfl, seen, .inr ⟨rfl, ended⟩⟩
rests_on prints
rests_on prints_answer
end Language.Kernel
