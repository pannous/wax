/- What `print` does: the text's bytes and a line end are passed on to the standard output, in as many writes as the host takes them in;
   or the program ends, after the first bytes of them. -/
import equality
import lists
import written
namespace Language.Kernel
open Language.Forms Language.Host
set_option maxRecDepth 100000
/-- The state with another memory and more seen. -/
abbrev _root_.Language.Forms.State.on (state : State) (world : World) : State := { state with world }
theorem on_read {state : State} {world : World} {key : String} : (state.on world).read key = state.read key := rfl
theorem on_world {state : State} {world : World} : (state.on world).world = world := rfl
theorem on_objects {state : State} {world : World} : (state.on world).objects = state.objects := rfl
theorem on_globals {state : State} {world : World} : (state.on world).globals = state.globals := rfl
theorem on_locals {state : State} {world : World} : (state.on world).locals = state.locals := rfl
theorem on_is {locals globals : List (String × Value)} {objects : List Object} {world other : World} : (State.mk locals globals objects world).on other = State.mk locals globals objects other := rfl

/-- The program on a machine that keeps these ints past a word. -/
abbrev onMachine (kept : List Int) : Program := on (.machine kept)
variable {kept : List Int}
/-- Computes what a form does on a machine, given which ints are small. -/
macro "machine_does" " [" more:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| body_does [operates_on, Program.operate, Program.outgrown, State.outgrown, inside, keeps, bitwise, $more,*])
/-- The same of a loop's round, its choices settled by what is known. -/
macro "round_there" " [" more:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| limbs_do [on_read, operates_on, Program.operate, Program.outgrown, State.outgrown, inside, keeps, bitwise, $more,*])
macro "gives_there" " [" more:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (intro state; refine Calls.of_does (function := _) (by known) (by rfl) ?_; machine_does [$more,*]))
section
variable {a b : Int}
theorem machine_sum (both : inWord (a + b) = true) : Gives (onMachine kept) (key% "+ (int, int) -> int") [.int a, .int b] (.int (a + b)) := by gives_there [both, word_said both]
theorem machine_difference (both : inWord (a - b) = true) : Gives (onMachine kept) (key% "- (int, int) -> int") [.int a, .int b] (.int (a - b)) := by gives_there [both, word_said both]
theorem machine_below : Gives (onMachine kept) (key% "< (int, int) -> bool") [.int a, .int b] (.truth (a < b)) := by gives_there []
theorem machine_at_most : Gives (onMachine kept) (key% "<= (int, int) -> bool") [.int a, .int b] (.truth (a ≤ b)) := by gives_there []
theorem machine_same : Gives (onMachine kept) (key% "== (int, int) -> bool") [.int a, .int b] (.truth (a = b)) := by gives_there []
theorem machine_differs : Gives (onMachine kept) (key% "!= (int, int) -> bool") [.int a, .int b] (.truth (a ≠ b)) := by gives_there []
end

theorem word_bytes : Gives (onMachine kept) (key% "WORD_BYTES () -> int") [] (.int 4) := by gives_there []
theorem cell_bytes : Gives (onMachine kept) (key% "CELL_BYTES () -> int") [] (.int 8) := by gives_there []
theorem moved_at_once : Gives (onMachine kept) (key% "MOVED_AT_ONCE () -> int") [] (.int 67108864) := by gives_there []
theorem standard_output : Gives (onMachine kept) (key% "STANDARD_OUTPUT () -> int") [] (.int 1) := by gives_there []
theorem standard_error : Gives (onMachine kept) (key% "STANDARD_ERROR () -> int") [] (.int 2) := by gives_there []
theorem line_end : Gives (onMachine kept) (key% "LINE_END () -> text") [] (.text "\n") := by gives_there []
theorem write_failed_status : Gives (onMachine kept) (key% "WRITE_FAILED_STATUS () -> int") [] (.int 1) := by gives_there []
theorem closed_pipe_error : Gives (onMachine kept) (key% "CLOSED_PIPE_ERROR () -> int") [] (.int 64) := by gives_there []
theorem closed_pipe_status : Gives (onMachine kept) (key% "CLOSED_PIPE_STATUS () -> int") [] (.int 141) := by gives_there []
def failure : String := "a write failed or took nothing: the program stops\n"
theorem write_failed_message : Gives (onMachine kept) (key% "WRITE_FAILED_MESSAGE () -> text") [] (.text failure) := by gives_there [failure]

theorem machine_product {a b : Int} (both : inWord (a * b) = true) : Gives (onMachine kept) (key% "* (int, int) -> int") [.int a, .int b] (.int (a * b)) := by gives_there [both, word_said both]
theorem machine_size (t : String) (few : t.toUTF8.size < 2 ^ 32) : Gives (onMachine kept) (key% "byte_count (text) -> int") [.text t] (.int t.toUTF8.size) := by
  have said : ¬ leastUnsaidBits ≤ t.utf8ByteSize.log2 := by simpa using word_said (n := (t.toUTF8.size : Int)) small
  gives_there [said]
theorem machine_byte {t : String} {place : Nat} {byte : UInt8} (is : t.toUTF8.toList[place]? = some byte) : Gives (onMachine kept) (key% "byte_at (text, int) -> int") [.text t, .int place] (.int byte.toNat) := by
  have low := byte.toNat_lt
  have positive : ¬ (place : Int) < 0 := by omega
  have said : ¬ leastUnsaidBits ≤ byte.toNat.log2 := by simpa using word_said (n := (byte.toNat : Int)) small
  have there : t.toByteArray.toList[place]? = some byte := is
  gives_there [there, positive, said]

/-- The places of the host's cells in the memory, by the case that names each, and of the words in the first. -/
macro "a_place" index:term : tactic => `(tactic| (gives_there [↓cell_bytes.calls, ↓($index).calls, ↓machine_sum, ↓machine_product, inWord]))
theorem iovec_index : Gives (onMachine kept) (key% "index (HostCell) -> index: int where it >=") [.case (case% "Iovec") []] (.int 0) := by gives_there []
theorem moved_index : Gives (onMachine kept) (key% "index (HostCell) -> index: int where it >=") [.case (case% "Moved") []] (.int 1) := by gives_there []
theorem bytes_index : Gives (onMachine kept) (key% "index (HostCell) -> index: int where it >=") [.case (case% "Bytes") []] (.int 2) := by gives_there []
theorem address_index : Gives (onMachine kept) (key% "index (Iovec) -> index: int where it >=") [.case (case% "Address") []] (.int 0) := by gives_there []
theorem length_index : Gives (onMachine kept) (key% "index (Iovec) -> index: int where it >=") [.case (case% "Length") []] (.int 1) := by gives_there []
theorem cell_field {cell : Value} {place : Nat} (few : place < 3) (index : Gives (onMachine kept) (key% "index (HostCell) -> index: int where it >=") [cell] (.int place)) :
    Gives (onMachine kept) (key% "field_address (int, HostCell, int) -> int") [.int 0, cell, .int 8] (.int (8 * place)) := by
  have times := machine_product (kept := kept) (a := 8) (b := place) small
  have plus := machine_sum (kept := kept) (a := 0) (b := 8 * place) small
  rw [Int.zero_add] at plus
  gives_there [↓index.calls, ↓times.calls, ↓plus.calls]
theorem cell_place {cell : Value} {place : Nat} (few : place < 3) (index : Gives (onMachine kept) (key% "index (HostCell) -> index: int where it >=") [cell] (.int place)) :
    Gives (onMachine kept) (key% "cell (HostCell) -> int") [cell] (.int (8 * place)) := by gives_there [↓cell_bytes.calls, ↓(cell_field few index).calls]
theorem iovec_cell : Gives (onMachine kept) (key% "cell (HostCell) -> int") [.case (case% "Iovec") []] (.int 0) := cell_place (place := 0) (by omega) iovec_index
theorem moved_cell : Gives (onMachine kept) (key% "cell (HostCell) -> int") [.case (case% "Moved") []] (.int 8) := cell_place (place := 1) (by omega) moved_index
theorem bytes_cell : Gives (onMachine kept) (key% "cell (HostCell) -> int") [.case (case% "Bytes") []] (.int 16) := cell_place (place := 2) (by omega) bytes_index
theorem word_field {field : Value} {place : Nat} (few : place < 2) (index : Gives (onMachine kept) (key% "index (Iovec) -> index: int where it >=") [field] (.int place)) :
    Gives (onMachine kept) (key% "field_address (int, Iovec, int) -> int") [.int 0, field, .int 4] (.int (4 * place)) := by
  have times := machine_product (kept := kept) (a := 4) (b := place) small
  have plus := machine_sum (kept := kept) (a := 0) (b := 4 * place) small
  rw [Int.zero_add] at plus
  gives_there [↓index.calls, ↓times.calls, ↓plus.calls]
theorem address_place : Gives (onMachine kept) (key% "field_address (int, Iovec, int) -> int") [.int 0, .case (case% "Address") [], .int 4] (.int 0) := word_field (place := 0) (by omega) address_index
theorem length_place : Gives (onMachine kept) (key% "field_address (int, Iovec, int) -> int") [.int 0, .case (case% "Length") [], .int 4] (.int 4) := word_field (place := 1) (by omega) length_index

/-- A call known to end so meets all that holds of that ending. -/
theorem _root_.Language.Forms.Calls.leaves {program : Program} {key : String} {values : List Value} {state after : State} {outcome : Outcome} (h : Calls program key values state (fun o a => o = outcome ∧ a = after)) (post : Post) [Forms.Whole program] :
    Calls program key values state post ↔ post outcome after := by
  refine ⟨fun g => h.only g, fun holds => ?_⟩
  obtain ⟨function, _, _, known, fits, ends, ended, rfl, rfl⟩ := h.ends
  exact .inr ⟨function, _, _, known, fits, ends, ended, holds⟩
theorem low_is {world : World} {n : Nat} {go : UInt32 → World × Outcome} (h : n < 2 ^ 32) : low world n go = go (UInt32.ofNat n) := by
  rw [low, ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast]
theorem word_of {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' h

section
variable {state : State}
theorem word_set {place word : Nat} (little : place < 2 ^ 32) (few : word < 2 ^ 32) (room : place + 4 ≤ state.world.memory.length) (post : Post) :
    Calls (onMachine kept) (key% "set_memory_word (int, int) -> ø") [.int place, .int word] state post ↔ post (.value .nothing) (state.on (state.world.over place (letters (UInt32.ofNat word)))) := by
  refine Calls.leaves (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  have inside : inWord (word : Int) = true := small
  have same : ((word : Int) % 4294967296).toNat = word := by omega
  machine_does [low_is little, inside, same, word_of little, put_over (bytes := letters (UInt32.ofNat word)) (address := place) (world := state.world) (by rw [letters_length]; exact room), met]
theorem byte_set {place : Nat} (byte : UInt8) (little : place < 2 ^ 32) (room : place + 1 ≤ state.world.memory.length) (post : Post) :
    Calls (onMachine kept) (key% "set_memory_byte (int, int) -> ø") [.int place, .int byte.toNat] state post ↔ post (.value .nothing) (state.on (state.world.over place [byte])) := by
  refine Calls.leaves (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  have := byte.toNat_lt
  have inside : inWord (byte.toNat : Int) = true := small
  have same : UInt8.ofNat ((byte.toNat : Int) % 256).toNat = byte := by rw [show ((byte.toNat : Int) % 256).toNat = byte.toNat by omega]; simp
  machine_does [low_is little, inside, same, word_of little, put_over (bytes := [byte]) (address := place) (world := state.world) room, met]
theorem word_read {place word : Nat} (little : place < 2 ^ 32) (few : word < 2 ^ 32) (there : state.world.word place = some word) (post : Post) :
    Calls (onMachine kept) (key% "memory_word (int) -> nat: int where it >=") [.int place] state post ↔ post (.value (.int word)) state := by
  refine Calls.leaves (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  have inside : inWord (word : Int) = true := small
  have said : ¬ leastUnsaidBits ≤ word.log2 := by simpa using word_said inside
  machine_does [low_is little, word_of little, there, said, inside]
theorem memory_held (count : Nat) (few : count < 2 ^ 31) (post : Post) :
    Calls (onMachine kept) (key% "memory_holding (int) -> ø") [.int count] state post ↔ post (.value .nothing) (state.on (state.world.grown ((page + heldBefore + count) / page))) := by
  refine Calls.leaves (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  have less : (count : Int) < 2147483648 := by omega
  machine_does [less]
theorem exits (status : Nat) (little : status < 2 ^ 32) (post : Post) :
    Calls (onMachine kept) (key% "exit (int) -> never") [.int status] state post ↔ post (.stopped "the program has ended") (state.on (state.world.exit (UInt32.ofNat status))) := by
  refine Calls.leaves (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  machine_does [low_is little, called]
theorem written_by {file : Nat} {after : World} {error : UInt32} (little : file < 2 ^ 32) (is : state.world.write (UInt32.ofNat file) 0 1 8 = some (after, error)) (post : Post) :
    Calls (onMachine kept) (key% "fd_write (int, int, int, int) -> int") [.int file, .int 0, .int 1, .int 8] state post ↔ post (.value (.int error.toNat)) (state.on after) := by
  refine Calls.leaves (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  have less : (file : Int) < 4294967296 := by omega
  have := error.toNat_lt
  have inside : inWord (error.toNat : Int) = true := small
  have said : ¬ leastUnsaidBits ≤ error.toNat.log2 := by simpa using word_said inside
  machine_does [low, is, less, called, inside, said]
/-- The most bytes one write is asked to move. -/
def atOnce : Nat := 67108864
theorem named_iovec {place count : Nat} (little : place < 2 ^ 32) (few : count < 2 ^ 32) (room : 16 ≤ state.world.memory.length) (post : Post) :
    Calls (onMachine kept) (key% "iovec_named (int, int) -> ø") [.int place, .int count] state post ↔ post (.value .nothing) (state.on (state.world.naming place (min count atOnce))) := by
  refine Calls.leaves (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  machine_does [↓iovec_cell.calls, ↓word_bytes.calls, ↓address_place.calls, ↓length_place.calls]
  refine (word_set (place := 0) (state := State.mk _ _ _ _) (by omega) little (by simp only []; omega) _).mpr ?_
  machine_does [↓iovec_cell.calls, ↓word_bytes.calls, ↓address_place.calls, ↓length_place.calls, ↓moved_at_once.calls, ↓machine_below.calls]
  have inside : 4 + 4 ≤ (state.world.over 0 (letters (UInt32.ofNat place))).memory.length := by rw [over_length (by rw [letters_length]; omega)]; omega
  have fewer := fun word (tiny : word < 2 ^ 32) (state : State) => (word_set (kept := kept) (state := state) (place := 4) (word := word) (by omega) tiny)
  constructor <;> intro size
  · refine (fewer count few (State.mk _ _ _ _) inside _).mpr ?_
    rw [Nat.min_eq_left (by simp only [atOnce]; omega)]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · refine (fewer 67108864 (by omega) (State.mk _ _ _ _) inside _).mpr ?_
    rw [Nat.min_eq_right (by simp only [atOnce]; omega)]
    exact ⟨rfl, rfl, rfl, rfl⟩
end

/-- The bytes of a text. -/
abbrev bytesOf (t : String) : List UInt8 := t.toUTF8.toList
/-- What a function that only writes the memory leaves: as much memory or more, nothing seen, and these bytes from an address on. -/
def Placed (before : World) (place : Nat) (bytes : List UInt8) (after : World) : Prop :=
  before.memory.length ≤ after.memory.length ∧ place + bytes.length ≤ after.memory.length ∧ after.seen = before.seen ∧ after.answers = before.answers ∧ after.part place bytes.length = bytes
abbrev placedText : String := key% "memory_placed (int, text) -> ø"
theorem placed_bytes {place : Nat} (t : String) (state : State) (little : place + (bytesOf t).length < 2 ^ 32) (room : place + (bytesOf t).length ≤ state.world.memory.length) :
    Calls (onMachine kept) placedText [.int place, .text t] state (fun outcome after => outcome = .value .nothing ∧ ∃ world, after = state.on world ∧ Placed state.world place (bytesOf t) world) := by
  have size : (bytesOf t).length = t.toUTF8.size := byte_size t
  have counted := machine_size (kept := kept) t (by omega)
  rw [← size] at counted
  have less := fun a b => (machine_difference (kept := kept) (a := a) (b := b) · |>.calls)
  have before := less (bytesOf t).length 1 small
  have more := machine_sum (kept := kept) (a := (bytesOf t).length - 1) (b := 1) small
  have from_zero := less (bytesOf t).length 0 small
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  machine_does [↓counted.calls, ↓before, ↓more.calls, ↓from_zero]
  refine ⟨⟨by simp only [leastLimit]; omega, nofun⟩, Meets.loop (fun rest now => ∃ done world, rest + done = (bytesOf t).length ∧ now.read (variable% "at·" ∈ "memory_placed (int, text) -> ø") = some (.int done) ∧
    now.read (limitOf (variable% "at·" ∈ "memory_placed (int, text) -> ø")) = some (.int (bytesOf t).length) ∧ now.read (variable% "first·" ∈ "memory_placed (int, text) -> ø") = some (.int 0) ∧
    now.read (variable% "at" ∈ "memory_placed (int, text) -> ø") = some (.int place) ∧ now.read (variable% "t" ∈ "memory_placed (int, text) -> ø") = some (.text t) ∧ now.globals = state.globals ∧ now.objects = state.objects ∧ now.world = world ∧
    world.memory.length = state.world.memory.length ∧ world.seen = state.world.seen ∧ world.answers = state.world.answers ∧ world.part place done = (bytesOf t).take done) ?_ (bytesOf t).length _ ?_⟩
  · rintro rest now ⟨done, world, whole, at_, limit, first, from_, text, globals, objects, is, length, seen, answers, part⟩
    simp only [limitOf, String.reduceAppend] at limit
    have next := machine_sum (kept := kept) (a := 0) (b := (done : Int) + 1) small
    have there := less (0 + ((done : Int) + 1)) 1 small
    rw [show 0 + ((done : Int) + 1) - 1 = done by omega] at there
    have to := machine_sum (kept := kept) (a := place) (b := done) small
    have more : inWord ((done : Int) + 1) = true := small
    round_does [at_, limit, limitOf, first, from_, text, operates_on, Program.operate, Program.outgrown, State.outgrown, inside, keeps, bitwise, ↓next.calls, ↓there, ↓to.calls, more, word_said more]
    refine ⟨fun less_done => ?_, fun all_done => ?_⟩
    · obtain ⟨byte, byte_is⟩ : ∃ byte, (bytesOf t)[done]? = some byte := ⟨_, List.getElem?_eq_getElem less_done⟩
      rw [(machine_byte byte_is).calls]
      round_does []
      rw [show (place : Int) + done = ((place + done : Nat) : Int) by omega]
      refine (byte_set byte (by omega) (by simp only [write_output, is, length]; omega) _).mpr ?_
      have fits : place + done + [byte].length ≤ world.memory.length := by simp only [List.length_singleton, length]; omega
      round_does [read_objects, locals_read, limit, first, from_, text, globals, objects, is, over_length fits, length]
      refine ⟨rest - 1, by omega, done + 1, by omega, by simp, by simpa [World.over] using seen, by simpa [World.over] using answers, ?_⟩
      rw [part_more, part_apart fits (.inl (by omega)), part]
      have one := part_over fits
      rw [List.length_singleton] at one
      rw [one, List.take_add_one, byte_is]; rfl
    · have : done = (bytesOf t).length := by omega
      subst this
      round_does [globals, objects, is]
      exact ⟨by omega, by omega, seen, answers, by rw [part, List.take_length]⟩
  · exact ⟨0, state.world, by simp, by simp [State.counting, State.write, replaced, limitOf, State.read, List.lookup, World.part]⟩

theorem page_room (count : Nat) : 16 + count < (page + heldBefore + count) / page * page := by
  simp only [page, heldBefore]; omega
/-- A text's bytes in the memory from the third cell on, which is grown to hold them. -/
theorem bytes_there (t : String) (state : State) (few : (bytesOf t).length < 2 ^ 30) :
    Calls (onMachine kept) (key% "bytes_placed (text) -> int") [.text t] state (fun outcome after => outcome = .value (.int 16) ∧ ∃ world, after = state.on world ∧ Placed state.world 16 (bytesOf t) world) := by
  have size : (bytesOf t).length = t.toUTF8.size := byte_size t
  have counted := machine_size (kept := kept) t (by omega)
  rw [← size] at counted
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  machine_does [↓counted.calls]
  refine (memory_held (state := State.mk _ _ _ _) (bytesOf t).length (by omega) _).mpr ?_
  machine_does [↓bytes_cell.calls]
  have room := page_room (bytesOf t).length
  have grown := grown_length (world := state.world) (pages := (page + heldBefore + (bytesOf t).length) / page)
  refine (placed_bytes (place := 16) t (State.mk _ _ _ _) (by omega) (by simp only []; omega)).then ?_
  rintro _ _ ⟨rfl, world, rfl, longer, inside, seen, answers, part⟩
  dsimp only at longer
  machine_does [↓bytes_cell.calls]
  exact ⟨by omega, by omega, seen, answers, part⟩

theorem on_stopped {next : Value → State → Prop} {post : Post} {state : State} {why : String} : Post.onValue next post (.stopped why) state ↔ post (.stopped why) state := .rfl
theorem on_rounds_stopped {more : State → Prop} {post : Post} {state : State} {why : String} : Rounds more post (.stopped why) state ↔ post (.stopped why) state := .rfl
theorem called_stopped {why : String} : called (.stopped why) = .stopped why := rfl

/-- How a program ends whose write fails or takes nothing: it says so on the standard error. -/
abbrev over : Outcome := .stopped "the program has ended"
theorem fails (state : State) : Calls (onMachine kept) (key% "write_failed () -> never") [] state (fun outcome after => outcome = over ∧ ∃ world shown, after = state.on world ∧ shown <+: bytesOf failure ∧
    world.seen = state.world.seen ++ [.wrote 2 shown, .ended 1]) := by
  have size : (bytesOf failure).length = 50 := by rw [show (bytesOf failure).length = _ from byte_size failure]; rfl
  have counted := machine_size (kept := kept) failure (by rw [← show (bytesOf failure).length = _ from byte_size failure]; omega)
  rw [← show (bytesOf failure).length = _ from byte_size failure, size] at counted
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  machine_does [↓write_failed_message.calls]
  refine (bytes_there failure (State.mk _ _ _ _) (by omega)).then ?_
  rintro _ _ ⟨rfl, world, rfl, longer, inside, seen, answers, part⟩
  rw [size] at inside part
  machine_does [↓write_failed_message.calls, ↓counted.calls]
  refine (named_iovec (state := State.mk _ _ _ _) (place := 16) (count := 50) (by omega) (by omega) (by simp only []; omega) _).mpr ?_
  machine_does [↓standard_error.calls, ↓iovec_cell.calls, ↓moved_cell.calls]
  obtain ⟨after, error, taken, _, wrote, first, seen', _⟩ := written_once (file := 2) (world := world) (address := 16) (count := 50) (by omega) (by omega) inside (by omega)
  refine (written_by (state := State.mk _ _ _ _) (file := 2) (by omega) wrote _).mpr ?_
  machine_does [↓write_failed_status.calls]
  refine (exits (state := State.mk _ _ _ _) 1 (by omega) _).mpr ?_
  simp only [on_stopped, called_stopped]
  exact ⟨by simp, trivial, _, ⟨trivial, trivial, rfl⟩, taken, part ▸ first, by simp [World.exit, seen', seen]⟩

/-- What a write of these bytes to a file leaves seen when the program goes on, and when it ends: their first bytes, then the status of a closed pipe, or what a failed write says. -/
def Ended (file : UInt32) (bytes : List UInt8) (events : List Event) : Prop := ∃ said pieces, said <+: bytes ∧ Passed file said pieces ∧
  (events = pieces ++ [.ended 141] ∨ ∃ shown, shown <+: bytesOf failure ∧ events = pieces ++ [.wrote 2 shown, .ended 1])
def Told (file : UInt32) (bytes : List UInt8) (before : State) : Post := fun outcome after => ∃ world events, after = before.on world ∧ world.seen = before.world.seen ++ events ∧
  (outcome = .value .nothing ∧ Passed file bytes events ∨ outcome = over ∧ Ended file bytes events)

/-- A loop's rule, what follows a round and what follows the loop unknown to who works a round out but for what they ask. -/
theorem _root_.Language.Forms.Meets.rounds {program : Program} {condition body : Form} {post : Post} (kept : Nat → State → Prop)
    (round : ∀ rest state, kept rest state → ∀ next ended : Post, (∀ outcome after, Rounds (fun state => ∃ less, less < rest ∧ kept less state) post outcome after → next outcome after) → (∀ outcome after, post outcome after → ended outcome after) →
      does program condition state (.onValue (fun value state => Chooses (does program body state next) (ended (.value .nothing) state) value) ended)) :
    ∀ rest state, kept rest state → Meets program (.loop condition body) state post :=
  Meets.loop kept fun rest state holds => round rest state holds _ _ (fun _ _ h => h) (fun _ _ h => h)
end Language.Kernel
