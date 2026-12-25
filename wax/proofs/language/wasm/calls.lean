/- What an operation of two ints runs to: the machine's own result where the guard falls through, else what the slow word
   gives, in a heap that holds every whole number a word stands for. -/
import guards
namespace Language.Wasm
open _root_.Wasm Language.Words

abbrev int64 (word : u64) : val := number (.I64 word)

theorem ends_one {v : val} (h : Within d z stack (val_to_instr v :: rest) after outcome) : Within d z (stack ++ [val_to_instr v]) rest after outcome :=
  values_within (given := [val_to_instr v]) (values_cons (val_to_instr_is_val _) values_nil) h

/-- What the words of the running program stand for. A small int is its own word; what a big one's word stands for, and
    which stores are in order, the slow words' own proof says. -/
structure Heap (functions : Array funcinst) where
  ready : store → Prop
  holds : store → u64 → Int → Prop
  functions_kept : ready s → s.FUNCS = functions
  small : ready s → Small word.toBitVec.toInt → (holds s word n ↔ word.toBitVec.toInt = n)
  /-- Equal numbers have one word: a big one is kept once. -/
  one_word : ready s → holds s one a → holds s two b → (one = two ↔ a = b)

variable {functions : Array funcinst} (heap : Heap functions)

/-- From a store to a later one, still in order, each word stands for the number it stood for. -/
def Heap.Later (before after : store) : Prop := heap.ready after ∧ ∀ word n, heap.holds before word n → heap.holds after word n

theorem Heap.Later.trans {heap : Heap functions} (first : heap.Later a b) (next : heap.Later b c) : heap.Later a c :=
  ⟨next.1, fun word n h => next.2 word n (first.2 word n h)⟩

/-- A property of a value in a store: it stands for this whole number, or for this truth. -/
abbrev Right := store → val → Prop
def Heap.whole (n : Int) : Right := fun s v => ∃ word, v = int64 word ∧ heap.holds s word n
def truth (yes : Bool) : Right := fun _ v => v = number (.I32 (boolToU32 yes))

/-- The word of a small result stands for it. -/
theorem Heap.small_whole {heap : Heap functions} (ready : heap.ready s) (small : Small word.toBitVec.toInt) (is : word.toBitVec.toInt = n) : heap.whole n s (int64 word) :=
  ⟨word, rfl, (heap.small ready small).mpr is⟩

/-- The function at this place answers a call with two ints by this operation on what they stand for: a finished run with the
    call in it stops for want of room, or goes on with a right value in the call's place. -/
def Heap.Computes (m : moduleinst) (x : funcidx) (right : Int → Int → Right) : Prop :=
  ∃ address, m.FUNCS[x.toNat]? = some address ∧ ∀ {d s own under one two a b type rest after outcome}, heap.ready s → heap.holds s one a → heap.holds s two b →
    Within d (s, own) (under ++ pushed [int64 two, int64 one] ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome →
      outcome = .trap ∨ ∃ s' v, heap.Later s s' ∧ right a b s' v ∧ Within d (s', own) (under ++ [val_to_instr v]) rest after outcome

/-- An operation as emitted: its guard on the stack, the slow word called where it says so, else the machine's result. -/
theorem guarded {heap : Heap functions} {s : store} {m : moduleinst} {stack : List val} {locals : Locals} (slow : heap.Computes m x right) (ready : heap.ready s)
    (operands : straight locals [] push = some (locals, [int64 two, int64 one])) (result : straight locals [] fast_code = some (locals, [fast]))
    (one_holds : heap.holds s one a) (two_holds : heap.holds s two b) (exact_there : test = 0 → right a b s fast)
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 test) :: stack)) (.IF (._RESULT (some type)) (push ++ [.CALL x]) fast_code :: rest) after outcome) :
    outcome = .trap ∨ ∃ s' v, heap.Later s s' ∧ right a b s' v ∧ Within d (s', ⟨locals, m⟩) (pushed (v :: stack)) rest after outcome := by
  obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends h
  split at body
  · next through =>
    have := straight_ends (rest := []) (stack := []) result (by rw [List.append_nil]; exact body)
    obtain ⟨rfl, rfl⟩ := ends_done this
    cases leaves
    exact .inr ⟨s, fast, ⟨ready, fun _ _ h => h⟩, exact_there through, by rw [pushed_cons]; exact ends_one h⟩
  · obtain ⟨address, known, answers⟩ := slow
    obtain ⟨_, called⟩ := call_reference known (straight_ends (rest := [.CALL x]) (stack := []) operands body)
    rcases answers (under := []) ready one_holds two_holds called with rfl | ⟨s', v, later, good, ends⟩
    · cases leaves
      exact .inl (ends_trap h).2
    · obtain ⟨rfl, rfl⟩ := ends_done ends
      cases leaves
      exact .inr ⟨_, v, later, good, by rw [pushed_cons]; exact ends_one h⟩
end Language.Wasm
