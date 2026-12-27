/- The slot a text is looked for at: a number, whatever the number of the slots. -/
import changing
import endings
import hashes
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

list_words text_list "text"
/-- Raising gives no value. -/
theorem raises (said : String) (state : State) : Calls exported (key% "raise (text) -> never") [.text said] state (Right fun _ _ => False) := by
  refine Calls.plainly (function := function% "raise (text) -> never") (by known) (by rfl) ?_
  straight []
  exact ⟨by nofun, trivial⟩
/-- What a call gives is this value, where it gives any. -/
def Fixed (key : String) (values : List Value) (value : Value) : Prop := ∀ state, Calls exported key values state (Right fun given after => after = state ∧ given = value)
syntax "word_fixed " ident str str : command
macro_rules
  | `(word_fixed $name $key $row) => `(
    theorem $name (a b : Value) : ∃ value, Integral value ∧ Fixed (key% $key) [a, b] value := by
      rcases worded_words $row [a, b] with ⟨value, is, whole⟩ | ⟨why, is⟩
      · refine ⟨value, whole, fun state => ?_⟩
        refine Calls.of_does (function := _) (by known) (by rfl) ?_
        straight []
        simp only [show exported.operate = State.operate from rfl, show ∀ state : State, state.operate $row [a, b] = (state, worded $row [a, b]) from fun state => rfl, is]
        simp [on_value, whole.reinterpreted, called, Right]
      · refine ⟨.int 0, .int 0, fun state => ?_⟩
        refine Calls.of_does (function := _) (by known) (by rfl) ?_
        straight []
        simp only [show exported.operate = State.operate from rfl, show ∀ state : State, state.operate $row [a, b] = (state, worded $row [a, b]) from fun state => rfl, is]
        simp [Post.onValue, called, Right])
word_fixed product_fixed "word_product (int, int) -> int" "i64.mul"
word_fixed and_fixed "word_and (int, int) -> int" "i64.and"
word_fixed xor_fixed "word_xor (int, int) -> int" "i64.xor"
word_fixed shift_fixed "word_unsigned_shifted (int, int) -> int" "i64.shr_u"
theorem int_slot_fixed (n size : Int) : ∃ value, Integral value ∧ Fixed (key% "slot_of (int, int) -> int") [.int n, .int size] value := by
  have spread : Gives exported (key% "SLOT_SPREAD () -> int") [] (.int 2654435769) := by word_does []
  have fold : Gives exported (key% "SLOT_FOLD () -> int") [] (.int 16) := by word_does []
  obtain ⟨product, _, product_is⟩ := product_fixed (.int n) (.int 2654435769)
  obtain ⟨shift, _, shift_is⟩ := shift_fixed product (.int 16)
  obtain ⟨folded, _, folded_is⟩ := xor_fixed product shift
  obtain ⟨slot, whole, slot_is⟩ := and_fixed folded (.int (size - 1))
  have folds : Fixed (key% "high_folded (int, int) -> int") [product, .int 16] folded := fun state => by
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    onward shift_is _
    rintro _ _ ⟨rfl, rfl⟩
    straight []
    exact (folded_is _).ends_so fun _ _ ⟨is, given⟩ => ⟨by rw [is], given⟩
  refine ⟨slot, whole, fun state => ?_⟩
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓spread.calls]
  onward product_is _
  rintro _ _ ⟨rfl, rfl⟩
  straight [↓fold.calls]
  onward folds _
  rintro _ _ ⟨rfl, rfl⟩
  straight [↓(subtracted _ _).calls]
  exact (slot_is _).ends_so fun _ _ ⟨is, given⟩ => ⟨by rw [is], given⟩
/-- What is left of a division is a number, where the division ends at all. -/
theorem remainder_fixed (a b : Int) : ∃ n, Fixed (key% "% (int, int) -> int") [.int a, .int b] (.int n) := by
  have euclid (r kept at_positive at_negative : Int) : ∃ n, Gives exported (key% "euclidean (int, int, int, int, int) -> int") [.int r, .int b, .int kept, .int at_positive, .int at_negative] (.int n) := by
    by_cases low : 0 ≤ r
    · exact ⟨kept, by word_does [↓(at_least _ _).calls, ↓(above _ _).calls, low]⟩
    by_cases high : 0 < b
    · exact ⟨at_positive, by word_does [↓(at_least _ _).calls, ↓(above _ _).calls, low, high]⟩
    · exact ⟨at_negative, by word_does [↓(at_least _ _).calls, ↓(above _ _).calls, low, high]⟩
  have zero : Gives exported (key% "ZERO_DIVISION () -> text") [] (.text "divide by zero") := by word_does []
  by_cases none_ : b = 0
  · subst none_
    refine ⟨0, fun state => ?_⟩
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [↓(same_ints _ _).calls, ↓zero.calls]
    ending raises _ _
    exact fun _ _ is => is.elim
  · obtain ⟨n, is⟩ := euclid (a.tmod b) (a.tmod b) (a.tmod b + b) (a.tmod b - b)
    have gives : Gives exported (key% "% (int, int) -> int") [.int a, .int b] (.int n) := by word_does [↓(same_ints _ _).calls, none_, ↓(added _ _).calls, ↓(subtracted _ _).calls, ↓is.calls]
    exact ⟨n, fun state => (gives.calls _ _).mpr ⟨rfl, rfl⟩⟩
/-- A text's hash after one more byte. -/
noncomputable def hashStep (size hash : Int) (byte : UInt8) : Int :=
  let low := if 1 < size ∧ bitsAnd size (size - 1) = 0 then size - 1 else 0
  if 0 < low then bitsAnd (hash * 31 + byte.toNat) low else (remainder_fixed (hash * 31 + byte.toNat) size).choose
theorem hashed_fixed (t : String) (size : Int) : Fixed (key% "hashed (text, int) -> int") [.text t, .int size] (.int (t.toByteArray.toList.foldl (hashStep size) 0)) := by
  intro state
  have size_ : (t.toByteArray.size : Int) = t.toByteArray.toList.length := by rw [bytes_long]
  have bytes : Gives exported (key% "byte_count (text) -> int") [.text t] (.int t.toByteArray.toList.length) := by word_does []; exact size_
  have byte (place : Nat) (byte : UInt8) (is : t.toByteArray.toList[place]? = some byte) : Gives exported (key% "byte_at (text, int) -> int") [.text t, .int place] (.int byte.toNat) := by
    have : ¬ (place : Int) < 0 := by omega
    word_does [is, this]
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(above _ _).calls, ↓(subtracted _ _).calls, ↓(anded _ _).calls, ↓(same_ints _ _).calls, ↓bytes.calls, ↓(added _ _).calls]
  generalize t.toByteArray.toList = all at *
  refine ⟨fun _ => ⟨fun _ => ?_, fun _ => ?_⟩, fun _ => ?_⟩
  all_goals
    refine Meets.each (fun done now => now.read (hashing% "t") = some (.text t) ∧ now.read (hashing% "low") = some (.int (if 1 < size ∧ bitsAnd size (size - 1) = 0 then size - 1 else 0)) ∧ now.read (hashing% "size") = some (.int size) ∧ now.read (hashing% "first·") = some (.int 0) ∧
      now.read (hashing% "hash") = some (.int ((all.take done).foldl (hashStep size) 0)) ∧ now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects) all.length rfl ?_ ⟨by reads, by reads; try (intros; first | omega | simp_all), by reads, by reads, by reads, rfl, rfl, rfl⟩ ?_
    · rintro done ⟨locals, _, _, _⟩ within ⟨t_is, low_is, size_is, first_is, hash_is, rfl, rfl, rfl⟩
      have here := byte done _ (List.getElem?_eq_getElem within)
      turning [t_is, low_is, size_is, first_is, hash_is, ↓(above _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls, ↓(multiplied _ _).calls, ↓(anded _ _).calls, ↓here.calls]
      have next : (all.take (done + 1)).foldl (hashStep size) 0 = hashStep size ((all.take done).foldl (hashStep size) 0) all[done] := by rw [List.take_succ_eq_append_getElem within, List.foldl_append]; rfl
      refine ⟨fun low => ⟨?_, by simp [limitOf]⟩, fun low => ?_⟩
      · rw [next, hashStep]; exact (ite_eq_left (by omega)).symm
      onward (remainder_fixed _ size).choose_spec _
      rintro _ after ⟨rfl, rfl⟩
      turning [t_is, low_is, size_is, first_is]
      refine ⟨?_, by simp [limitOf]⟩
      rw [next, hashStep]; exact (ite_eq_right (by omega)).symm
    · rintro ⟨locals, _, _, _⟩ ⟨_, _, _, _, hash_is, rfl, rfl, rfl⟩
      turning [hash_is]
theorem text_slot_fixed (t : String) (size : Int) : ∃ value, Integral value ∧ Fixed (key% "slot_of (text, int) -> int") [.text t, .int size] value := by
  refine ⟨.int (t.toByteArray.toList.foldl (hashStep size) 0), .int _, fun state => ?_⟩
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  exact (hashed_fixed _ _ _).ends_so fun _ _ ⟨is, given⟩ => ⟨by rw [is], given⟩
rests_on int_slot_fixed
rests_on text_slot_fixed
end Language.Kernel
