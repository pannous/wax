/- The comparison of two texts (wax/types/texts.wax `equal`), past its first line, which asks whether they are one text of the machine: it says yes
   exactly where their bytes are the same. -/
import addition
import texts
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000

abbrev equalTexts : String := key% "equal (text, text) -> bool"
/-- The forms after the first line. -/
def comparing : Form := match exported.function equalTexts with
  | some f => match f.body with
    | .block (_ :: rest) => .block rest
    | _ => .nothing
  | none => .nothing

theorem same_text {x y : String} (same : x.toUTF8.toList = y.toUTF8.toList) : x = y := by
  have : x.toUTF8 = y.toUTF8 := by
    rw [_root_.Wasm.ByteArray.toList_eq_data_toList, _root_.Wasm.ByteArray.toList_eq_data_toList] at same
    exact ByteArray.ext (Array.toList_inj.mp same)
  exact String.toByteArray_inj.mp this
theorem byte_size (x : String) : x.toUTF8.toList.length = x.toUTF8.size := by rw [_root_.Wasm.ByteArray.toList_eq_data_toList]; exact Array.length_toList

theorem bytes_counted {x : String} (few : x.toUTF8.size < 2 ^ 32) : Gives inWords (key% "byte_count (text) -> int") [.text x] (.int x.toUTF8.size) := by
  have said : ¬ leastUnsaidBits ≤ x.utf8ByteSize.log2 := by simpa using word_said (n := (x.toUTF8.size : Int)) small
  small_does [said]
theorem byte_read {x : String} {place : Nat} {byte : UInt8} (is : x.toUTF8.toList[place]? = some byte) : Gives inWords (key% "byte_at (text, int) -> int") [.text x, .int place] (.int byte.toNat) := by
  have low := byte.toNat_lt
  have positive : ¬ (place : Int) < 0 := by omega
  have said : ¬ leastUnsaidBits ≤ byte.toNat.log2 := by simpa using word_said (n := (byte.toNat : Int)) small
  have there : x.toByteArray.toList[place]? = some byte := is
  small_does [there, positive, said]

theorem comparing_is {x y : String} {state : State} (few : x.toUTF8.size < 2 ^ 32) (few' : y.toUTF8.size < 2 ^ 32) (one : state.read (variable% "a" ∈ "equal (text, text) -> bool") = some (.text x)) (two : state.read (variable% "b" ∈ "equal (text, text) -> bool") = some (.text y)) :
    Meets inWords comparing state fun outcome after => called outcome = .value (.truth (x = y)) ∧ after.objects = state.objects ∧ after.globals = state.globals := by
  refine does_meets _ ?_
  show does inWords (Form.block _) _ _
  have differ := fun {a b : Int} => (small_differ (a := a) (b := b)).calls
  limbs_do [one, two, ↓(bytes_counted few).calls, ↓(bytes_counted few').calls, ↓differ]
  refine ⟨fun other same => other (congrArg _ (congrArg String.utf8ByteSize same)), fun sizes => ?_⟩
  have sizes' : x.toUTF8.toList.length = y.toUTF8.toList.length := by rw [byte_size, byte_size]; exact Int.ofNat.inj (by simpa using sizes)
  refine Meets.count (fun done now => now.read (variable% "a" ∈ "equal (text, text) -> bool") = some (.text x) ∧ now.read (variable% "b" ∈ "equal (text, text) -> bool") = some (.text y) ∧
    now.read (variable% "first·" ∈ "equal (text, text) -> bool") = some (.int 0) ∧ now.objects = state.objects ∧ now.globals = state.globals ∧ ∀ i, i < done → x.toUTF8.toList[i]? = y.toUTF8.toList[i]?) x.toUTF8.toList.length (by rw [byte_size]; simp) (by rw [byte_size]; omega) ?_ ?_ ?_
  · rintro done now less ⟨a_is, b_is, first_is, objects, globals, same⟩
    obtain ⟨u, u_is⟩ : ∃ u, x.toUTF8.toList[done]? = some u := ⟨_, List.getElem?_eq_getElem less⟩
    obtain ⟨v, v_is⟩ : ∃ v, y.toUTF8.toList[done]? = some v := ⟨_, List.getElem?_eq_getElem (sizes' ▸ less)⟩
    have bound : (done : Int) + 1 < 2 ^ 32 := by have := byte_size x; omega
    have counted := fun state post => (small_sum (a := 0) (b := (done : Int) + 1) small small small).calls (state := state) (post := post)
    have placed := fun state post => (small_difference (a := 0 + ((done : Int) + 1)) (b := 1) small small small).calls (state := state) (post := post)
    have place : 0 + ((done : Int) + 1) - 1 = done := by omega
    rw [place] at placed
    limbs_do [a_is, b_is, first_is, ↓counted, ↓placed, ↓(byte_read u_is).calls, ↓(byte_read v_is).calls, ↓differ]
    refine ⟨fun apart => ⟨?_, objects, globals⟩, fun alike => ⟨⟨by reads [a_is], by reads [b_is], by reads [first_is], objects, globals, ?_⟩, by reads, by reads⟩⟩
    · have : x ≠ y := by
        rintro rfl
        exact apart (by rw [Option.some.inj (u_is.symm.trans v_is)])
      simp [this, called]
    · intro i low
      rcases Nat.lt_succ_iff_lt_or_eq.mp low with low | rfl
      · exact same i low
      · exact (u_is.trans (congrArg some (UInt8.toNat_inj.mp (Int.ofNat.inj alike)))).trans v_is.symm
  · exact ⟨by reads [State.counting, one], by reads [State.counting, two], by reads [State.counting], rfl, rfl, fun _ low => absurd low (by omega)⟩
  · rintro now ⟨_, _, _, objects, globals, same⟩
    have : x = y := same_text (List.ext_getElem? fun i => by
      rcases Nat.lt_or_ge i x.toUTF8.toList.length with low | high
      · exact same i low
      · rw [List.getElem?_eq_none high, List.getElem?_eq_none (sizes' ▸ high)])
    limbs_do [this, objects, globals]
rests_on comparing_is
end Language.Kernel
