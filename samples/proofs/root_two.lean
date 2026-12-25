/- The question Wax asks of root_two.wax, answered by infinite descent: a square twice another would give a smaller one.
   To check it again: wax verify --again --lean export.lean --questions root_two.wax, then, in github.com/pannous/wean,
   scripts/certificates.sh check export.lean records.jsonl root_two.lean, which supplies Exported, the questions, and
   Bridge, Wax's numbers read as Lean's. -/
import Exported
import Bridge
open Wax
theorem descent : ∀ n m : Nat, n * n = 2 * (m * m) → n = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m h
    have even : n % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one n with e | e
      · exact e
      · have : n * n % 2 = 1 := by rw [Nat.mul_mod, e]
        omega
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have h' : m * m = 2 * (k * k) := by
      have : 2 * k * (2 * k) = 4 * (k * k) := by rw [Nat.mul_mul_mul_comm]
      omega
    rcases Nat.eq_zero_or_pos k with z | p
    · omega
    · have small : m < 2 * k := by
        rcases Nat.lt_or_ge m (2 * k) with l | l
        · exact l
        · have a := Nat.mul_le_mul l l
          have b : 2 * k * (2 * k) = 4 * (k * k) := by rw [Nat.mul_mul_mul_comm]
          have : 0 < k * k := Nat.mul_pos p p
          omega
      have z := ih m small k h'
      subst z
      have : 0 < k * k := Nat.mul_pos p p
      omega
theorem root_two : type_of% @«question e5808745bc726750a5033187d6bc4bf1f9c6a48ae68aca6f314997a57347f1ec» := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  cases x with
  | «negative» n => exact absurd hx (by intro h; exact nomatch h)
  | «natural» n =>
  cases y with
  | «negative» n => exact absurd hy (by intro h; exact nomatch h)
  | «natural» m =>
  show «·negated» («·equal_integers» («·times» (.«natural» (n + 1)) (.«natural» (n + 1)))
    («·times» (.«natural» 2) («·times» (.«natural» (m + 1)) (.«natural» (m + 1))))) = .«yes»
  rw [Bridge.negated_eq, Bridge.equal_integers_eq, Bridge.times_eq, Bridge.times_eq, Bridge.times_eq]
  simp only [Bridge.toInt_natural]
  intro h
  exact absurd (descent (n + 1) (m + 1) (by exact_mod_cast h)) (by omega)
