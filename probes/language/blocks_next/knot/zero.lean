/- Whether a level is zero, whatever is put for its parameters, and a level made simpler. -/
import changing
import rules
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The level is zero: no part of it that counts is a successor or a parameter. -/
def Level.isZero : Level → Bool
  | .zero => true
  | .successor _ | .parameter _ => false
  | .max left right => left.isZero && right.isZero
  | .imax _ right => right.isZero
theorem Level.one_or_zero (level : Level) : (level.isZero = true → ∀ given, level.value given = 0) ∧ (level.isZero = false → level.value (fun _ => 1) ≠ 0) := by
  induction level with
  | zero | successor | parameter => simp [isZero, value]
  | max left right ih jh =>
    simp only [isZero, value, Bool.and_eq_true, Bool.and_eq_false_iff]
    refine ⟨fun ⟨a, b⟩ given => by rw [ih.1 a, jh.1 b]; rfl, fun is => ?_⟩
    rcases is with a | b
    · exact fun none => ih.2 a (Nat.le_zero.mp (none ▸ Nat.le_max_left _ _))
    · exact fun none => jh.2 b (Nat.le_zero.mp (none ▸ Nat.le_max_right _ _))
  | imax left right _ jh =>
    simp only [isZero, value]
    exact ⟨fun b given => by simp [jh.1 b], fun b => by rw [ite_eq_right (jh.2 b)]; exact fun none => jh.2 b (Nat.le_zero.mp (none ▸ Nat.le_max_right _ _))⟩
theorem Level.zero_is (level : Level) : level.isZero = true ↔ level.Same .zero := by
  refine ⟨fun is given => level.one_or_zero.1 is given, fun same => ?_⟩
  cases is : level.isZero with
  | true => rfl
  | false => exact absurd (same fun _ => 1) (level.one_or_zero.2 is)
theorem is_zero_is (level : Level) : Gives exported (key% "is_zero (Level) -> bool") [level.held] (.truth level.isZero) := by
  induction level with
  | zero | successor | parameter => word_does [Level.held, Level.isZero]
  | max left right ih jh => word_does [Level.held, Level.isZero, ↓ih.calls, ↓jh.calls]; cases left.isZero <;> simp
  | imax left right ih jh => word_does [Level.held, Level.isZero, ↓jh.calls]
theorem never_zero_is (level : Level) : ∃ never, Gives exported (key% "never_zero (Level) -> bool") [level.held] (.truth never) ∧ (never = true → ∀ given, level.value given ≠ 0) := by
  induction level with
  | zero | parameter => exact ⟨false, by word_does [Level.held], by nofun⟩
  | successor => exact ⟨true, by word_does [Level.held], fun _ _ => by simp [Level.value]⟩
  | max left right ih jh =>
    obtain ⟨a, hx, one⟩ := ih; obtain ⟨b, hy, other⟩ := jh
    refine ⟨a || b, by word_does [Level.held, ↓hx.calls, ↓hy.calls]; cases a <;> simp, fun is given => ?_⟩
    rcases Bool.or_eq_true_iff.mp is with is | is
    · exact fun none => one is given (Nat.le_zero.mp (none ▸ Nat.le_max_left _ _))
    · exact fun none => other is given (Nat.le_zero.mp (none ▸ Nat.le_max_right _ _))
  | imax left right ih jh =>
    obtain ⟨b, hy, other⟩ := jh
    exact ⟨b, by word_does [Level.held, ↓hy.calls], fun is given => by have := other is given; simp only [Level.value]; rw [ite_eq_right this]; exact fun none => this (Nat.le_zero.mp (none ▸ Nat.le_max_right _ _))⟩
theorem imax_decided_is (left right : Level) : ∃ level : Level, Gives exported (key% "imax_decided (Level, Level) -> Level") [left.held, right.held] level.held ∧ level.Same (.imax left right) := by
  obtain ⟨never, is, means⟩ := never_zero_is right
  cases zero : right.isZero
  · cases never
    · exact ⟨.imax left right, by word_does [↓(is_zero_is _).calls, zero, ↓is.calls, Level.held], fun _ => rfl⟩
    · exact ⟨.max left right, by word_does [↓(is_zero_is _).calls, zero, ↓is.calls, Level.held], fun given => by simp [Level.value, means rfl given]⟩
  · exact ⟨.zero, by word_does [↓(is_zero_is _).calls, zero, Level.held], fun given => by simp [Level.value, right.one_or_zero.1 zero given]⟩
/-- A level made simpler has the same value whatever is put for its parameters. -/
theorem simplified_is (level : Level) : ∃ simple : Level, Gives exported (key% "simplified (Level) -> Level") [level.held] simple.held ∧ simple.Same level := by
  induction level with
  | zero => exact ⟨.zero, by word_does [Level.held], fun _ => rfl⟩
  | parameter name => exact ⟨.parameter name, by word_does [Level.held], fun _ => rfl⟩
  | successor of ih =>
    obtain ⟨simple, is, same⟩ := ih
    exact ⟨.successor simple, by word_does [Level.held, ↓is.calls], fun given => by simp only [Level.value, same given]⟩
  | max left right ih jh =>
    obtain ⟨a, hx, one⟩ := ih; obtain ⟨b, hy, other⟩ := jh
    exact ⟨.max a b, by word_does [Level.held, ↓hx.calls, ↓hy.calls], fun given => by simp only [Level.value, one given, other given]⟩
  | imax left right ih jh =>
    obtain ⟨a, hx, one⟩ := ih; obtain ⟨b, hy, other⟩ := jh
    obtain ⟨level, is, same⟩ := imax_decided_is a b
    exact ⟨level, by word_does [Level.held, ↓hx.calls, ↓hy.calls, ↓is.calls], fun given => by rw [same given]; simp only [Level.value, one given, other given]⟩
rests_on is_zero_is
rests_on simplified_is
end Language.Kernel
