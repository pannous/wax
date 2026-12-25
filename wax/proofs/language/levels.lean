/- The checker theorem for universe levels: what wax/kernel/levels.wax computes agrees with the number a level stands
   for once its parameters are given. The functions are the ones `wax verify --lean levels.wax` exports from the
   kernel's own source; `value` below is their meaning (notes/coc-plan.md 6.2), stated here in Lean. -/
namespace Language.Levels

abbrev Level := wax "Level"
abbrev Answer := wax "bool"
abbrev Text := wax "text"
noncomputable abbrev isZero : Level → Answer := wax "is_zero (Level) -> bool"
noncomputable abbrev neverZero : Level → Answer := wax "never_zero (Level) -> bool"
noncomputable abbrev simplified : Level → Level := wax "simplified (Level) -> Level"
noncomputable abbrev imaxDecided : Level → Level → Level := wax "imax_decided (Level, Level) -> Level"
noncomputable abbrev imaxLevel : Level → Level → Level := wax "imax_level (Level, Level) -> Level"

/-- The larger of two numbers, 0 where the second is 0. -/
def imax (left right : Nat) : Nat := if right = 0 then 0 else max left right

/-- The number a level stands for, its parameters given. -/
noncomputable def value (given : Text → Nat) (level : Level) : Nat := by
  induction level with
  | «Zero» => exact 0
  | «Successor» _ of => exact of + 1
  | «Max» _ _ left right => exact max left right
  | «Imax» _ _ left right => exact imax left right
  | «Parameter» name => exact given name

/-- wax's `and`, `or` and `if`, as the exported bodies hold them. -/
theorem yes_or_no (answer : Answer) : answer = .«yes» ∨ answer = .«no» := by cases answer <;> simp

theorem isZero_sound (given : Text → Nat) (level : Level) (h : isZero level = .«yes») : value given level = 0 := by
  induction level with
  | «Zero» => rfl
  | «Successor» of _ => cases h
  | «Max» left right hl hr =>
    rcases yes_or_no (isZero left) with l | l
    · have r : isZero right = .«yes» := by
        rcases yes_or_no (isZero right) with r | r
        · exact r
        · have e : isZero (.«Max» left right) = @«Wax».«bool».rec (fun _ => Answer) .«no» (isZero right) (isZero left) := rfl
          rw [e, l] at h; exact h
      show max (value given left) (value given right) = 0
      rw [hl l, hr r]; rfl
    · have e : isZero (.«Max» left right) = @«Wax».«bool».rec (fun _ => Answer) .«no» (isZero right) (isZero left) := rfl
      rw [e, l] at h; cases h
  | «Imax» left right _ hr =>
    show imax (value given left) (value given right) = 0
    rw [hr h]; rfl
  | «Parameter» name => cases h

theorem neverZero_sound (given : Text → Nat) (level : Level) (h : neverZero level = .«yes») : value given level ≠ 0 := by
  induction level with
  | «Zero» => cases h
  | «Successor» of _ => exact Nat.succ_ne_zero _
  | «Max» left right hl hr =>
    have e : neverZero (.«Max» left right) = @«Wax».«bool».rec (fun _ => Answer) (neverZero right) .«yes» (neverZero left) := rfl
    show max (value given left) (value given right) ≠ 0
    rcases yes_or_no (neverZero left) with l | l
    · have := hl l; omega
    · rw [e, l] at h; have := hr h; omega
  | «Imax» left right _ hr =>
    have := hr h
    show imax (value given left) (value given right) ≠ 0
    unfold imax; split <;> omega
  | «Parameter» name => cases h

theorem imaxDecided_value (given : Text → Nat) (left right : Level) :
    value given (imaxDecided left right) = imax (value given left) (value given right) := by
  have e : imaxDecided left right = @«Wax».«bool».rec (fun _ => Level)
      (@«Wax».«bool».rec (fun _ => Level) (.«Imax» left right) (.«Max» left right) (neverZero right))
      .«Zero» (isZero right) := rfl
  rcases yes_or_no (isZero right) with z | z
  · rw [e, z, isZero_sound given right z]; rfl
  · rcases yes_or_no (neverZero right) with n | n
    · rw [e, z, n]
      have := neverZero_sound given right n
      show max (value given left) (value given right) = imax _ _
      simp [imax, this]
    · rw [e, z, n]; rfl

/-- Simplifying a level keeps the number it stands for, whatever its parameters are given. -/
theorem simplified_value (given : Text → Nat) (level : Level) : value given (simplified level) = value given level := by
  induction level with
  | «Zero» => rfl
  | «Successor» of h => exact congrArg (· + 1) h
  | «Max» left right hl hr =>
    show max (value given (simplified left)) (value given (simplified right)) = max (value given left) (value given right)
    rw [hl, hr]
  | «Imax» left right hl hr =>
    show value given (imaxDecided (simplified left) (simplified right)) = imax (value given left) (value given right)
    rw [imaxDecided_value, hl, hr]
  | «Parameter» name => rfl

/-- The level the kernel gives a function type is the imax of its domain's and its result's. -/
theorem imaxLevel_value (given : Text → Nat) (domain result : Level) :
    value given (imaxLevel domain result) = imax (value given domain) (value given result) := by
  show value given (imaxDecided (simplified domain) (simplified result)) = _
  rw [imaxDecided_value, simplified_value, simplified_value]

#print axioms isZero_sound
#print axioms neverZero_sound
#print axioms simplified_value
#print axioms imaxLevel_value
end Language.Levels
