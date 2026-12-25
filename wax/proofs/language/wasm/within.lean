/- An outcome with the height of its derivation, for a proof by induction on a run: what a call or a block runs inside is
   lower than the whole, however long the program runs. -/
import runs
namespace Language.Wasm
open _root_.Wasm

/-- `Ends`, each rule one higher than what it takes. -/
inductive Within : Nat → state → List instr → List instr → state → Outcome → Prop where
  | nil : Within (d + 1) z stack [] z (.values stack)
  | value : instr_is_val value ≠ none → Within d z (stack ++ [value]) rest after outcome → Within (d + 1) z stack (value :: rest) after outcome
  | plain : structured instruction = false → instr_is_val instruction = none → Values taken →
      Step (z, taken ++ [instruction]) (between, given) → Within d between stack (given ++ rest) after outcome →
      Within (d + 1) z (stack ++ taken) (instruction :: rest) after outcome
  | trap : Within (d + 1) z stack (.TRAP :: rest) z .trap
  | thrown : Within (d + 1) z (stack ++ [.REF_EXN_ADDR exception]) (.THROW_REF :: rest) z (.thrown exception)
  | thrown_null : Within (d + 1) z (stack ++ [.REF_NULL_ADDR]) (.THROW_REF :: rest) z .trap
  | branch : Within (d + 1) z stack (.BR label :: rest) z (.branch label stack)
  | returned : Within (d + 1) z stack (.RETURN :: rest) z (.returned stack)
  | tail : Within (d + 1) z stack (.RETURN_CALL_REF type :: rest) z (.tail type stack)
  | label : Within d z [] body between inside → LeavesLabel arity continuation inside given → Within d between stack (given ++ rest) after outcome →
      Within (d + 1) z stack (.LABEL_ arity continuation body :: rest) after outcome
  | handler : Within d z [] body between inside → LeavesHandler between arity catches inside given → Within d between stack (given ++ rest) after outcome →
      Within (d + 1) z stack (.HANDLER_ arity catches body :: rest) after outcome
  | frame : Within d (z.1, own) [] body between inside → LeavesFrame (between.1, z.2) arity inside given →
      Within d (between.1, z.2) stack (given ++ rest) after outcome →
      Within (d + 1) z stack (.FRAME_ arity own body :: rest) after outcome

theorem Within.higher (h : Within low z stack code after outcome) : ∀ {high}, low ≤ high → Within high z stack code after outcome := by
  induction h <;> intro high le <;> obtain ⟨high, rfl⟩ : ∃ n, high = n + 1 := ⟨high - 1, by omega⟩
  case nil => exact .nil
  case value yes _ ih => exact .value yes (ih (by omega))
  case plain a b c step _ ih => exact .plain a b c step (ih (by omega))
  case trap => exact .trap
  case thrown => exact .thrown
  case thrown_null => exact .thrown_null
  case branch => exact .branch
  case returned => exact .returned
  case tail => exact .tail
  case label leaves _ first next => exact .label (first (by omega)) leaves (next (by omega))
  case handler leaves _ first next => exact .handler (first (by omega)) leaves (next (by omega))
  case frame leaves _ first next => exact .frame (first (by omega)) leaves (next (by omega))

/-- Every outcome has a height. -/
theorem Ends.within (h : Ends z stack code after outcome) : ∃ height, Within height z stack code after outcome := by
  induction h
  case nil => exact ⟨1, .nil⟩
  case value yes _ ih => obtain ⟨d, ih⟩ := ih; exact ⟨_, .value yes ih⟩
  case plain a b c step _ ih => obtain ⟨d, ih⟩ := ih; exact ⟨_, .plain a b c step ih⟩
  case trap => exact ⟨1, .trap⟩
  case thrown => exact ⟨1, .thrown⟩
  case thrown_null => exact ⟨1, .thrown_null⟩
  case branch => exact ⟨1, .branch⟩
  case returned => exact ⟨1, .returned⟩
  case tail => exact ⟨1, .tail⟩
  case label leaves _ first next =>
    obtain ⟨a, first⟩ := first; obtain ⟨b, next⟩ := next
    exact ⟨_, .label (first.higher (Nat.le_max_left a b)) leaves (next.higher (Nat.le_max_right a b))⟩
  case handler leaves _ first next =>
    obtain ⟨a, first⟩ := first; obtain ⟨b, next⟩ := next
    exact ⟨_, .handler (first.higher (Nat.le_max_left a b)) leaves (next.higher (Nat.le_max_right a b))⟩
  case frame leaves _ first next =>
    obtain ⟨a, first⟩ := first; obtain ⟨b, next⟩ := next
    exact ⟨_, .frame (first.higher (Nat.le_max_left a b)) leaves (next.higher (Nat.le_max_right a b))⟩
theorem Within.ends (h : Within d z stack code after outcome) : Ends z stack code after outcome := by
  induction h
  case nil => exact .nil
  case value yes _ ih => exact .value yes ih
  case plain a b c step _ ih => exact .plain a b c step ih
  case trap => exact .trap
  case thrown => exact .thrown
  case thrown_null => exact .thrown_null
  case branch => exact .branch
  case returned => exact .returned
  case tail => exact .tail
  case label leaves _ first next => exact .label first leaves next
  case handler leaves _ first next => exact .handler first leaves next
  case frame leaves _ first next => exact .frame first leaves next

theorem values_within (known : Values given) (h : Within d z stack (given ++ rest) after outcome) : Within d z (stack ++ given) rest after outcome := by
  induction given generalizing stack with
  | nil => simpa using h
  | cons first given ih =>
    have is_value := known first (by simp)
    have := ih (stack := stack ++ [first]) (fun v hv => known v (by simp [hv]))
      (by cases h with
        | value _ h => exact h.higher (Nat.le_succ _)
        | plain _ no => exact absurd no is_value
        | _ => simp [instr_is_val] at is_value)
    simpa using this
end Language.Wasm
