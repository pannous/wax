#!/usr/bin/env python3
"""runs.lean told by heights only: Ends goes, Within takes its place."""
import re
s = open('runs.lean').read(); w = open('within.lean').read()
head, tail = s.split('/-- The outcome of a list of instructions that starts with these values on the stack. -/\n')
old_inductive, tail = tail.split('theorem not_value_structured', 1)
new = w[w.index('inductive Within'):w.index('theorem Within.higher')]
new = new.replace("Within d z (stack ++ [value]) rest after outcome → Within (d + 1) z stack (value :: rest)", "Within d z (stack ++ [value]) rest after outcome → Within d z stack (value :: rest)")
new = new.replace("  | plain :", "  /-- an instruction that takes values off the stack and puts instructions in its place -/\n  | plain :")
new = "/-- The outcome of a list of instructions that starts with these values on the stack, and the height of the run: each instruction\n    is one higher than what goes on in its place and than what runs inside it, so a proof can go by induction on a run. -/\n" + new
higher = '''theorem Within.higher (h : Within low z stack code after outcome) : ∀ {high}, low ≤ high → Within high z stack code after outcome := by
  induction h <;> intro high le
  case value yes _ ih => exact .value yes (ih le)
  all_goals obtain ⟨high, rfl⟩ : ∃ n, high = n + 1 := ⟨high - 1, by omega⟩
  case nil => exact .nil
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
/-- No run is of height 0. -/
theorem Within.some (h : Within d z stack code after outcome) : ∃ n, d = n + 1 := by
  induction h with
  | value _ _ ih => exact ih
  | _ => exact ⟨_, rfl⟩

'''
tail = 'theorem not_value_structured' + tail
tail = re.sub(r'\bEnds ', 'Within d ', tail)
tail = tail.replace('ends_values', 'before_values').replace('values_ends', 'values_within')
# the step lemmas: one higher
def lift(name, text):
    i = text.index('theorem ' + name); j = text.index(':= by', i)
    k = text.rindex('Within d', i, j)
    return text[:k] + 'Within (d + 1)' + text[k+8:]
for n in ('ends_plain','ends_before_pure','ends_before_read','ends_before '): tail = lift(n, tail)
tail = tail.replace('theorem ends_stack (known : Values given) : Within d z', 'theorem ends_stack (known : Values given) : Within (d + 1) z')
tail = tail.replace('    Within d z stack (instructions ++ rest) after outcome := by\n  have whole : Step (z, instructions) (z, given) := .pure step\n', '    Within d z stack (instructions ++ rest) after outcome := by\n  have whole : Step (z, instructions) (z, given) := .pure step\n')
open('runs.lean','w').write(head + new.rstrip() + '\n\n' + higher + tail)
