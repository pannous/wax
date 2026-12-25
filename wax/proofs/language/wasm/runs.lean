/- What a run of wasm ends in, instruction by instruction, for every run the specification and the host allow: `Moves` is the
   relation of single steps, WasmPi's `Step` and the calls of the host, `Within` gives the outcome of a list of instructions from the stack before it,
   and `ends_of_steps` says each finished run has it, whatever order its steps came in. -/
import hosted
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]

/-- How a list of instructions ends: with a stack, or on its way out of it. -/
inductive Outcome where
  | values (stack : List instr)
  | trap
  | thrown (exception : exnaddr)
  | branch (label : labelidx) (stack : List instr)
  | returned (stack : List instr)
  | tail (type : typeuse) (stack : List instr)

/-- Only values: what stands on the stack, the top last. -/
abbrev Values (stack : List instr) : Prop := ∀ value ∈ stack, instr_is_val value ≠ none

/-- Instructions with a rule of their own in `Within`. -/
def structured : instr → Bool
  | .LABEL_ .. | .FRAME_ .. | .HANDLER_ .. | .TRAP | .BR .. | .RETURN | .RETURN_CALL_REF .. | .THROW_REF => true
  | _ => false

/-- What goes on in place of a block whose inside ended so. -/
inductive LeavesLabel (arity : Nat) (continuation : List instr) : Outcome → List instr → Prop where
  | values : LeavesLabel arity continuation (.values stack) stack
  | trap : LeavesLabel arity continuation .trap [.TRAP]
  | thrown : LeavesLabel arity continuation (.thrown exception) [.REF_EXN_ADDR exception, .THROW_REF]
  | here : taken.length = arity → LeavesLabel arity continuation (.branch 0 (under ++ taken)) (taken ++ continuation)
  | outer : label > 0 → LeavesLabel arity continuation (.branch label stack) (stack ++ [.BR (label - 1)])
  | returned : LeavesLabel arity continuation (.returned stack) (stack ++ [.RETURN])
  | tail : LeavesLabel arity continuation (.tail type stack) (stack ++ [.RETURN_CALL_REF type])

/-- What goes on in place of a handler whose inside ended so. -/
inductive LeavesHandler (z : state) (arity : Nat) : List catch_ → Outcome → List instr → Prop where
  | values : LeavesHandler z arity catches (.values stack) stack
  | trap : LeavesHandler z arity catches .trap [.TRAP]
  | branch : LeavesHandler z arity catches (.branch label stack) (stack ++ [.BR label])
  | returned : LeavesHandler z arity catches (.returned stack) (stack ++ [.RETURN])
  | tail : LeavesHandler z arity catches (.tail type stack) (stack ++ [.RETURN_CALL_REF type])
  /-- an exception is given to the first catch of its tag, by the rules of `throw_ref` at a handler -/
  | thrown : Step_read (z, [.HANDLER_ arity catches [.REF_EXN_ADDR exception, .THROW_REF]]) after →
      LeavesHandler z arity catches (.thrown exception) after

/-- What goes on in place of a call whose body ended so. -/
inductive LeavesFrame (z : state) (arity : Nat) : Outcome → List instr → Prop where
  | values : stack.length = arity → LeavesFrame z arity (.values stack) stack
  | trap : LeavesFrame z arity .trap [.TRAP]
  | thrown : LeavesFrame z arity (.thrown exception) [.REF_EXN_ADDR exception, .THROW_REF]
  | returned : results.length = arity → LeavesFrame z arity (.returned (under ++ results)) results
  | tail_null : LeavesFrame z arity (.tail type (under ++ [.REF_NULL_ADDR])) [.TRAP]
  | tail : (funcinst_z z)[address]? = some callee → expanddt callee.TYPE = some (.FUNC parameters results) →
      given.length = parameters.length →
      LeavesFrame z arity (.tail type (under ++ given ++ [.REF_FUNC_ADDR address])) (given ++ [.REF_FUNC_ADDR address, .CALL_REF type])

/-- The outcome of a list of instructions that starts with these values on the stack, and the height of the run: each instruction
    is one higher than what goes on in its place and than what runs inside it, so a proof can go by induction on a run. -/
inductive Within : Nat → state → List instr → List instr → state → Outcome → Prop where
  | nil : Within (d + 1) z stack [] z (.values stack)
  | value : instr_is_val value ≠ none → Within d z (stack ++ [value]) rest after outcome → Within d z stack (value :: rest) after outcome
  /-- an instruction that takes values off the stack and puts instructions in its place -/
  | plain : structured instruction = false → instr_is_val instruction = none → Values taken →
      Moves (z, taken ++ [instruction]) (between, given) → Within d between stack (given ++ rest) after outcome →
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

theorem not_value_structured (h : structured instruction = true) : instr_is_val instruction = none := by
  cases instruction <;> simp_all [structured, instr_is_val]

/-- An exception on the stack is what `throw_ref` throws. -/
theorem thrown_only (h : Within d z (stack ++ [.REF_EXN_ADDR exception]) (.THROW_REF :: rest) after outcome) : after = z ∧ outcome = .thrown exception := by
  generalize same : stack ++ [.REF_EXN_ADDR exception] = whole at h
  cases h with
  | value no => simp [instr_is_val] at no
  | plain no => simp [structured] at no
  | thrown => have := List.append_inj' same rfl; simp_all
  | thrown_null => have := List.append_inj' same rfl; simp_all

/-- A trap is the end of what follows it. -/
theorem trap_only (h : Within d z stack (.TRAP :: rest) after outcome) : after = z ∧ outcome = .trap := by
  cases h with
  | value no => simp [instr_is_val] at no
  | plain no => simp [structured] at no
  | trap => exact ⟨rfl, rfl⟩

theorem values_of (stack : List val) : Values (vals_to_instrs stack) := vals_to_instrs_are_vals stack

/-- Values before the instructions are the stack they start with. -/
theorem before_values (known : Values given) (h : Within d z (stack ++ given) rest after outcome) : Within d z stack (given ++ rest) after outcome := by
  induction given generalizing stack with
  | nil => simpa using h
  | cons first given ih =>
    exact .value (known first (by simp)) (ih (fun v hv => known v (by simp [hv])) (by simpa using h))

/-- And only the stack they start with. -/
theorem values_within (known : Values given) (h : Within d z stack (given ++ rest) after outcome) : Within d z (stack ++ given) rest after outcome := by
  induction given generalizing stack with
  | nil => simpa using h
  | cons first given ih =>
    have is_value := known first (by simp)
    have := ih (stack := stack ++ [first]) (fun v hv => known v (by simp [hv]))
      (by cases h with
        | value _ h => exact h
        | plain _ no => exact absurd no is_value
        | _ => simp [instr_is_val] at is_value)
    simpa using this

/-- The plain rule on instructions written out as values and the instruction that takes them. -/
theorem ends_plain (shape : instructions = taken ++ [instruction]) (known : Values taken) (plain : structured instruction = false)
    (no_value : instr_is_val instruction = none) (step : Moves (z, instructions) (between, given))
    (h : Within d between stack (given ++ rest) after outcome) : Within (d + 1) z stack (instructions ++ rest) after outcome := by
  subst shape
  have := before_values (rest := instruction :: rest) known (.plain (stack := stack) plain no_value known step h)
  simpa using this

theorem ref_value (h : instr_is_ref value = some r) : instr_is_val value ≠ none := by
  intro no; rw [instr_is_ref, no] at h; exact nomatch h

theorem ends_stack (known : Values given) : Within (d + 1) z [] given z (.values given) := by
  have := before_values (z := z) (stack := []) (rest := []) known (.nil (d := d))
  rwa [List.append_nil, List.nil_append] at this

theorem values_nil : Values [] := fun _ member => nomatch member
theorem values_cons (first : instr_is_val value ≠ none) (others : Values stack) : Values (value :: stack) := by
  intro v member; rcases List.mem_cons.mp member with same | inside
  · exact same ▸ first
  · exact others v inside
theorem values_append (first : Values stack) (others : Values more) : Values (stack ++ more) := by
  intro v member; exact (List.mem_append.mp member).elim (first v) (others v)

/-- Closes a case of a step whose left side is some values and one plain instruction. -/
macro "plainly" step:term ", " after:term : tactic => `(tactic| (
  first
    | refine ends_plain (taken := []) rfl ?_ rfl rfl $step $after
    | refine ends_plain (taken := [_]) rfl ?_ rfl rfl $step $after
    | refine ends_plain (taken := [_, _]) rfl ?_ rfl rfl $step $after
    | refine ends_plain (taken := [_, _, _]) rfl ?_ rfl rfl $step $after
    | refine ends_plain (taken := [_, _, _, _]) rfl ?_ rfl rfl $step $after
    | refine ends_plain (taken := [_, _, _, _, _]) rfl ?_ rfl rfl $step $after
    | refine ends_plain (taken := vals_to_instrs _) rfl ?_ rfl rfl $step $after
    | refine ends_plain (taken := vals_to_instrs _ ++ [_]) (List.append_assoc _ [_] [_]).symm ?_ rfl rfl $step $after
  repeat' first
    | exact values_of _
    | exact values_nil
    | exact val_to_instr_is_val _
    | exact ref_value ‹_›
    | (simp [instr_is_val]; done)
    | refine values_cons ?_ ?_
    | refine values_append ?_ ?_))

theorem ends_before_pure (step : Step_pure instructions given) (kept : ¬ Amid Refusal (z, instructions) (z, given)) (h : Within d z stack (given ++ rest) after outcome) :
    Within (d + 1) z stack (instructions ++ rest) after outcome := by
  have whole : Moves (z, instructions) (z, given) := .own (.pure step) kept
  obtain ⟨d, rfl⟩ := h.some
  cases step
  case label_vals known => exact .label (ends_stack known) .values h
  case br_label_zero size zero =>
    subst zero
    refine .label (by simpa using before_values (values_of _) (stack := []) (before_values (values_of _) .branch))
      (.here (by simpa [vals_to_instrs] using size)) ?_
    simpa [← size, List.take_length] using h
  case br_label_succ above =>
    exact .label (by simpa using before_values (rest := .BR _ :: _) (values_of _) (stack := []) .branch) (.outer above) (by simpa using h)
  case br_handler => exact .handler (by simpa using before_values (rest := .BR _ :: _) (values_of _) (stack := []) .branch) .branch (by simpa using h)
  case frame_vals size =>
    exact .frame (ends_stack (values_of _)) (.values (by simpa [vals_to_instrs] using size))
      (by simpa [← size, List.take_length] using h)
  case return_frame size =>
    exact .frame (by simpa using before_values (values_of _) (stack := []) (before_values (values_of _) .returned))
      (.returned (by simpa [vals_to_instrs] using size)) (by simpa [← size, List.take_length] using h)
  case return_label => exact .label (by simpa using before_values (rest := .RETURN :: _) (values_of _) (stack := []) .returned) .returned (by simpa using h)
  case return_handler => exact .handler (by simpa using before_values (rest := .RETURN :: _) (values_of _) (stack := []) .returned) .returned (by simpa using h)
  case handler_vals known => exact .handler (ends_stack known) .values h
  case trap_instrs _ known =>
    obtain ⟨rfl, rfl⟩ := trap_only h
    simpa using before_values (rest := .TRAP :: _) known (stack := stack) .trap
  case trap_label => exact .label .trap .trap h
  case trap_handler => exact .handler .trap .trap h
  case trap_frame => exact .frame .trap .trap h
  all_goals plainly whole, h

theorem ends_before_read (step : Step_read (z, instructions) given) (kept : ¬ Amid Refusal (z, instructions) (z, given)) (h : Within d z stack (given ++ rest) after outcome) :
    Within (d + 1) z stack (instructions ++ rest) after outcome := by
  have whole : Moves (z, instructions) (z, given) := .own (.read step) kept
  obtain ⟨d, rfl⟩ := h.some
  have step' := step
  cases step
  case return_call_ref_label => exact .label (by simpa using before_values (rest := .RETURN_CALL_REF _ :: _) (values_of _) (stack := []) .tail) .tail (by simpa using h)
  case return_call_ref_handler => exact .handler (by simpa using before_values (rest := .RETURN_CALL_REF _ :: _) (values_of _) (stack := []) .tail) .tail (by simpa using h)
  case return_call_ref_frame_null =>
    exact .frame (by simpa using before_values (values_of _) (stack := []) (.value (value := .REF_NULL_ADDR) (by simp [instr_is_val]) .tail)) .tail_null (by simpa using h)
  case return_call_ref_frame_addr type size given callee =>
    rename_i address _ parameters _ _ _ own under held _ yy
    rw [List.take_of_length_le (Nat.le_of_eq given)] at h
    refine .frame (between := (z.1, own)) (inside := .tail yy (vals_to_instrs under ++ vals_to_instrs held ++ [.REF_FUNC_ADDR address]))
      ?_ (.tail callee type (by simp [vals_to_instrs, given, size])) (by simpa using h)
    simpa using before_values (stack := []) (values_of under)
      (before_values (values_of held) (.value (value := .REF_FUNC_ADDR address) (by simp [instr_is_val]) .tail))
  case throw_ref_null =>
    obtain ⟨rfl, rfl⟩ := trap_only h
    exact .value (by simp [instr_is_val]) .thrown_null
  case throw_ref_instrs _ known =>
    cases h with
    | plain _ no => simp [instr_is_val] at no
    | value _ h =>
      obtain ⟨rfl, rfl⟩ := thrown_only h
      simpa using before_values (rest := .REF_EXN_ADDR _ :: .THROW_REF :: _) known (stack := stack) (.value (by simp [instr_is_val]) .thrown)
  case throw_ref_label => exact .label (.value (by simp [instr_is_val]) .thrown) .thrown h
  case throw_ref_frame => exact .frame (.value (by simp [instr_is_val]) .thrown) .thrown h
  case throw_ref_handler_empty => exact .handler (.value (by simp [instr_is_val]) .thrown) (.thrown step') h
  case throw_ref_handler_catch => exact .handler (.value (by simp [instr_is_val]) .thrown) (.thrown step') h
  case throw_ref_handler_catch_ref => exact .handler (.value (by simp [instr_is_val]) .thrown) (.thrown step') h
  case throw_ref_handler_catch_all => exact .handler (.value (by simp [instr_is_val]) .thrown) (.thrown step') h
  case throw_ref_handler_catch_all_ref => exact .handler (.value (by simp [instr_is_val]) .thrown) (.thrown step') h
  case throw_ref_handler_next => exact .handler (.value (by simp [instr_is_val]) .thrown) (.thrown step') h
  all_goals plainly whole, h

/-- A step taken inside of other instructions goes backwards as the step inside does. -/
theorem before_among (known : ∀ value ∈ under, instr_is_val value ≠ none) (ih : ∀ {d stack rest after outcome}, Within d z' stack (inner' ++ rest) after outcome → Within (d + 1) z stack (inner ++ rest) after outcome)
    (h : Within d z' stack (under ++ inner' ++ more ++ rest) after outcome) : Within (d + 1) z stack (under ++ inner ++ more ++ rest) after outcome := by
  simp only [List.append_assoc] at h ⊢
  exact before_values known (ih (values_within known h))
theorem before_label (ih : ∀ {d stack rest after outcome}, Within d z' stack (inner' ++ rest) after outcome → Within (d + 1) z stack (inner ++ rest) after outcome)
    (h : Within d z' stack ([.LABEL_ n again inner'] ++ rest) after outcome) : Within (d + 1) z stack ([.LABEL_ n again inner] ++ rest) after outcome := by
  cases h with
  | value no => simp [instr_is_val] at no
  | plain no => simp [structured] at no
  | label inside leaves h => exact .label (by simpa using ih (stack := []) (rest := []) (by simpa using inside)) leaves (h.higher (Nat.le_succ _))
theorem before_handler (ih : ∀ {d stack rest after outcome}, Within d z' stack (inner' ++ rest) after outcome → Within (d + 1) z stack (inner ++ rest) after outcome)
    (h : Within d z' stack ([.HANDLER_ n catches inner'] ++ rest) after outcome) : Within (d + 1) z stack ([.HANDLER_ n catches inner] ++ rest) after outcome := by
  cases h with
  | value no => simp [instr_is_val] at no
  | plain no => simp [structured] at no
  | handler inside leaves h => exact .handler (by simpa using ih (stack := []) (rest := []) (by simpa using inside)) leaves (h.higher (Nat.le_succ _))
theorem before_frame (ih : ∀ {d stack rest after outcome}, Within d (s', own') stack (inner' ++ rest) after outcome → Within (d + 1) (s, own) stack (inner ++ rest) after outcome)
    (h : Within d (s', outer) stack ([.FRAME_ n own' inner'] ++ rest) after outcome) : Within (d + 1) (s, outer) stack ([.FRAME_ n own inner] ++ rest) after outcome := by
  cases h with
  | value no => simp [instr_is_val] at no
  | plain no => simp [structured] at no
  | frame inside leaves h => exact .frame (by simpa using ih (stack := []) (rest := []) (by simpa using inside)) leaves (h.higher (Nat.le_succ _))

theorem ends_before_own {start next : config} (step : Step start next) : ¬ Amid Refusal start next → ∀ {d stack rest after outcome},
    Within d next.1 stack (next.2 ++ rest) after outcome → Within (d + 1) start.1 stack (start.2 ++ rest) after outcome := by
  have whole := step
  induction step <;> intro kept d stack rest after outcome h
  case pure step => exact ends_before_pure step kept h
  case read step => exact ends_before_read step kept h
  case ctxt_instrs inner _ known ih => exact before_among known (ih inner fun refused => kept (.among refused known)) h
  case ctxt_label inner ih => exact before_label (ih inner fun refused => kept (.label refused)) h
  case ctxt_handler inner ih => exact before_handler (ih inner fun refused => kept (.handler refused)) h
  case ctxt_frame inner ih => exact before_frame (ih inner fun refused => kept (.frame refused)) h
  all_goals
    have whole := Moves.own whole kept
    plainly whole, h
theorem ends_before_host {start next : config} (call : Amid HostCall start next) : ∀ {d stack rest after outcome},
    Within d next.1 stack (next.2 ++ rest) after outcome → Within (d + 1) start.1 stack (start.2 ++ rest) after outcome := by
  induction call <;> intro d stack rest after outcome h
  case here call =>
    have whole := Moves.host (.here call)
    cases call <;> plainly whole, h
  case among known ih => exact before_among known ih h
  case label ih => exact before_label ih h
  case handler ih => exact before_handler ih h
  case frame ih => exact before_frame ih h
/-- One step backwards: what the instructions after a step end in, those before it end in. -/
theorem ends_before {start next : config} (step : Moves start next) (h : Within d next.1 stack (next.2 ++ rest) after outcome) : Within (d + 1) start.1 stack (start.2 ++ rest) after outcome := by
  cases step with
  | own step kept => exact ends_before_own step kept h
  | host call => exact ends_before_host call h

/-- A finished run's instructions, read as its outcome. -/
def finished : result → Outcome
  | .VALS stack => .values (vals_to_instrs stack.reverse)
  | .THROW_REF exception => .thrown exception
  | .TRAP => .trap

/-- A run of this many steps. -/
inductive Takes : Nat → config → config → Prop where
  | none : Takes 0 start start
  | step : Moves start next → Takes n next stop → Takes (n + 1) start stop

/-- Every run that finishes, whatever the order of its steps, has the outcome `Within` gives, no higher
    than its steps are many. -/
theorem ends_of_steps (run : Takes n start stop) : ∀ {result}, stop.2 = result_to_instrs result → Within (n + 1) start.1 [] start.2 stop.1 (finished result) := by
  induction run with
  | none =>
    intro result final
    rw [final]
    cases result with
    | VALS stack => exact ends_stack (values_of _)
    | THROW_REF exception => exact .value (by simp [instr_is_val]) .thrown
    | TRAP => exact .trap
  | step step _ ih =>
    intro result final
    simpa using ends_before (rest := []) step (by simpa using ih final)

end Language.Wasm
