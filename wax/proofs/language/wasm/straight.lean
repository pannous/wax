/- Code without jumps or calls computes its result: a function runs it on the locals and the stack, and every run the
   specification allows goes on where that function ends. -/
import instructions
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false

abbrev Locals := Array (Option val)
/-- The stack as instructions, its top last; a list of values here has its top first. -/
def pushed (stack : List val) : List instr := vals_to_instrs stack.reverse

@[simp] theorem pushed_cons : pushed (value :: stack) = pushed stack ++ [val_to_instr value] := by simp [pushed, vals_to_instrs]
@[simp] theorem pushed_nil : pushed [] = [] := rfl

abbrev number (n : numval) : val := .num (.CONST n)

/-- Runs code of numbers and locals; `none` where another instruction stands or the code could trap. -/
def straight (locals : Locals) (stack : List val) : List instr → Option (Locals × List val)
  | [] => some (locals, stack)
  | .LOCAL_GET x :: rest => match locals[x.toNat]? with
    | some (some value) => straight locals (value :: stack) rest
    | _ => none
  | .LOCAL_SET x :: rest => match stack with
    | value :: stack => if x.toNat < locals.size then straight (locals.set! x.toNat (some value)) stack rest else none
    | [] => none
  | .LOCAL_TEE x :: rest => match stack with
    | value :: stack => if x.toNat < locals.size then straight (locals.set! x.toNat (some value)) (value :: stack) rest else none
    | [] => none
  | .DROP :: rest => match stack with
    | _ :: stack => straight locals stack rest
    | [] => none
  | .CONST n :: rest => straight locals (number n :: stack) rest
  | .BINOP type operation :: rest => match stack with
    | .num (.CONST b) :: .num (.CONST a) :: stack => match binopTyped type operation a b with
      | [result] => straight locals (number result :: stack) rest
      | _ => none
    | _ => none
  | .RELOP type operation :: rest => match stack with
    | .num (.CONST b) :: .num (.CONST a) :: stack => straight locals (number (.I32 (relopTyped type operation a b)) :: stack) rest
    | _ => none
  | .TESTOP type operation :: rest => match stack with
    | .num (.CONST a) :: stack => straight locals (number (.I32 (itestopTyped type operation a)) :: stack) rest
    | _ => none
  | .NOP :: rest => straight locals stack rest
  | _ => none

theorem one_value (h : val_to_instr one = val_to_instr other) : one = other := by
  have known (value : val) : instr_is_val (val_to_instr value) = some value := by
    cases value with
    | num n => cases n; rfl
    | vec v => cases v; rfl
    | ref r => rw [val_to_instr_ref, ref_to_instr_is_val]
  exact Option.some.inj (by rw [← known one, ← known other, h])

theorem last_two {stack under : List instr} (h : stack ++ [a] ++ [b] = under ++ [c, d]) : stack = under ∧ a = c ∧ b = d := by
  have := List.append_inj' (show stack ++ [a, b] = under ++ [c, d] by simpa using h) rfl
  simp_all

theorem straight_ends {store : store} {m : moduleinst} : ∀ {code : List instr} {locals : Locals} {stack : List val}, straight locals stack code = some (locals', stack') →
    Within d (store, ⟨locals, m⟩) (pushed stack) (code ++ rest) after outcome → Within d (store, ⟨locals', m⟩) (pushed stack') rest after outcome := by
  intro code
  induction code with
  | nil => intro _ _ runs h; simp only [straight, Option.some.injEq, Prod.mk.injEq] at runs; obtain ⟨rfl, rfl⟩ := runs; exact h
  | cons first code ih =>
    intro locals stack runs h
    unfold straight at runs
    split at runs
    · simp_all
    · rename_i x rest same; cases same
      split at runs; rotate_left; · cases runs
      rename_i value found
      obtain ⟨under, held, between, given, shape, ⟨got, known, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
      cases (found.symm.trans known)
      rw [List.append_nil] at shape
      exact ih runs (by rw [pushed_cons, shape]; exact values_within (values_cons (val_to_instr_is_val _) values_nil) h)
    · rename_i x rest same; cases same
      split at runs; rotate_left; · cases runs
      rename_i value stack
      split at runs; rotate_left; · cases runs
      rename_i inside
      obtain ⟨under, held, between, given, shape, ⟨got, set, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
      rw [pushed_cons] at shape
      obtain ⟨below, same⟩ := List.append_inj' shape rfl
      cases one_value (List.singleton_inj.mp same)
      simp only [with_local, guard, inside, ite_true] at set
      cases set
      exact ih runs (by rw [below]; exact h)
    · rename_i x rest same; cases same
      split at runs; rotate_left; · cases runs
      rename_i value stack
      split at runs; rotate_left; · cases runs
      rename_i inside
      obtain ⟨under, held, between, given, shape, ⟨got, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
      rw [pushed_cons] at shape
      obtain ⟨below, same⟩ := List.append_inj' shape rfl
      cases one_value (List.singleton_inj.mp same)
      replace h := values_within (given := [val_to_instr value, val_to_instr value]) (values_cons (val_to_instr_is_val _) (values_cons (val_to_instr_is_val _) values_nil)) h
      obtain ⟨under', held, between, given, shape', ⟨got, set, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
      rw [List.append_cons] at shape'
      obtain ⟨below', same'⟩ := List.append_inj' shape' rfl
      cases one_value (List.singleton_inj.mp same')
      simp only [with_local, guard, inside, ite_true] at set
      cases set
      exact ih runs (by rw [pushed_cons, below, below']; exact h)
    · rename_i rest same; cases same
      split at runs; rotate_left; · cases runs
      rename_i value stack
      obtain ⟨under, held, between, given, shape, ⟨got, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
      rw [pushed_cons] at shape
      obtain ⟨below, same⟩ := List.append_inj' shape rfl
      exact ih runs (by rw [below]; exact h)
    · rename_i n rest same; cases same
      exact ih runs (by rw [pushed_cons]; exact values_within (given := [.CONST n]) (values_cons (by simp [instr_is_val]) values_nil) h)
    · rename_i type operation rest same; cases same
      split at runs; rotate_left; · cases runs
      rename_i b a stack
      split at runs; rotate_left; · cases runs
      rename_i result only
      obtain ⟨under, held, between, given, shape, ⟨a', b', rfl, rfl, gives⟩, h⟩ := follows.ends rfl rfl h
      rw [pushed_cons, pushed_cons] at shape
      obtain ⟨below, one, two⟩ := last_two shape
      cases one; cases two
      rw [only] at gives
      simp only [List.mem_singleton, exists_eq_left, List.cons_ne_nil, false_and, or_false] at gives
      subst gives
      exact ih runs (by rw [pushed_cons, below]; exact values_within (given := [.CONST result]) (values_cons (by simp [instr_is_val]) values_nil) h)
    · rename_i type operation rest same; cases same
      split at runs; rotate_left; · cases runs
      rename_i b a stack
      obtain ⟨under, held, between, given, shape, ⟨a', b', rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
      rw [pushed_cons, pushed_cons] at shape
      obtain ⟨below, one, two⟩ := last_two shape
      cases one; cases two
      exact ih runs (by rw [pushed_cons, below]; exact values_within (given := [.CONST _]) (values_cons (by simp [instr_is_val]) values_nil) h)
    · rename_i type operation rest same; cases same
      split at runs; rotate_left; · cases runs
      rename_i a stack
      obtain ⟨under, held, between, given, shape, ⟨a', rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
      rw [pushed_cons] at shape
      obtain ⟨below, same⟩ := List.append_inj' shape rfl
      cases same
      exact ih runs (by rw [pushed_cons, below]; exact values_within (given := [.CONST _]) (values_cons (by simp [instr_is_val]) values_nil) h)
    · rename_i rest same; cases same
      obtain ⟨under, held, between, given, shape, ⟨rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
      rw [List.append_nil] at shape
      exact ih runs (by rw [shape]; exact h)
    · cases runs

/-- The stack an outcome holds. -/
def Outcome.stack : Outcome → List instr
  | .values stack | .branch _ stack | .returned stack | .tail _ stack => stack
  | .trap | .thrown _ => []

/-- What a run ends with on its stack are values, where it started with values. -/
theorem kept_values (h : Within d z stack code after outcome) : Values stack → Values outcome.stack := by
  induction h with
  | value yes _ ih => exact fun known => ih (values_append known (values_cons yes values_nil))
  | plain _ _ _ _ _ ih => exact fun known => ih fun v member => known v (by simp [member])
  | nil | branch | returned | tail => exact id
  | label _ _ _ _ ih | handler _ _ _ _ ih | frame _ _ _ _ ih => exact ih
  | _ => exact fun _ => values_nil

/-- A block's inside ends on its own stack, and what it leaves runs on; both are lower than the block. -/
theorem label_ends (h : Within d z stack (.LABEL_ arity continuation body :: rest) after outcome) :
    ∃ lower between inside given, lower < d ∧ Within lower z [] body between inside ∧ LeavesLabel arity continuation inside given ∧ Within lower between stack (given ++ rest) after outcome := by
  cases h with
  | label body leaves h => exact ⟨_, _, _, _, Nat.lt_succ_self _, body, leaves, h⟩
  | value yes => exact absurd rfl yes
  | plain no => exact nomatch no

/-- And so does the inside of a handler, which may take what is thrown there. -/
theorem handler_ends (h : Within d z stack (.HANDLER_ arity catches body :: rest) after outcome) :
    ∃ lower between inside given, lower < d ∧ Within lower z [] body between inside ∧ LeavesHandler between arity catches inside given ∧ Within lower between stack (given ++ rest) after outcome := by
  cases h with
  | handler body leaves h => exact ⟨_, _, _, _, Nat.lt_succ_self _, body, leaves, h⟩
  | value yes => exact absurd rfl yes
  | plain no => exact nomatch no
/-- So does a function's body, in its own frame; it and what runs on are lower than the call. -/
theorem frame_ends (h : Within d z stack (.FRAME_ arity own body :: rest) after outcome) :
    ∃ lower between inside given, lower < d ∧ Within lower (z.1, own) [] body between inside ∧ LeavesFrame (between.1, z.2) arity inside given ∧ Within lower (between.1, z.2) stack (given ++ rest) after outcome := by
  cases h with
  | frame body leaves h => exact ⟨_, _, _, _, Nat.lt_succ_self _, body, leaves, h⟩
  | value yes => exact absurd rfl yes
  | plain no => exact nomatch no

/-- A block with nothing on the stack runs its body under its label, whatever its type. -/
theorem open_block_ends {z : state} (h : Within d z [] (.BLOCK type body :: rest) after outcome) :
    ∃ lower between inside given arity, lower < d ∧ Within lower z [] body between inside ∧ LeavesLabel arity [] inside given ∧ Within lower between [] (given ++ rest) after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨values, takes, gives, _, _, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  obtain ⟨rfl, none_⟩ := List.append_eq_nil_iff.mp shape.symm
  rw [none_] at h
  obtain ⟨_, _, _, _, less, body, leaves, h⟩ := label_ends h
  exact ⟨_, _, _, _, _, less, body, leaves, h⟩
/-- A block that catches runs its body under its label and its handler. -/
theorem try_ends {z : state} (h : Within d z [] (.TRY_TABLE type catches body :: rest) after outcome) :
    ∃ lower between inside given arity, lower < d ∧ Within lower z [] [.LABEL_ arity [] body] between inside ∧ LeavesHandler between arity catches inside given ∧ Within lower between [] (given ++ rest) after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨values, takes, gives, _, _, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  obtain ⟨rfl, none_⟩ := List.append_eq_nil_iff.mp shape.symm
  rw [none_] at h
  obtain ⟨_, _, _, _, less, body, leaves, h⟩ := handler_ends h
  exact ⟨_, _, _, _, _, less, body, leaves, h⟩
/-- A block of no parameters runs its body under its label. -/
theorem block_ends {z : state} (h : Within d z stack (.BLOCK (._RESULT type) body :: rest) after outcome) :
    ∃ lower between inside given, lower < d ∧ Within lower z [] body between inside ∧ LeavesLabel type.toList.length [] inside given ∧
      Within lower between stack (given ++ rest) after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨values, takes, gives, type, size, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  simp only [blocktype_, Option.some.injEq, Prod.mk.injEq] at type
  obtain ⟨rfl, rfl⟩ := type
  cases List.length_eq_zero_iff.mp size
  simp only [vals_to_instrs, List.map_nil, List.append_nil, List.nil_append] at shape h
  subst shape
  exact label_ends h
/-- So does a loop; a jump to its label is one more round. -/
theorem loop_ends {z : state} (h : Within d z stack (.LOOP (._RESULT type) body :: rest) after outcome) :
    ∃ lower between inside given, lower < d ∧ Within lower z [] body between inside ∧ LeavesLabel 0 [.LOOP (._RESULT type) body] inside given ∧
      Within lower between stack (given ++ rest) after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨values, takes, gives, type, size, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  simp only [blocktype_, Option.some.injEq, Prod.mk.injEq] at type
  obtain ⟨rfl, rfl⟩ := type
  cases List.length_eq_zero_iff.mp size
  simp only [vals_to_instrs, List.map_nil, List.append_nil, List.nil_append] at shape h
  subst shape
  exact label_ends h

/-- A choice runs one of its arms, which ends on its own stack, and what it leaves runs on. -/
theorem choice_ends {store : store} {m : moduleinst} {stack : List val} (h : Within d (store, ⟨locals, m⟩) (pushed (number (.I32 c) :: stack)) (.IF (._RESULT type) yes no :: rest) after outcome) :
    ∃ between inside given, Within d (store, ⟨locals, m⟩) [] (if c = 0 then no else yes) between inside ∧
      LeavesLabel type.toList.length [] inside given ∧ Within d between (pushed stack) (given ++ rest) after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨c', rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  obtain ⟨_, _, _, _, less, body, leaves, h⟩ := block_ends h
  exact ⟨_, _, _, body.higher (Nat.le_of_lt less), leaves, h.higher (Nat.le_of_lt less)⟩

theorem pushed_append {stack : List val} : pushed (vs ++ stack) = pushed stack ++ pushed vs := by simp [pushed, vals_to_instrs]
theorem pushed_values : Values (pushed vs) := values_of _
theorem pushed_one (h : pushed one = pushed other) : one = other := List.reverse_inj.mp ((List.map_inj_right fun _ _ => one_value).mp h)
theorem pushed_size : (pushed vs).length = vs.length := by simp [pushed, vals_to_instrs]

theorem ends_done (h : Within d z stack [] after outcome) : after = z ∧ outcome = .values stack := by cases h; exact ⟨rfl, rfl⟩
theorem ends_tail (h : Within d z stack (.RETURN_CALL_REF type :: rest) after outcome) : after = z ∧ outcome = .tail type stack := by
  cases h with
  | tail => exact ⟨rfl, rfl⟩
  | value yes => exact absurd rfl yes
  | plain no => exact nomatch no
theorem ends_branch (h : Within d z stack (.BR label :: rest) after outcome) : after = z ∧ outcome = .branch label stack := by
  cases h with
  | branch => exact ⟨rfl, rfl⟩
  | value yes => exact absurd rfl yes
  | plain no => exact nomatch no
theorem ends_returned (h : Within d z stack (.RETURN :: rest) after outcome) : after = z ∧ outcome = .returned stack := by
  cases h with
  | returned => exact ⟨rfl, rfl⟩
  | value yes => exact absurd rfl yes
  | plain no => exact nomatch no
/-- A jump to a loop's own label is one more round. -/
theorem leaves_here (h : LeavesLabel 0 continuation (.branch 0 []) given) : given = continuation := by
  generalize none_ : ([] : List instr) = stack at h
  cases h with
  | here none => obtain ⟨_, rfl⟩ := List.append_eq_nil_iff.mp none_.symm; rfl
  | outer more => exact absurd more (by decide)
/-- A jump taken where the condition holds. -/
theorem jump_ends {z : state} {stack : List val} (h : Within d z (pushed (number (.I32 c) :: stack)) (.BR_IF label :: rest) after outcome) :
    if c = 0 then Within d z (pushed stack) rest after outcome else after = z ∧ outcome = .branch label (pushed stack) := by
  obtain ⟨under, held, between, given, shape, ⟨c', rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  split
  · simpa [*] using h
  · next no => rw [ite_eq_right no] at h; exact ends_branch h
theorem ends_thrown (h : Within d z stack (.REF_EXN_ADDR exception :: .THROW_REF :: rest) after outcome) : after = z ∧ outcome = .thrown exception :=
  thrown_only (values_within (given := [.REF_EXN_ADDR exception]) (rest := .THROW_REF :: rest) (values_cons (by simp [instr_is_val]) values_nil) h)
theorem ends_trap (h : Within d z stack (.TRAP :: rest) after outcome) : after = z ∧ outcome = .trap := trap_only h

/-- A call of a function by its place is a call of the function there. -/
theorem call_reference {store : store} {m : moduleinst} (known : m.FUNCS[x.toNat]? = some address)
    (h : Within d (store, ⟨locals, m⟩) stack (.CALL x :: rest) after outcome) : ∃ type, Within d (store, ⟨locals, m⟩) (stack ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨address', callee', known', found, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  cases known.symm.trans known'
  rw [List.append_nil] at shape; subst shape
  exact ⟨_, values_within (given := [.REF_FUNC_ADDR address]) (rest := .CALL_REF _ :: rest) (values_cons (by simp [instr_is_val]) values_nil) h⟩
/-- A call in place of the running function ends its body, with the function and its arguments on the stack. -/
theorem return_call_ends {store : store} {m : moduleinst} (known : m.FUNCS[x.toNat]? = some address)
    (h : Within d (store, ⟨locals, m⟩) stack (.RETURN_CALL x :: rest) after outcome) : after = (store, ⟨locals, m⟩) ∧ ∃ type, outcome = .tail type (stack ++ [.REF_FUNC_ADDR address]) := by
  obtain ⟨under, held, between, given, shape, ⟨address', callee', known', found, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  cases known.symm.trans known'
  rw [List.append_nil] at shape; subst shape
  obtain ⟨there, is⟩ := ends_tail (values_within (given := [.REF_FUNC_ADDR address]) (rest := .RETURN_CALL_REF _ :: rest) (values_cons (by simp [instr_is_val]) values_nil) h)
  exact ⟨there, _, is⟩

/-- A call of the host's is one of a function that no module wrote. -/
theorem host_called (call : HostCall (z, held ++ [.CALL_REF type]) next) :
    ∃ before address callee, held = before ++ [.REF_FUNC_ADDR address] ∧ z.1.FUNCS[address]? = some callee ∧ callee.CODE = .host () := by
  generalize same : held ++ [instr.CALL_REF type] = instructions at call
  cases call with
  | write host => obtain ⟨_, callee, found, code⟩ := host; exact ⟨[_, _, _, _], _, callee, (List.append_inj' (same.trans (List.append_assoc [_, _, _, _] [_] [_]).symm) rfl).1, found, code⟩
  | exit host => obtain ⟨_, callee, found, code⟩ := host; exact ⟨[_], _, callee, (List.append_inj' (same.trans (List.append_assoc [_] [_] [_]).symm) rfl).1, found, code⟩

/-- A function called with these arguments: its body runs in its own frame, lower than the call; where it traps the call does,
    where it ends or returns with values they stand in the call's place, and where it ends in another call that one runs there, lower too. -/
theorem reference_ends {store : store} {own : frame} {under : List instr} {arguments : List val} (callee_known : store.FUNCS[address]? = some callee)
    (type_known : expanddt callee.TYPE = some (.FUNC takes gives)) (code_known : callee.CODE = .wasm ⟨place, declared, code⟩) (size : arguments.length = takes.length)
    (h : Within d (store, own) (under ++ vals_to_instrs arguments ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome) :
    ∃ lower between inside, lower < d ∧
      Within lower (store, { LOCALS := (arguments.map some ++ declared.map fun l => default_val l.t).toArray, MODULE := callee.MODULE }) [] code between inside ∧
      (inside = .trap ∨ (∃ exception, inside = .thrown exception) → after = (between.1, own) ∧ outcome = inside) ∧
      (∀ vs, vs.length = gives.length → (inside = .values (pushed vs) ∨ ∃ below, inside = .returned (below ++ pushed vs)) → Within lower (between.1, own) (under ++ pushed vs) rest after outcome) ∧
      (∀ type below vs address' callee' takes' gives', inside = .tail type (below ++ pushed vs ++ [.REF_FUNC_ADDR address']) → between.1.FUNCS[address']? = some callee' →
        expanddt callee'.TYPE = some (.FUNC takes' gives') → vs.length = takes'.length →
        Within lower (between.1, own) (under ++ pushed vs ++ [.REF_FUNC_ADDR address']) (.CALL_REF type :: rest) after outcome) := by
  obtain ⟨under', held, between, given, shape, call | ⟨rfl, none | ⟨values, address', callee', takes', gives', place, locals', code, found, type, body, size', rfl, rfl⟩⟩, h⟩ := follows.ends rfl rfl h
  · obtain ⟨before, _, _, rfl, found, code⟩ := host_called call
    rw [← List.append_assoc] at shape
    cases (List.append_inj' shape rfl).2
    cases callee_known.symm.trans found
    cases code_known.symm.trans code
  · obtain ⟨rfl, rfl⟩ := none
    cases (List.append_inj' shape rfl).2
  rw [← List.append_assoc] at shape
  obtain ⟨below, same⟩ := List.append_inj' shape rfl
  cases same
  cases callee_known.symm.trans found
  cases type_known.symm.trans type
  cases code_known.symm.trans body
  obtain ⟨rfl, same⟩ := List.append_inj' below (by simp [vals_to_instrs, size, size'])
  obtain rfl : arguments = values := (List.map_inj_right fun _ _ => one_value).mp same
  obtain ⟨lower, _, _, _, less, body', leaves, h⟩ := frame_ends h
  obtain ⟨least, _, _, _, below_body, ends, out, mid⟩ := label_ends body'
  replace ends := ends.higher (Nat.le_of_lt below_body)
  refine ⟨lower, _, _, less, ends, fun same => ?_, fun vs size same => ?_, fun type below vs address' callee' takes' gives' same found' type' size => ?_⟩
  · rcases same with rfl | ⟨_, rfl⟩ <;> cases out
    · obtain ⟨rfl, rfl⟩ := ends_trap mid
      cases leaves; exact ends_trap h
    · obtain ⟨rfl, rfl⟩ := ends_thrown mid
      cases leaves; exact ends_thrown h
  · rcases same with rfl | ⟨below, rfl⟩
    · cases out
      obtain ⟨rfl, rfl⟩ := ends_done (values_within pushed_values mid)
      cases leaves; exact values_within pushed_values (by simpa using h)
    · have known : Values (below ++ pushed vs) := kept_values ends values_nil
      cases out
      rw [List.append_assoc] at mid
      obtain ⟨rfl, rfl⟩ := ends_returned (values_within (rest := .RETURN :: []) known mid)
      generalize is : ([] ++ (below ++ pushed vs)) = stack at leaves
      rw [List.nil_append] at is
      cases leaves with
      | returned size' =>
        obtain ⟨_, rfl⟩ := List.append_inj' is (by rw [pushed_size, size, size'])
        exact values_within pushed_values h
  · subst same; cases out
    have known : Values (below ++ pushed vs ++ [.REF_FUNC_ADDR address']) := kept_values ends values_nil
    rw [List.append_assoc] at mid
    obtain ⟨rfl, rfl⟩ := ends_tail (values_within (rest := .RETURN_CALL_REF type :: []) known mid)
    generalize is : ([] ++ (below ++ pushed vs ++ [instr.REF_FUNC_ADDR address'])) = stack at leaves
    rw [List.nil_append] at is
    cases leaves with
    | tail_null => cases (List.append_inj' is rfl).2
    | tail found'' type'' size'' =>
      obtain ⟨front, same⟩ := List.append_inj' is rfl
      cases same
      cases found'.symm.trans found''
      cases type'.symm.trans type''
      obtain ⟨_, rfl⟩ := List.append_inj' front (by rw [pushed_size, size, size''])
      rw [List.append_assoc]
      refine values_within (rest := .CALL_REF type :: rest) (values_append pushed_values (values_cons (by simp [instr_is_val]) values_nil)) ?_
      simpa using h
end Language.Wasm
