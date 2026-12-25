/- What each instruction does to the stack, read off the specification's rules backwards: whatever step the relation allows
   an instruction after some values, it is the one named here. -/
import within
namespace Language.Wasm
open _root_.Wasm

/-- The last of a list of instructions, which names the rule that steps it. -/
theorem last_of (same : instructions = taken ++ [instruction]) : instructions.getLast? = some instruction := by simp [same]

/-- Closes a case of a step of other instructions than those that stand there. -/
macro "elsewhere " same:ident : tactic => `(tactic| (have last := last_of $same; simp [vals_to_instrs] at last; done))

/-- Values alone take no step. -/
theorem values_rest {start next : config} (step : Step start next) : ¬ Values start.2 := by
  induction step with
  | pure step => intro known; cases step <;> simp [Values, vals_to_instrs, instr_is_val, or_imp, forall_and] at known
  | read step => intro known; cases step <;> simp [Values, vals_to_instrs, instr_is_val, or_imp, forall_and] at known
  | ctxt_instrs _ _ _ ih => intro known; exact ih fun value member => known value (by simp [member])
  | _ => intro known; simp [Values, vals_to_instrs, instr_is_val, or_imp, forall_and] at known

/-- A step among values before an instruction is one of the instruction on the last of them. -/
theorem context_last (known : Values taken) (stuck : ¬ Values inner) (same : under ++ inner ++ rest = taken ++ [instruction]) :
    rest = [] ∧ ∃ fewer, inner = fewer ++ [instruction] ∧ taken = under ++ fewer := by
  rcases List.eq_nil_or_concat rest with empty | ⟨others, last, shape⟩
  · subst empty
    rcases List.eq_nil_or_concat inner with empty | ⟨fewer, last, shape⟩
    · subst empty; exact absurd (fun _ member => nomatch member) stuck
    · subst shape
      simp only [List.append_nil, List.concat_eq_append, ← List.append_assoc] at same
      have := List.append_inj' same rfl
      simp_all
  · subst shape
    simp only [List.concat_eq_append, ← List.append_assoc] at same
    have := (List.append_inj' same rfl).1
    exact absurd (fun value member => known value (by simp [← this, member])) stuck

/-- What an instruction does by its own rules: from the state and the values it takes to the state and what it gives. -/
abbrev Rule := state → List instr → state → List instr → Prop

/-- Every step the specification allows an instruction on the last of some values is one of this rule. -/
def Follows (instruction : instr) (rule : Rule) : Prop :=
  ∀ {start next : config}, Step start next → ∀ {taken}, Values taken → start.2 = taken ++ [instruction] →
    ∃ under held given, taken = under ++ held ∧ next.2 = under ++ given ∧ rule start.1 held next.1 given

/-- So the instruction, wherever it stands, takes what its rule says off the stack, and what it gives runs in its place. -/
theorem Follows.ends (follows : Follows instruction rule) (plain : structured instruction = false) (no_value : instr_is_val instruction = none)
    (h : Within d z stack (instruction :: rest) after outcome) :
    ∃ under held between given, stack = under ++ held ∧ rule z held between given ∧ Within d between under (given ++ rest) after outcome := by
  cases h with
  | plain _ _ known step h =>
    obtain ⟨under, held, given, shape, gives, done⟩ := follows step known rfl
    refine ⟨_ ++ under, held, _, given, by rw [shape, List.append_assoc], done, ?_⟩
    dsimp only at gives
    rw [gives, List.append_assoc] at h
    exact (values_within (fun value member => known value (by simp [shape, member])) h).higher (Nat.le_succ _)
  | value yes => exact absurd no_value yes
  | _ => simp [structured] at plain

/-- The rule of each instruction. Where it is `True`, nothing is said of the instruction yet. -/
def does : instr → Rule
  | .LOCAL_GET x => fun z held after given => ∃ value, local_z z x = some (some value) ∧ held = [] ∧ after = z ∧ given = [val_to_instr value]
  | .GLOBAL_GET x => fun z held after given => ∃ kept, global_z z x = some kept ∧ held = [] ∧ after = z ∧ given = [val_to_instr kept.VALUE]
  | .LOCAL_SET x => fun z held after given => ∃ value, with_local z x value = some after ∧ held = [val_to_instr value] ∧ given = []
  | .LOCAL_TEE x => fun z held after given => ∃ value, held = [val_to_instr value] ∧ after = z ∧ given = [val_to_instr value, val_to_instr value, .LOCAL_SET x]
  | .DROP => fun z held after given => ∃ value, held = [val_to_instr value] ∧ after = z ∧ given = []
  | .BINOP type operation => fun z held after given => ∃ a b, held = [.CONST a, .CONST b] ∧ after = z ∧
      ((∃ r ∈ binopTyped type operation a b, given = [.CONST r]) ∨ (binopTyped type operation a b = [] ∧ given = [.TRAP]))
  | .RELOP type operation => fun z held after given => ∃ a b, held = [.CONST a, .CONST b] ∧ after = z ∧ given = [.CONST (.I32 (relopTyped type operation a b))]
  | .TESTOP type operation => fun z held after given => ∃ a, held = [.CONST a] ∧ after = z ∧ given = [.CONST (.I32 (itestopTyped type operation a))]
  | .NOP => fun z held after given => held = [] ∧ after = z ∧ given = []
  | .UNREACHABLE => fun z held after given => held = [] ∧ after = z ∧ given = [.TRAP]
  | .BR_IF label => fun z held after given => ∃ c, held = [.CONST (.I32 c)] ∧ after = z ∧ given = if c = 0 then [] else [.BR label]
  | .LOOP type body => fun z held after given => ∃ values takes gives, blocktype_ z type = some (takes, gives) ∧ values.length = takes.length ∧
      held = vals_to_instrs values ∧ after = z ∧ given = [.LABEL_ takes.length [.LOOP type body] (vals_to_instrs values ++ body)]
  | .IF type yes no => fun z held after given => ∃ c, held = [.CONST (.I32 c)] ∧ after = z ∧ given = [.BLOCK type (if c = 0 then no else yes)]
  | .BLOCK type body => fun z held after given => ∃ values takes gives, blocktype_ z type = some (takes, gives) ∧ values.length = takes.length ∧
      held = vals_to_instrs values ∧ after = z ∧ given = [.LABEL_ gives.length [] (vals_to_instrs values ++ body)]
  | .CALL x => fun z held after given => ∃ address callee, (moduleinst_z z).FUNCS[x.toNat]? = some address ∧ (funcinst_z z)[address]? = some callee ∧
      held = [] ∧ after = z ∧ given = [.REF_FUNC_ADDR address, .CALL_REF (.deftype callee.TYPE)]
  | .RETURN_CALL x => fun z held after given => ∃ address callee, (moduleinst_z z).FUNCS[x.toNat]? = some address ∧ (funcinst_z z)[address]? = some callee ∧
      held = [] ∧ after = z ∧ given = [.REF_FUNC_ADDR address, .RETURN_CALL_REF (.deftype callee.TYPE)]
  | .CALL_REF _ => fun z held after given => after = z ∧ ((held = [.REF_NULL_ADDR] ∧ given = [.TRAP]) ∨
      ∃ values address callee takes gives place locals body, (funcinst_z z)[address]? = some callee ∧ expanddt callee.TYPE = some (.FUNC takes gives) ∧
        callee.CODE = .wasm (.mk place locals body) ∧ values.length = takes.length ∧ held = vals_to_instrs values ++ [.REF_FUNC_ADDR address] ∧
        given = [.FRAME_ gives.length { LOCALS := (values.map some ++ locals.map fun l => default_val l.t).toArray, MODULE := callee.MODULE } [.LABEL_ gives.length [] body]])
  | .THROW x => fun z held after given => ∃ values tag type takes place, tag_z z x = some tag ∧ as_deftype tag.TYPE = some type ∧ expanddt type = some (.FUNC takes []) ∧
      values.length = takes.length ∧ held = vals_to_instrs values ∧ after = add_exninst z #[⟨place, values.toArray⟩] ∧ given = [.REF_EXN_ADDR (exninst_z z).size, .THROW_REF]
  | .REF_IS_NULL => fun z held after given => ∃ value r, held = [value] ∧ instr_is_ref value = some r ∧ after = z ∧
      ((r = .REF_NULL_ADDR ∧ given = [.CONST (.I32 1)]) ∨ (r ≠ .REF_NULL_ADDR ∧ given = [.CONST (.I32 0)]))
  /- a cast gives its own value, or it traps where the value is of no type below the one it names -/
  | .REF_CAST type => fun z held after given => ∃ value r, held = [value] ∧ instr_is_ref value = some r ∧ after = z ∧
      (given = [value] ∨ (¬ Ref_ok (state_store z) r (inst_reftype (state_frame z).MODULE type) ∧ given = [.TRAP]))
  | .STRUCT_GET sign _ place => fun z held after given => after = z ∧ ((held = [.REF_NULL_ADDR] ∧ given = [.TRAP]) ∨
      ∃ address kept type field value, held = [.REF_STRUCT_ADDR address] ∧ (structinst_z z)[address]? = some kept ∧ kept.FIELDS[place.toNat]? = some field ∧
        unpackfield_ type sign field = some value ∧ given = [val_to_instr value])
  | .STRUCT_NEW x => fun z held after given => ∃ values type fields packed, type_z z x = some type ∧ expanddt type = some (.STRUCT fields) ∧ values.length = fields.length ∧
      (fields.zip values).mapM (fun (field, value) => packfield_ field.zt value) = some packed ∧ held = vals_to_instrs values ∧
      after = add_structinst z #[⟨type, packed.toArray⟩] ∧ given = [.REF_STRUCT_ADDR (structinst_z z).size]
  | .STRUCT_SET x place => fun z held after given => ∃ value, (held = [.REF_NULL_ADDR, val_to_instr value] ∧ after = z ∧ given = [.TRAP]) ∨
      ∃ address type fields field packed, held = [.REF_STRUCT_ADDR address, val_to_instr value] ∧ type_z z x = some type ∧ expanddt type = some (.STRUCT fields) ∧
        fields[place.toNat]? = some field ∧ packfield_ field.zt value = some packed ∧ with_struct z address place.toNat packed = some after ∧ given = []
  | _ => fun _ _ _ _ => True

/-- A rule of the specification for some values and an instruction, found among the steps. -/
theorem rooted {held given : List instr} (same : instructions = taken ++ [instruction]) (shape : instructions = held ++ [last]) (known : does last z held after given) :
    ∃ under held' given', taken = under ++ held' ∧ given = under ++ given' ∧ does instruction z held' after given' := by
  have both := List.append_inj' (shape.symm.trans same) rfl
  obtain ⟨rfl, last⟩ := both
  obtain rfl := List.singleton_inj.mp last
  exact ⟨[], held, given, rfl, rfl, known⟩

/-- Closes a case of a step by the rule of its instruction. -/
macro "root " same:ident : tactic => `(tactic| (
  first
    | refine rooted (held := []) $same rfl ?_
    | refine rooted (held := [_]) $same rfl ?_
    | refine rooted (held := [_, _]) $same rfl ?_
    | refine rooted (held := [_, _, _]) $same rfl ?_
    | refine rooted (held := [_, _, _, _]) $same rfl ?_
    | refine rooted (held := [_, _, _, _, _]) $same rfl ?_
    | refine rooted (held := vals_to_instrs _) $same rfl ?_
    | refine rooted (held := vals_to_instrs _ ++ [_]) $same (List.append_assoc _ [_] [_]).symm ?_
  try exact trivial))

theorem amid (known : Values taken) (stuck : ¬ Values inner) (same : under ++ inner ++ rest = taken ++ [instruction])
    (last : inner.getLast? = some other) (closed : does other = fun _ _ _ _ => True) : does instruction = fun _ _ _ _ => True := by
  obtain ⟨_, fewer, shape, _⟩ := context_last known stuck same
  have := last_of shape
  simp_all

theorem follows : Follows instruction (does instruction) := by
  intro start next step
  induction step with
  | ctxt_instrs step _ _ ih =>
    intro taken known same
    obtain ⟨_, fewer, shape, split⟩ := context_last known (values_rest step) same
    obtain ⟨under, held, given, inner, gives, done⟩ := ih (taken := fewer) (fun value member => known value (by simp [split, member])) shape
    simp only at gives
    exact ⟨_ ++ under, held, given, by rw [split, inner, List.append_assoc], by simp_all, done⟩
  | pure step =>
    intro taken known same
    cases step
    case trap_instrs => exact ⟨[], taken, _, rfl, rfl, by rw [amid known (by simp [Values, instr_is_val]) same rfl rfl]; trivial⟩
    all_goals root same
    case if_true => exact ⟨_, rfl, rfl, by simp_all⟩
    case if_false => exact ⟨_, rfl, rfl, by simp_all⟩
    case binop_val => exact ⟨_, _, rfl, rfl, .inl ⟨_, by assumption, rfl⟩⟩
    case binop_trap => exact ⟨_, _, rfl, rfl, .inr ⟨by assumption, rfl⟩⟩
    case local_tee => exact ⟨_, rfl, rfl, rfl⟩
    case drop => exact ⟨_, rfl, rfl, rfl⟩
    case relop_ => exact ⟨_, _, rfl, rfl, by simp_all⟩
    case itestop => exact ⟨_, rfl, rfl, by simp_all⟩
    case ref_is_null_true => exact ⟨_, _, rfl, by assumption, rfl, .inl ⟨by assumption, rfl⟩⟩
    case ref_is_null_false => exact ⟨_, _, rfl, by assumption, rfl, .inr ⟨by assumption, rfl⟩⟩
    case nop => exact ⟨rfl, rfl, rfl⟩
    case unreachable => exact ⟨rfl, rfl, rfl⟩
    case br_if_true => exact ⟨_, rfl, rfl, by simp_all⟩
    case br_if_false => exact ⟨_, rfl, rfl, by simp_all⟩
  | read step => 
    intro taken known same
    cases step
    case throw_ref_instrs => exact ⟨[], taken, _, rfl, rfl, by rw [amid known (by simp [Values, instr_is_val]) same rfl rfl]; trivial⟩
    all_goals root same
    case block => exact ⟨_, _, _, by assumption, by assumption, rfl, rfl, by simp_all⟩
    case loop => exact ⟨_, _, _, by assumption, by assumption, rfl, rfl, by simp_all⟩
    case call => exact ⟨_, _, by assumption, by assumption, rfl, rfl, by simp_all⟩
    case return_call => exact ⟨_, _, by assumption, by assumption, rfl, rfl, by simp_all⟩
    case call_ref_null => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    case call_ref_func => exact ⟨rfl, .inr ⟨_, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by omega, rfl, by simp_all⟩⟩
    case local_get => exact ⟨_, by assumption, rfl, rfl, rfl⟩
    case global_get => exact ⟨_, by assumption, rfl, rfl, rfl⟩
    case ref_cast_succeed => exact ⟨_, _, rfl, by assumption, rfl, .inl rfl⟩
    case ref_cast_fail => exact ⟨_, _, rfl, by assumption, rfl, .inr ⟨by assumption, rfl⟩⟩
    case struct_get_null => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    case struct_get_struct => exact ⟨rfl, .inr ⟨_, _, _, _, _, rfl, by assumption, by assumption, by assumption, rfl⟩⟩
  | local_set => intro taken known same; root same; exact ⟨_, by assumption, rfl, rfl⟩
  | throw => intro taken known same; root same; exact ⟨_, _, _, _, _, by assumption, by assumption, by assumption, by omega, rfl, rfl, by simp_all⟩
  | struct_new => intro taken known same; root same; exact ⟨_, _, _, _, by assumption, by assumption, by omega, by assumption, rfl, rfl, by simp_all⟩
  | struct_set_null => intro taken known same; root same; exact ⟨_, .inl ⟨rfl, rfl, rfl⟩⟩
  | struct_set_struct => intro taken known same; root same; exact ⟨_, .inr ⟨_, _, _, _, _, rfl, by assumption, by assumption, by assumption, by assumption, by assumption, rfl⟩⟩
  | _ => intro taken known same; root same
end Language.Wasm
