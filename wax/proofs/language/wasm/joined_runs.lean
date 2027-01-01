/- Instances that share what they name run as one: where each number of an instance stands for the same in another instance once it is renumbered,
   the code read there with the new numbers takes the same steps, on the same store but for whose instance each function runs in. -/
import names
import renumbered
import runs
import WasmPi.Execution.Modules
open Wasm

namespace Language.Wasm
open Renumbering
variable {ways : moduleinst → Way} {r : Renumbering} {m : moduleinst} {s : store} {z z' : state}

/-- Each number of the instance stands for the same in the other once it is renumbered, and one that stands for nothing for nothing. -/
structure Way.Leads (way : Way) (m : moduleinst) : Prop where
  types x : way.home.TYPES[(way.numbers.type x).toNat]? = m.TYPES[UInt32.toNat x]?
  funcs x : way.home.FUNCS[(way.numbers.func x).toNat]? = m.FUNCS[UInt32.toNat x]?
  globals x : way.home.GLOBALS[(way.numbers.global x).toNat]? = m.GLOBALS[UInt32.toNat x]?
  tables x : way.home.TABLES[(way.numbers.table x).toNat]? = m.TABLES[UInt32.toNat x]?
  mems x : way.home.MEMS[(way.numbers.mem x).toNat]? = m.MEMS[UInt32.toNat x]?
  tags x : way.home.TAGS[(way.numbers.tag x).toNat]? = m.TAGS[UInt32.toNat x]?
  datas x : way.home.DATAS[(way.numbers.data x).toNat]? = m.DATAS[UInt32.toNat x]?
  elems x : way.home.ELEMS[(way.numbers.elem x).toNat]? = m.ELEMS[UInt32.toNat x]?
  /-- A host works on the first memory of the instance that calls it. -/
  memory : way.home.MEMS[0]? = m.MEMS[0]?
/-- An instance left as it is. -/
theorem Way.stays (m : moduleinst) : Way.Leads ⟨{}, m⟩ m := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

mutual
/-- Code whose last calls name their function. Of a last call by a reference the specification takes the type along out of the call it ends, where its number is another module's. -/
def direct : List instr → Bool
  | [] => true
  | one :: rest => directly one && direct rest
def directly : instr → Bool
  | .RETURN_CALL_REF (.deftype _) => true
  | .RETURN_CALL_REF _ | .RETURN_CALL_INDIRECT .. => false
  | .FRAME_ _ _ inner | .HANDLER_ _ _ inner | .BLOCK _ inner | .LOOP _ inner | .TRY_TABLE _ _ inner => direct inner
  | .LABEL_ _ again inner | .IF _ again inner => direct again && direct inner
  | _ => true
end

/-- A function as it stands in the other instance. -/
def moved (ways : moduleinst → Way) (f : funcinst) : funcinst :=
  let way := ways f.MODULE
  { f with MODULE := way.home, CODE := match f.CODE with | .wasm ⟨type, locals, body⟩ => .wasm ⟨way.numbers.type type, locals.map fun one => ⟨way.numbers.value one.t⟩, code ways way.numbers body⟩ | host => host }
def movedStore (ways : moduleinst → Way) (s : store) : store := { s with FUNCS := s.FUNCS.map (moved ways) }
def movedFrame (ways : moduleinst → Way) (own : frame) : frame := { own with MODULE := (ways own.MODULE).home }
def movedState (ways : moduleinst → Way) (z : state) : state := (movedStore ways z.1, movedFrame ways z.2)
def movedConfig (ways : moduleinst → Way) (c : config) : config := (movedState ways c.1, code ways (ways c.1.2.MODULE).numbers c.2)

theorem code_append (one : List instr) {other : List instr} : code ways r (one ++ other) = code ways r one ++ code ways r other := by
  induction one with
  | nil => simp only [code, List.nil_append]
  | cons _ _ ih => simp only [code, List.cons_append, ih]
theorem code_empty {is : List instr} : code ways r is ≠ [] ↔ is ≠ [] := by cases is <;> simp [code]
theorem direct_append {one other : List instr} : direct (one ++ other) = (direct one && direct other) := by
  induction one with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append, direct, direct, ih, Bool.and_assoc]
theorem step_value (v : val) : step ways r (val_to_instr v) = val_to_instr v := by
  cases v with
  | num => rfl
  | vec => rfl
  | ref r => cases r <;> rfl
theorem is_value {one : instr} (h : instr_is_val one ≠ none) : ∃ v, one = val_to_instr v := by
  unfold instr_is_val at h; split at h <;> first | exact absurd rfl h | exact ⟨.num _, rfl⟩ | exact ⟨.vec (.VCONST _ _), rfl⟩ | exact ⟨.ref .REF_NULL_ADDR, rfl⟩ | exact ⟨.ref (.REF_I31_NUM _), rfl⟩ | exact ⟨.ref (.REF_STRUCT_ADDR _), rfl⟩ | exact ⟨.ref (.REF_ARRAY_ADDR _), rfl⟩ | exact ⟨.ref (.REF_FUNC_ADDR _), rfl⟩ | exact ⟨.ref (.REF_EXN_ADDR _), rfl⟩ | exact ⟨.ref (.REF_HOST_ADDR _), rfl⟩ | exact ⟨.ref (.REF_EXTERN _), rfl⟩
theorem directly_value (v : val) : directly (val_to_instr v) = true := by
  cases v with
  | num => rfl
  | vec => rfl
  | ref r => cases r <;> rfl
theorem direct_all {is : List instr} (h : ∀ one ∈ is, directly one = true) : direct is = true := by
  induction is with
  | nil => rfl
  | cons one _ ih => rw [direct, h _ (.head _), ih fun _ among => h _ (.tail _ among)]; rfl
theorem direct_values (vs : List val) : direct (vals_to_instrs vs) = true := direct_all fun _ among => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp among; exact directly_value v
theorem directly_reference {one : instr} (h : instr_is_ref one = some a) : directly one = true := by
  obtain ⟨v, rfl⟩ := is_value (one := one) fun none_ => by rw [instr_is_ref, none_] at h; cases h
  exact directly_value v
theorem step_is_value {one : instr} (h : instr_is_val one ≠ none) : step ways r one = one := by obtain ⟨v, rfl⟩ := is_value h; exact step_value v
theorem step_reference {one : instr} (h : instr_is_ref one = some a) : step ways r one = one := by
  refine step_is_value fun none_ => ?_
  rw [instr_is_ref, none_] at h; cases h
theorem code_values (vs : List val) : code ways r (vals_to_instrs vs) = vals_to_instrs vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [vals_to_instrs, List.map_cons, code, step_value]; exact congrArg _ ih
theorem step_ref (a : ref_) : step ways r (ref_to_instr a) = ref_to_instr a := by cases a <;> rfl
theorem code_all_values {is : List instr} (h : ∀ one ∈ is, instr_is_val one ≠ none) : code ways r is = is := by
  induction is with
  | nil => rfl
  | cons one rest ih => rw [code, step_is_value (h _ (.head _)), ih fun _ among => h _ (.tail _ among)]
theorem code_mapped {α : Type} {f : α → instr} {xs : List α} (h : ∀ x, instr_is_val (f x) ≠ none) : code ways r (xs.map f) = xs.map f :=
  code_all_values fun _ among => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp among; exact h x
theorem code_replicated (n : Nat) : code ways r (List.replicate n (val_to_instr v)) = List.replicate n (val_to_instr v) := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [List.replicate_succ, code, step_value, ih]
theorem value_default (t : valtype) : default_val (r.value t) = default_val t := by
  match t with
  | .numtype _ => rfl
  | .vectype _ => rfl
  | .BOT => rfl
  | .reftype (.REF null heap) => cases heap <;> cases null <;> rfl

open Lean Elab Tactic Meta in
/-- The rule this case is of, applied to the goal; its premises are left. -/
elab "same_rule " rules:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let named := (← goal.getTag).eraseMacroScopes.components.getLast!
  let rule := (← realizeGlobalConstNoOverload rules) ++ named
  replaceMainGoal (← goal.apply (← mkConstWithFreshMVarLevels rule) { newGoals := .nonDependentFirst })

theorem reference_same {one : instr} (h : instr_is_ref one = some a) : instr_is_ref (step ways r one) = some a := by rw [step_reference h]; exact h
theorem all_values {is : List instr} (h : ∀ one ∈ is, instr_is_val one ≠ none) : ∀ one ∈ code ways r is, instr_is_val one ≠ none := by rw [code_all_values h]; exact h

theorem pure_moved {given : List instr} (h : Step_pure is given) : Step_pure (code ways r is) (code ways r given) := by
  cases h
  all_goals simp only [code, code_append, step_value, code_values, step, step_ref, code_replicated]
  all_goals same_rule Step_pure <;> first | assumption | exact all_values ‹_› | exact reference_same ‹_› | skip
  exact Or.imp code_empty.mpr code_empty.mpr ‹_›

section Reading
variable (leads : (ways z.2.MODULE).Leads z.2.MODULE)
include leads
theorem type_moved (x : typeidx) : type_z (movedState ways z) ((ways z.2.MODULE).numbers.type x) = type_z z x := leads.types x
theorem table_moved (x : tableidx) : table_z (movedState ways z) ((ways z.2.MODULE).numbers.table x) = table_z z x := by simp only [table_z, movedState, movedFrame, leads.tables]; rfl
theorem global_moved (x : globalidx) : global_z (movedState ways z) ((ways z.2.MODULE).numbers.global x) = global_z z x := by simp only [global_z, movedState, movedFrame, leads.globals]; rfl
theorem mem_moved (x : memidx) : mem_z (movedState ways z) ((ways z.2.MODULE).numbers.mem x) = mem_z z x := by simp only [mem_z, movedState, movedFrame, leads.mems]; rfl
theorem tag_moved (x : tagidx) : tag_z (movedState ways z) ((ways z.2.MODULE).numbers.tag x) = tag_z z x := by simp only [tag_z, movedState, movedFrame, leads.tags]; rfl
theorem data_moved (x : dataidx) : data_z (movedState ways z) ((ways z.2.MODULE).numbers.data x) = data_z z x := by simp only [data_z, movedState, movedFrame, leads.datas]; rfl
theorem elem_moved (x : elemidx) : elem_z (movedState ways z) ((ways z.2.MODULE).numbers.elem x) = elem_z z x := by simp only [elem_z, movedState, movedFrame, leads.elems]; rfl
theorem place_moved (x : funcidx) : (moduleinst_z (movedState ways z)).FUNCS[((ways z.2.MODULE).numbers.func x).toNat]? = (moduleinst_z z).FUNCS[x.toNat]? := leads.funcs x
theorem tag_place_moved (x : tagidx) : (tagaddr_z (movedState ways z))[((ways z.2.MODULE).numbers.tag x).toNat]? = (tagaddr_z z)[x.toNat]? := leads.tags x
end Reading
theorem function_moved {a : funcaddr} (h : (funcinst_z z)[a]? = some f) : (funcinst_z (movedState ways z))[a]? = some (moved ways f) := by
  change (z.1.FUNCS.map (moved ways))[a]? = _; rw [Array.getElem?_map]; exact congrArg _ h
theorem block_moved (leads : (ways z.2.MODULE).Leads z.2.MODULE) {type : blocktype} (h : blocktype_ z type = some (takes, gives)) :
    ∃ takes' gives', blocktype_ (movedState ways z) ((ways z.2.MODULE).numbers.block type) = some (takes', gives') ∧ takes'.length = takes.length ∧ gives'.length = gives.length := by
  cases type with
  | _RESULT type => cases h; exact ⟨_, _, rfl, rfl, by cases type <;> rfl⟩
  | _IDX x => refine ⟨takes, gives, ?_, rfl, rfl⟩; simpa only [blocktype_, block, type_moved leads] using h

theorem typed_moved {t : reftype} : Ref_ok (movedStore ways s) a t ↔ Ref_ok s a t := by
  constructor <;> intro h
  · generalize is : movedStore ways s = s' at h
    induction h with
    | func_ h => subst is; exact .func_ (by simpa [movedStore, moved, Array.getElem?_map, Function.comp_def] using h)
    | null => exact .null
    | i31 => exact .i31
    | struct_ h => subst is; exact .struct_ h
    | array_ h => subst is; exact .array_ h
    | exn h => subst is; exact .exn h
    | host => exact .host
    | extern _ other ih => exact .extern (ih is) other
    | sub _ below right ih => exact .sub (ih is) below right
  · induction h with
    | func_ h => exact .func_ (by simpa [movedStore, moved, Array.getElem?_map, Function.comp_def] using h)
    | null => exact .null
    | i31 => exact .i31
    | struct_ h => exact .struct_ h
    | array_ h => exact .array_ h
    | exn h => exact .exn h
    | host => exact .host
    | extern _ other ih => exact .extern ih other
    | sub _ below right ih => exact .sub ih below right
/-- A number that stands for no type is the type of nothing. -/
theorem unnamed_untyped (x : typeidx) : ¬ Ref_ok s a (.REF null (.typeuse (._IDX x))) := by
  generalize is : reftype.REF null (.typeuse (._IDX x)) = t
  intro h
  cases h with
  | sub _ _ right => subst is; cases right with | mk right => cases right with | typeuse right => cases right with | typeidx none_ => change ([] : List deftype)[x.toNat]? = _ at none_; simp at none_
  | _ => cases is
theorem type_numbered (m : moduleinst) (x : typeidx) : inst_reftype m (.REF null (.typeuse (._IDX x))) = .REF null (.typeuse (match m.TYPES[x.toNat]? with | some type => .deftype type | none => ._IDX x)) := by
  have long : (types_as_typeuses m).length = m.TYPES.size := by simp [types_as_typeuses]
  simp only [inst_reftype, subst_all_reftype, subst_reftype, subst_heaptype]
  rw [show subst_typeuse (._IDX x) (idxVars (types_as_typeuses m).length) (types_as_typeuses m) = subst_typevar (._IDX x) (idxVars (types_as_typeuses m).length) (types_as_typeuses m) from by simp [subst_typeuse, typeuse.toTypevar?]]
  by_cases low : x.toNat < m.TYPES.size
  · rw [subst_typevar_idxVars_hit x _ _ (by omega) (Nat.le_refl _), Array.getElem?_eq_getElem low]
    simp [types_as_typeuses, low]
  · rw [subst_typevar_idxVars_miss x _ _ (by omega), Array.getElem?_eq_none (by omega)]
theorem cast_moved (leads : (ways z.2.MODULE).Leads z.2.MODULE) {type : synreftype} :
    Ref_ok (state_store (movedState ways z)) a (inst_reftype (state_frame (movedState ways z)).MODULE ((ways z.2.MODULE).numbers.written type)) ↔ Ref_ok (state_store z) a (inst_reftype (state_frame z).MODULE type) := by
  refine typed_moved.trans ?_
  obtain ⟨⟨null, heap⟩, h⟩ := type
  match heap, h with
  | .abs one, _ =>
    change Ref_ok z.1 a (inst_reftype _ (.REF null (.abs one))) ↔ Ref_ok z.1 a (inst_reftype _ (.REF null (.abs one)))
    simp only [inst_reftype, subst_all_reftype, subst_reftype, subst_heaptype]
  | .typeuse (._IDX x), _ =>
    change Ref_ok z.1 a (inst_reftype (ways z.2.MODULE).home (.REF null (.typeuse (._IDX ((ways z.2.MODULE).numbers.type x))))) ↔ Ref_ok z.1 a (inst_reftype z.2.MODULE (.REF null (.typeuse (._IDX x))))
    rw [type_numbered, type_numbered, leads.types]
    cases z.2.MODULE.TYPES[x.toNat]? with
    | some _ => exact .rfl
    | none => exact ⟨fun h => absurd h (unnamed_untyped _), fun h => absurd h (unnamed_untyped _)⟩

theorem catches_moved (leads : (ways z.2.MODULE).Leads z.2.MODULE) {one : catch_} : catchMatches (movedState ways z) ((ways z.2.MODULE).numbers.catching one) a ↔ catchMatches z one a := by
  cases one <;> simp only [catching, catchMatches, tag_place_moved leads] <;> rfl

/-- What a rule asks of the store, asked of the other instance. -/
macro "same_reading " leads:term:max : tactic => `(tactic| first
  | assumption
  | exact function_moved ‹_›
  | exact all_values ‹_›
  | exact reference_same ‹_›
  | (simp only [type_moved $leads, table_moved $leads, global_moved $leads, mem_moved $leads, tag_moved $leads, data_moved $leads, elem_moved $leads, place_moved $leads, tag_place_moved $leads, cast_moved $leads, catches_moved $leads]; assumption)
  | skip)

theorem read_moved (leads : (ways z.2.MODULE).Leads z.2.MODULE) (named : direct is = true) {given : List instr} (h : Step_read (z, is) given) :
    Step_read (movedState ways z, code ways (ways z.2.MODULE).numbers is) (code ways (ways z.2.MODULE).numbers given) := by
  cases h
  case return_call_ref_frame_addr type expands takes long found =>
    cases type with
    | deftype => simp only [code, code_append, code_values, step]; exact .return_call_ref_frame_addr (function_moved found) expands takes long
    | _ => simp [direct, direct_append, directly] at named
  case ref_null heap => cases heap <;> exact .ref_null
  case array_new_elem_alloc =>
    subst_vars; rw [code_append, code_mapped fun _ => by simp]
    apply Step_read.array_new_elem_alloc _ _ rfl <;> same_reading leads
  case array_new_data_num => rw [code_append, code_mapped fun _ => by simp [instr_is_val]]; apply Step_read.array_new_data_num <;> same_reading leads
  case array_new_data_vec => rw [code_append, code_mapped fun _ => by simp [instr_is_val]]; apply Step_read.array_new_data_vec <;> same_reading leads
  case array_init_data_num => subst_vars; simp only [code, code_append, step]; apply Step_read.array_init_data_num (data_val := [_, _, _]) <;> first | rfl | same_reading leads
  case array_init_data_vec => subst_vars; simp only [code, code_append, step]; apply Step_read.array_init_data_vec (data_val := [_, _, _]) <;> first | rfl | same_reading leads
  case block =>
    simp only [code, code_append, code_values, step]
    obtain ⟨_, _, found, same, same'⟩ := block_moved leads ‹_›
    exact .block found (by omega) (by omega)
  case loop =>
    simp only [code, code_append, code_values, step]
    obtain ⟨_, _, found, same, same'⟩ := block_moved leads ‹_›
    exact .loop found (by omega) (by omega)
  case try_table =>
    simp only [code, code_append, code_values, step]
    obtain ⟨_, _, found, same, same'⟩ := block_moved leads ‹_›
    exact .try_table found (by omega) (by omega)
  case call at_address found => exact .call (fi := moved ways _) ((place_moved leads _).trans at_address) (function_moved found)
  case return_call at_address found => exact .return_call (fi := moved ways _) ((place_moved leads _).trans at_address) (function_moved found)
  case call_ref_func expands takes gives body own long found =>
    subst own
    simp only [code, code_append, code_values, step]
    exact .call_ref_func (function_moved found) expands takes gives (by simp only [moved, body]; rfl) (by simp only [moved, List.map_map, Function.comp_def, value_default]) long
  all_goals simp only [code, code_append, step_value, code_values, step, step_ref, code_replicated]
  all_goals same_rule Step_read <;> same_reading leads
  exact Or.imp code_empty.mpr code_empty.mpr ‹_›

/-- Each function of the store has such code. -/
def Direct (s : store) : Prop := ∀ (a : funcaddr) (f : funcinst) (body : func), s.FUNCS[a]? = some f → f.CODE = .wasm body → direct body.body = true
theorem direct_each {α : Type} {f : α → instr} {xs : List α} (h : ∀ x, instr_is_val (f x) ≠ none) : direct (xs.map f) = true :=
  direct_all fun _ among => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp among; obtain ⟨v, is⟩ := is_value (h x); rw [is]; exact directly_value v
theorem direct_repeated (n : Nat) : direct (List.replicate n (val_to_instr v)) = true := direct_all fun _ among => by rw [List.eq_of_mem_replicate among]; exact directly_value v
theorem directly_ref (a : ref_) : directly (ref_to_instr a) = true := by cases a <;> rfl
theorem pure_direct {given : List instr} (h : Step_pure is given) (named : direct is = true) : direct given = true := by
  cases h
  all_goals first
    | rfl
    | (simp_all [direct, direct_append, directly, directly_value, direct_values, directly_reference, directly_ref, direct_repeated, syntypeuse.toSynreftype]; done)
theorem direct_first {one other : List instr} (h : direct (one ++ other) = true) : direct one = true := by rw [direct_append, Bool.and_eq_true] at h; exact h.1
theorem read_direct (all : Direct z.1) {given : List instr} (h : Step_read (z, is) given) (named : direct is = true) : direct given = true := by
  cases h
  case call_ref_func body _ _ found => simp only [direct, directly, all _ _ _ found body]; rfl
  case array_new_elem_alloc => rw [direct_append, direct_each fun _ => by simp]; rfl
  case array_new_data_num => rw [direct_append, direct_each fun _ => by simp [instr_is_val]]; rfl
  case array_new_data_vec => rw [direct_append, direct_each fun _ => by simp [instr_is_val]]; rfl
  case array_init_data_num => subst_vars; rfl
  case array_init_data_vec => subst_vars; rfl
  case return_call_ref_label => exact direct_first (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp named).1).2
  case return_call_ref_handler => exact direct_first (Bool.and_eq_true_iff.mp named).1
  all_goals first
    | rfl
    | (simp [direct, direct_append, directly, directly_value, direct_values, directly_ref, direct_repeated]; done)
    | (simp only [direct, direct_append, directly, direct_values, Bool.and_true, Bool.true_and] at named ⊢; first | exact named | simp only [named, Bool.and_self])

/-- What a step leaves as it is: the functions, and whose instance runs. -/
def Rests (z z' : state) : Prop := z'.1.FUNCS = z.1.FUNCS ∧ z'.2.MODULE = z.2.MODULE
section Writing
variable (leads : (ways z.2.MODULE).Leads z.2.MODULE)
theorem local_written {x : localidx} (h : with_local z x v = some z') : with_local (movedState ways z) x v = some (movedState ways z') ∧ Rests z z' := by
  simp only [with_local, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨_, low, rfl⟩ := h
  exact ⟨⟨_, low, rfl⟩, rfl, rfl⟩
include leads
theorem global_written {x : globalidx} (h : with_global z x v = some z') : with_global (movedState ways z) ((ways z.2.MODULE).numbers.global x) v = some (movedState ways z') ∧ Rests z z' := by
  simp only [with_global, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨_, place, _, found, rfl⟩ := h
  exact ⟨⟨_, (leads.globals x).trans place, _, found, rfl⟩, rfl, rfl⟩
theorem table_written {x : tableidx} (h : with_table z x i a = some z') : with_table (movedState ways z) ((ways z.2.MODULE).numbers.table x) i a = some (movedState ways z') ∧ Rests z z' := by
  simp only [with_table, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨_, place, _, found, rfl⟩ := h
  exact ⟨⟨_, (leads.tables x).trans place, _, found, rfl⟩, rfl, rfl⟩
theorem table_put {x : tableidx} {given : tableinst} (h : with_tableinst z x given = some z') : with_tableinst (movedState ways z) ((ways z.2.MODULE).numbers.table x) given = some (movedState ways z') ∧ Rests z z' := by
  simp only [with_tableinst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨_, place, rfl⟩ := h
  exact ⟨⟨_, (leads.tables x).trans place, rfl⟩, rfl, rfl⟩
theorem mem_put {x : memidx} {given : meminst} (h : with_meminst z x given = some z') : with_meminst (movedState ways z) ((ways z.2.MODULE).numbers.mem x) given = some (movedState ways z') ∧ Rests z z' := by
  simp only [with_meminst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨_, place, rfl⟩ := h
  exact ⟨⟨_, (leads.mems x).trans place, rfl⟩, rfl, rfl⟩
theorem mem_written {x : memidx} (h : with_mem z x i j bytes = some z') : with_mem (movedState ways z) ((ways z.2.MODULE).numbers.mem x) i j bytes = some (movedState ways z') ∧ Rests z z' := by
  simp only [with_mem] at h ⊢
  split at h
  · cases h
  next a place =>
  split at h
  · cases h
  next found =>
  cases h
  rw [show (movedState ways z).2.MODULE.MEMS[((ways z.2.MODULE).numbers.mem x).toNat]? = some a from (leads.mems x).trans place]
  dsimp only
  rw [show (movedState ways z).1.MEMS[a]? = _ from found]
  exact ⟨rfl, rfl, rfl⟩
theorem elem_written {x : elemidx} (h : with_elem z x given = some z') : with_elem (movedState ways z) ((ways z.2.MODULE).numbers.elem x) given = some (movedState ways z') ∧ Rests z z' := by
  simp only [with_elem, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨_, place, _, found, rfl⟩ := h
  exact ⟨⟨_, (leads.elems x).trans place, _, found, rfl⟩, rfl, rfl⟩
theorem data_written {x : dataidx} (h : with_data z x given = some z') : with_data (movedState ways z) ((ways z.2.MODULE).numbers.data x) given = some (movedState ways z') ∧ Rests z z' := by
  simp only [with_data, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨_, place, _, found, rfl⟩ := h
  exact ⟨⟨_, (leads.datas x).trans place, _, found, rfl⟩, rfl, rfl⟩
omit leads
theorem struct_changed (h : with_struct z a i field = some z') : with_struct (movedState ways z) a i field = some (movedState ways z') ∧ Rests z z' := by
  simp only [with_struct, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨_, found, _, low, rfl⟩ := h
  exact ⟨⟨_, found, _, low, rfl⟩, rfl, rfl⟩
theorem array_written (h : with_array z a i field = some z') : with_array (movedState ways z) a i field = some (movedState ways z') ∧ Rests z z' := by
  simp only [with_array, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨_, found, rfl⟩ := h
  exact ⟨⟨_, found, rfl⟩, rfl, rfl⟩
end Writing

/-- One step of the specification: the same step in the other instance, the functions as they were, and such code again. -/
theorem step_moved (leads : ∀ m, (ways m).Leads m) {start next : config} (h : Step start next) : Direct start.1.1 → direct start.2 = true →
    Step (movedConfig ways start) (movedState ways next.1, code ways (ways start.1.2.MODULE).numbers next.2) ∧ Rests start.1 next.1 ∧ direct next.2 = true := by
  induction h <;> intro all named
  case pure inner => exact ⟨.pure (pure_moved inner), ⟨rfl, rfl⟩, pure_direct inner named⟩
  case read inner => exact ⟨.read (read_moved (leads _) named inner), ⟨rfl, rfl⟩, read_direct all inner named⟩
  case ctxt_instrs some_ values ih =>
    simp only [direct_append, Bool.and_eq_true] at named
    obtain ⟨goes, rests, still⟩ := ih all named.1.2
    simp only [movedConfig, code_append] at goes ⊢
    exact ⟨.ctxt_instrs goes (Or.imp code_empty.mpr code_empty.mpr some_) (all_values values), rests, by simp only [direct_append, named, still]; rfl⟩
  case ctxt_label ih =>
    simp only [direct, directly, Bool.and_eq_true] at named
    obtain ⟨goes, rests, still⟩ := ih all named.1.2
    exact ⟨.ctxt_label goes, rests, by simp only [direct, directly, named, still]; rfl⟩
  case ctxt_handler ih =>
    simp only [direct, directly, Bool.and_eq_true] at named
    obtain ⟨goes, rests, still⟩ := ih all named.1
    exact ⟨.ctxt_handler goes, rests, by simp only [direct, directly, still]; rfl⟩
  case ctxt_frame s own _ s' own' _ _ _ _ ih =>
    simp only [direct, directly, Bool.and_eq_true] at named
    obtain ⟨goes, rests, still⟩ := ih all named.1
    refine ⟨?_, ⟨rests.1, rfl⟩, by simp only [direct, directly, still]; rfl⟩
    have same : own'.MODULE = own.MODULE := rests.2
    simp only [movedConfig, code, step, same]
    refine .ctxt_frame ?_
    simpa only [movedConfig, movedState, movedFrame, same] using goes
  case throw =>
    simp only [movedConfig, code, code_append, code_values, step]
    exact ⟨by apply Step.throw <;> first | exact ((leads _).tags _).trans (by assumption) | same_reading (leads _), ⟨rfl, rfl⟩, rfl⟩
  case struct_new =>
    simp only [movedConfig, code, code_append, code_values, step]
    exact ⟨by apply Step.struct_new <;> same_reading (leads _), ⟨rfl, rfl⟩, rfl⟩
  case array_new_fixed =>
    simp only [movedConfig, code, code_append, code_values, step]
    exact ⟨by apply Step.array_new_fixed <;> same_reading (leads _), ⟨rfl, rfl⟩, rfl⟩
  all_goals rename_i wrote
  all_goals simp only [movedConfig, code, step_value, step, step_ref]
  all_goals first
    | have both := local_written (ways := ways) wrote
    | have both := global_written (ways := ways) (leads _) wrote
    | have both := table_written (ways := ways) (leads _) wrote
    | have both := table_put (ways := ways) (leads _) wrote
    | have both := mem_written (ways := ways) (leads _) wrote
    | have both := mem_put (ways := ways) (leads _) wrote
    | have both := elem_written (ways := ways) (leads _) wrote
    | have both := data_written (ways := ways) (leads _) wrote
    | have both := struct_changed (ways := ways) wrote
    | have both := array_written (ways := ways) wrote
    | skip
  all_goals first
    | (refine ⟨?_, both.2, rfl⟩
       same_rule Step <;> first | exact both.1 | same_reading (leads _))
    | (refine ⟨?_, ⟨rfl, rfl⟩, rfl⟩
       same_rule Step <;> same_reading (leads _))

/-- The case of each instruction, a null's by the type it is of. -/
macro "each_instruction " one:ident " : " told:tacticSeq : tactic => `(tactic| cases $one:ident with
  | REF_NULL of => cases of <;> ($told)
  | _ => ($told))
theorem value_there {one : instr} (h : instr_is_val (step ways r one) ≠ none) : step ways r one = one := by
  each_instruction one : first | rfl | exact absurd rfl h
theorem label_there {one : instr} (same : .LABEL_ n holds inner = step ways r one) : ∃ holds' inner', ∃ r', one = .LABEL_ n holds' inner' ∧ inner = code ways r' inner' := by
  each_instruction one : cases same; try exact ⟨_, _, _, rfl, rfl⟩
theorem handler_there {one : instr} (same : .HANDLER_ n holds inner = step ways r one) : ∃ holds' inner', ∃ r', one = .HANDLER_ n holds' inner' ∧ inner = code ways r' inner' := by
  each_instruction one : cases same; try exact ⟨_, _, _, rfl, rfl⟩
theorem frame_there {one : instr} (same : .FRAME_ n holds inner = step ways r one) : ∃ holds' inner', ∃ r', one = .FRAME_ n holds' inner' ∧ inner = code ways r' inner' := by
  each_instruction one : cases same; try exact ⟨_, _, _, rfl, rfl⟩
/-- Where renumbered code is at a refusal, the code is. -/
theorem refused_there {start next : List instr} (h : Refused start next) : ∀ {r r' : Renumbering} {is is' : List instr}, start = code ways r is → next = code ways r' is' → Refused is is' := by
  have constant : ∀ {r : Renumbering} {n : numval} {one : instr}, .CONST n = step ways r one → one = .CONST n := by intro r n one same; each_instruction one : first | exact same.symm | cases same
  have none_left : ∀ {r : Renumbering} {is : List instr}, [] = code ways r is → is = [] := by intro r is same; cases is <;> simp_all [code]
  have single : ∀ {r : Renumbering} {one : instr} {is : List instr}, [one] = code ways r is → ∃ own, is = [own] ∧ one = step ways r own := by
    intro r one is same
    cases is with
    | nil => simp [code] at same
    | cons own rest => simp only [code, List.cons.injEq] at same; exact ⟨own, by rw [none_left same.2], same.1⟩
  have splits : ∀ {r : Renumbering} {one other is : List instr}, one ++ other = code ways r is → ∃ own rest, is = own ++ rest ∧ one = code ways r own ∧ other = code ways r rest := by
    intro r one
    induction one with
    | nil => exact fun same => ⟨[], _, rfl, by simp only [code], same⟩
    | cons first more ih =>
      intro other is same
      cases is with
      | nil => simp [code] at same
      | cons own rest =>
        simp only [code, List.cons_append, List.cons.injEq] at same
        obtain ⟨some_, left, rfl, here, there⟩ := ih same.2
        exact ⟨own :: some_, left, rfl, by simp only [code, same.1, here], there⟩
  have kept : ∀ {r : Renumbering} {under own : List instr}, (∀ value ∈ under, instr_is_val value ≠ none) → under = code ways r own → own = under := by
    intro r under own values same
    induction own generalizing under with
    | nil => simpa [code] using same.symm
    | cons one rest ih =>
      subst same
      simp only [code] at values ⊢
      rw [← ih (fun _ among => values _ (.tail _ among)) rfl, value_there (values _ (.head _))]
  induction h with
  | grow =>
    intro r r' is is' one other
    obtain ⟨own, rfl, same⟩ := single other
    rw [constant same]
    cases is with
    | nil => simp [code] at one
    | cons first rest =>
      simp only [code, List.cons.injEq] at one
      obtain ⟨second, rfl, asks⟩ := single one.2
      rw [constant one.1]
      each_instruction second : first | exact .grow | cases asks
  | among _ values ih =>
    intro r r' is is' one other
    rw [List.append_assoc] at one other
    obtain ⟨_, _, rfl, before, left⟩ := splits one
    obtain ⟨_, _, rfl, here, _⟩ := splits left
    obtain ⟨_, _, rfl, before', left⟩ := splits other
    obtain ⟨_, _, rfl, there, _⟩ := splits left
    rw [kept values before, kept values before', ← List.append_assoc, ← List.append_assoc]
    exact .among (ih here there) values
  | label _ ih =>
    intro r r' is is' one other
    obtain ⟨_, rfl, before⟩ := single one
    obtain ⟨_, rfl, after⟩ := single other
    obtain ⟨_, _, _, rfl, inside⟩ := label_there before
    obtain ⟨_, _, _, rfl, inside'⟩ := label_there after
    exact .label (ih inside inside')
  | handler _ ih =>
    intro r r' is is' one other
    obtain ⟨_, rfl, before⟩ := single one
    obtain ⟨_, rfl, after⟩ := single other
    obtain ⟨_, _, _, rfl, inside⟩ := handler_there before
    obtain ⟨_, _, _, rfl, inside'⟩ := handler_there after
    exact .handler (ih inside inside')
  | frame _ ih =>
    intro r r' is is' one other
    obtain ⟨_, rfl, before⟩ := single one
    obtain ⟨_, rfl, after⟩ := single other
    obtain ⟨_, _, _, rfl, inside⟩ := frame_there before
    obtain ⟨_, _, _, rfl, inside'⟩ := frame_there after
    exact .frame (ih inside inside')

theorem host_moved (leads : ∀ m, (ways m).Leads m) [Hosted] {start next : config} (h : Amid HostCall start next) : Direct start.1.1 → direct start.2 = true →
    Amid HostCall (movedConfig ways start) (movedState ways next.1, code ways (ways start.1.2.MODULE).numbers next.2) ∧ Rests start.1 next.1 ∧ direct next.2 = true := by
  have stands : ∀ {z : state} {address : funcaddr} {name : String}, HostAt z address name → HostAt (movedState ways z) address name := fun ⟨named, callee, found, host⟩ =>
    ⟨named, _, function_moved found, by simp only [moved, host]⟩
  induction h <;> intro all named
  case here call =>
    cases call with
    | write at_ place kept world => exact ⟨.here (.write (stands at_) ((leads _).memory.trans place) kept world), ⟨rfl, rfl⟩, rfl⟩
    | exit at_ => exact ⟨.here (.exit (stands at_)), ⟨rfl, rfl⟩, rfl⟩
  case among values ih =>
    simp only [direct_append, Bool.and_eq_true] at named
    obtain ⟨goes, rests, still⟩ := ih all named.1.2
    simp only [movedConfig, code_append, code_all_values values] at goes ⊢
    exact ⟨.among goes values, rests, by simp only [direct_append, named, still]; rfl⟩
  case label ih =>
    simp only [direct, directly, Bool.and_eq_true] at named
    obtain ⟨goes, rests, still⟩ := ih all named.1.2
    exact ⟨.label goes, rests, by simp only [direct, directly, named, still]; rfl⟩
  case handler ih =>
    simp only [direct, directly, Bool.and_eq_true] at named
    obtain ⟨goes, rests, still⟩ := ih all named.1
    exact ⟨.handler goes, rests, by simp only [direct, directly, still]; rfl⟩
  case frame s own _ s' own' _ _ _ _ ih =>
    simp only [direct, directly, Bool.and_eq_true] at named
    obtain ⟨goes, rests, still⟩ := ih all named.1
    refine ⟨?_, ⟨rests.1, rfl⟩, by simp only [direct, directly, still]; rfl⟩
    have same : own'.MODULE = own.MODULE := rests.2
    simp only [movedConfig, code, step, same]
    refine .frame ?_
    simpa only [movedConfig, movedState, movedFrame, same] using goes
theorem move_moved (leads : ∀ m, (ways m).Leads m) [Hosted] {start next : config} (h : Moves start next) (all : Direct start.1.1) (named : direct start.2 = true) :
    Moves (movedConfig ways start) (movedConfig ways next) ∧ Direct next.1.1 ∧ direct next.2 = true ∧ next.1.2.MODULE = start.1.2.MODULE := by
  have carried : ∀ {to : config}, to = next → Rests start.1 to.1 → Direct to.1.1 := fun _ rests => by unfold Direct; rw [rests.1]; exact all
  cases h with
  | own goes kept =>
    obtain ⟨goes, rests, still⟩ := step_moved leads goes all named
    refine ⟨?_, carried rfl rests, still, rests.2⟩
    rw [movedConfig.eq_1 ways next, rests.2]
    exact .own goes fun refused => kept (refused_there refused rfl rfl)
  | host goes =>
    obtain ⟨goes, rests, still⟩ := host_moved leads goes all named
    refine ⟨?_, carried rfl rests, still, rests.2⟩
    rw [movedConfig.eq_1 ways next, rests.2]
    exact .host goes
/-- A run of code in linked instances is a run, of as many steps, of the code read in the instance they are joined to. -/
theorem run_moved (leads : ∀ m, (ways m).Leads m) [Hosted] {start stop : config} (h : Takes n start stop) : Direct start.1.1 → direct start.2 = true → Takes n (movedConfig ways start) (movedConfig ways stop) ∧ Direct stop.1.1 := by
  induction h with
  | none => exact fun all _ => ⟨.none, all⟩
  | step goes _ ih =>
    intro all named
    obtain ⟨goes, all, named, _⟩ := move_moved leads goes all named
    have ⟨rest, all⟩ := ih all named
    exact ⟨.step goes rest, all⟩
theorem reference_moved {of : reftype} (h : Ref_ok s a of) : Ref_ok (movedStore ways s) a of := by
  induction h with
  | func_ found => exact .func_ (by rw [← found]; simp only [movedStore, Array.getElem?_map, Option.map_map]; rfl)
  | extern _ some_ ih => exact .extern ih some_
  | sub _ below fits ih => exact .sub ih below fits
  | null => exact .null
  | i31 => exact .i31
  | host => exact .host
  | struct_ found => exact .struct_ found
  | array_ found => exact .array_ found
  | exn found => exact .exn found
theorem given_moved {of : valtype} (h : Val_ok s v of) : Val_ok (movedStore ways s) v of := by
  cases h with
  | num h => cases h; exact .num .const
  | vec h => cases h; exact .vec .const
  | ref h => exact .ref (reference_moved h)
/-- A finished call of a function from outside is one of it as it stands in the joined instance. -/
theorem call_moved (leads : ∀ m, (ways m).Leads m) [Hosted] (empty : (ways ⟨#[], #[], #[], #[], #[], #[], #[], #[], #[]⟩).home = ⟨#[], #[], #[], #[], #[], #[], #[], #[], #[]⟩) (all : Direct s) {now : store}
    (h : ∃ start stop steps, Invoke_ s address words start ∧ Takes steps start stop ∧ steps < 2 ^ 62 ∧ stop.2 = result_to_instrs (.VALS answer) ∧ stop.1.1 = now) :
    (∃ start stop steps, Invoke_ (movedStore ways s) address words start ∧ Takes steps start stop ∧ steps < 2 ^ 62 ∧ stop.2 = result_to_instrs (.VALS answer) ∧ stop.1.1 = movedStore ways now) ∧ Direct now := by
  obtain ⟨_, stop, steps, call, runs, short, ends, rfl⟩ := h
  cases call with
  | mk found expands fits size =>
    have ⟨goes, still⟩ := run_moved leads runs all (by simp only [direct_append, direct_values]; rfl)
    refine ⟨⟨_, _, steps, ?_, goes, short, ?_, rfl⟩, still⟩
    · simp only [movedConfig, movedState, movedFrame, empty, code_append, code_values, code, step]
      exact .mk (fi := moved ways _) (function_moved (z := (s, ⟨#[], ⟨#[], #[], #[], #[], #[], #[], #[], #[], #[]⟩⟩)) found) expands (fun i v t one other => given_moved (fits i v t one other)) size
    · simp only [movedConfig, ends, result_to_instrs]; exact code_values _
rests_on call_moved
end Language.Wasm
