/- What each instruction does to the stack, read off the specification's rules backwards: whatever step the relation allows
   an instruction after some values, it is the one named here. -/
import runs
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false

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

theorem call_not_values {start next : config} (call : Amid HostCall start next) : ¬ Values start.2 := by
  induction call with
  | here call => intro known; cases call <;> simp [Values, instr_is_val, or_imp, forall_and] at known
  | among _ _ ih => intro known; exact ih fun value member => known value (by simp [member])
  | _ => intro known; simp [Values, instr_is_val] at known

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

/-- Every step the specification and the host allow an instruction on the last of some values is one of this rule. -/
def Follows (instruction : instr) (rule : Rule) : Prop :=
  ∀ {start next : config}, Moves start next → ∀ {taken}, Values taken → start.2 = taken ++ [instruction] →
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
  | .GLOBAL_SET x => fun z held after given => ∃ value, with_global z x value = some after ∧ held = [val_to_instr value] ∧ given = []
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
  | .TRY_TABLE type catches body => fun z held after given => ∃ values takes gives, blocktype_ z type = some (takes, gives) ∧ values.length = takes.length ∧
      held = vals_to_instrs values ∧ after = z ∧ given = [.HANDLER_ gives.length catches [.LABEL_ gives.length [] (vals_to_instrs values ++ body)]]
  | .CALL x => fun z held after given => ∃ address callee, (moduleinst_z z).FUNCS[x.toNat]? = some address ∧ (funcinst_z z)[address]? = some callee ∧
      held = [] ∧ after = z ∧ given = [.REF_FUNC_ADDR address, .CALL_REF (.deftype callee.TYPE)]
  | .RETURN_CALL x => fun z held after given => ∃ address callee, (moduleinst_z z).FUNCS[x.toNat]? = some address ∧ (funcinst_z z)[address]? = some callee ∧
      held = [] ∧ after = z ∧ given = [.REF_FUNC_ADDR address, .RETURN_CALL_REF (.deftype callee.TYPE)]
  /- a call of the host's own function, else of one of a module's or of none -/
  | .CALL_REF type => fun z held after given => HostCall (z, held ++ [.CALL_REF type]) (after, given) ∨ after = z ∧ ((held = [.REF_NULL_ADDR] ∧ given = [.TRAP]) ∨
      ∃ values address callee takes gives place locals body, (funcinst_z z)[address]? = some callee ∧ expanddt callee.TYPE = some (.FUNC takes gives) ∧
        callee.CODE = .wasm (.mk place locals body) ∧ values.length = takes.length ∧ held = vals_to_instrs values ++ [.REF_FUNC_ADDR address] ∧
        given = [.FRAME_ gives.length { LOCALS := (values.map some ++ locals.map fun l => default_val l.t).toArray, MODULE := callee.MODULE } [.LABEL_ gives.length [] body]])
  | .THROW x => fun z held after given => ∃ values tag type takes place, tag_z z x = some tag ∧ as_deftype tag.TYPE = some type ∧ expanddt type = some (.FUNC takes []) ∧
      (moduleinst_z z).TAGS[x.toNat]? = some place ∧ values.length = takes.length ∧ held = vals_to_instrs values ∧ after = add_exninst z #[⟨place, values.toArray⟩] ∧ given = [.REF_EXN_ADDR (exninst_z z).size, .THROW_REF]
  | .REF_IS_NULL => fun z held after given => ∃ value r, held = [value] ∧ instr_is_ref value = some r ∧ after = z ∧
      ((r = .REF_NULL_ADDR ∧ given = [.CONST (.I32 1)]) ∨ (r ≠ .REF_NULL_ADDR ∧ given = [.CONST (.I32 0)]))
  | .REF_EQ => fun z held after given => ∃ one two r r', held = [one, two] ∧ instr_is_ref one = some r ∧ instr_is_ref two = some r' ∧ after = z ∧
      ((r = r' ∧ given = [.CONST (.I32 1)]) ∨ (r ≠ r' ∧ given = [.CONST (.I32 0)]))
  | .REF_AS_NON_NULL => fun z held after given => ∃ value r, held = [value] ∧ instr_is_ref value = some r ∧ after = z ∧ ((r = .REF_NULL_ADDR ∧ given = [.TRAP]) ∨ (r ≠ .REF_NULL_ADDR ∧ given = [value]))
  /- a cast gives its own value, or it traps where the value is of no type below the one it names -/
  | .REF_CAST type => fun z held after given => ∃ value r, held = [value] ∧ instr_is_ref value = some r ∧ after = z ∧
      (given = [value] ∨ (¬ Ref_ok (state_store z) r (inst_reftype (state_frame z).MODULE type) ∧ given = [.TRAP]))
  | .REF_TEST type => fun z held after given => ∃ value r, held = [value] ∧ instr_is_ref value = some r ∧ after = z ∧
      (given = [.CONST (.I32 1)] ∨ (¬ Ref_ok (state_store z) r (inst_reftype (state_frame z).MODULE type) ∧ given = [.CONST (.I32 0)]))
  | .STRUCT_GET sign _ place => fun z held after given => after = z ∧ ((held = [.REF_NULL_ADDR] ∧ given = [.TRAP]) ∨
      ∃ address kept type field value, held = [.REF_STRUCT_ADDR address] ∧ (structinst_z z)[address]? = some kept ∧ kept.FIELDS[place.toNat]? = some field ∧
        unpackfield_ type sign field = some value ∧ given = [val_to_instr value])
  | .STRUCT_NEW x => fun z held after given => ∃ values type fields packed, type_z z x = some type ∧ expanddt type = some (.STRUCT fields) ∧ values.length = fields.length ∧
      (fields.zip values).mapM (fun (field, value) => packfield_ field.zt value) = some packed ∧ held = vals_to_instrs values ∧
      after = add_structinst z #[⟨type, packed.toArray⟩] ∧ given = [.REF_STRUCT_ADDR (structinst_z z).size]
  | .STRUCT_SET x place => fun z held after given => ∃ value, (held = [.REF_NULL_ADDR, val_to_instr value] ∧ after = z ∧ given = [.TRAP]) ∨
      ∃ address type fields field packed, held = [.REF_STRUCT_ADDR address, val_to_instr value] ∧ type_z z x = some type ∧ expanddt type = some (.STRUCT fields) ∧
        fields[place.toNat]? = some field ∧ packfield_ field.zt value = some packed ∧ with_struct z address place.toNat packed = some after ∧ given = []
  | .CVTOP to source operation => fun z held after given => ∃ a, held = [.CONST a] ∧ a.ntype = source ∧ after = z ∧
      ((∃ r ∈ cvtop_dispatch source to operation a.toBits, given = [.CONST (numval.ofBits to r)]) ∨ (cvtop_dispatch source to operation a.toBits = [] ∧ given = [.TRAP]))
  | .ARRAY_LEN => fun z held after given => after = z ∧ ((held = [.REF_NULL_ADDR] ∧ given = [.TRAP]) ∨
      ∃ address kept, held = [.REF_ARRAY_ADDR address] ∧ (arrayinst_z z)[address]? = some kept ∧ given = [.CONST (.I32 (UInt32.ofNat kept.FIELDS.size))])
  | .ARRAY_GET sign _ => fun z held after given => ∃ i, after = z ∧ ((held = [.REF_NULL_ADDR, .CONST (.I32 i)] ∧ given = [.TRAP]) ∨
      ∃ address kept, held = [.REF_ARRAY_ADDR address, .CONST (.I32 i)] ∧ (arrayinst_z z)[address]? = some kept ∧ ((kept.FIELDS.size ≤ i.toNat ∧ given = [.TRAP]) ∨
        ∃ type field value, kept.FIELDS[i.toNat]? = some field ∧ unpackfield_ type sign field = some value ∧ given = [val_to_instr value]))
  | .ARRAY_SET x => fun z held after given => ∃ i value, (held = [.REF_NULL_ADDR, .CONST (.I32 i), val_to_instr value] ∧ after = z ∧ given = [.TRAP]) ∨
      ∃ address kept, held = [.REF_ARRAY_ADDR address, .CONST (.I32 i), val_to_instr value] ∧ (arrayinst_z z)[address]? = some kept ∧ ((kept.FIELDS.size ≤ i.toNat ∧ after = z ∧ given = [.TRAP]) ∨
        ∃ type item packed, type_z z x = some type ∧ expanddt type = some (.ARRAY item) ∧ i.toNat < kept.FIELDS.size ∧ packfield_ item.zt value = some packed ∧ with_array z address i.toNat packed = some after ∧ given = [])
  | .ARRAY_NEW_FIXED x n => fun z held after given => ∃ values type item packed, type_z z x = some type ∧ expanddt type = some (.ARRAY item) ∧ values.length = n.toNat ∧
      values.mapM (fun value => packfield_ item.zt value) = some packed ∧ held = vals_to_instrs values ∧ after = add_arrayinst z #[⟨type, packed.toArray⟩] ∧ given = [.REF_ARRAY_ADDR (arrayinst_z z).size]
  | .ARRAY_NEW_DEFAULT x => fun z held after given => ∃ n type item value, held = [.CONST (.I32 n)] ∧ after = z ∧ type_z z x = some type ∧ expanddt type = some (.ARRAY item) ∧
      default_val (unpack_ item.zt) = some value ∧ given = List.replicate n.toNat (val_to_instr value) ++ [.ARRAY_NEW_FIXED x n]
  /- the bytes of a data segment, read as items; an item of 128 bits is no number, and what it is read as is left open -/
  | .ARRAY_NEW_DATA x y => fun z held after given => ∃ i n type item data width, held = [.CONST (.I32 i), .CONST (.I32 n)] ∧ after = z ∧ type_z z x = some type ∧ expanddt type = some (.ARRAY item) ∧
      data_z z y = some data ∧ zsize item.zt = some width ∧ ((data.BYTES.size < i.toNat + n.toNat * (width / 8) ∧ given = [.TRAP]) ∨ (∃ wide, cunpack item.zt = some (.vectype wide)) ∨
        ∃ kind words, cunpack item.zt = some (.numtype kind) ∧ (List.range n.toNat).mapM (fun k => inv_zbytes_ item.zt ((data.BYTES.toList.drop (i.toNat + k * (width / 8))).take (width / 8))) = some words ∧
          given = words.map (fun word => .CONST (numval.ofBits kind (UInt64.ofNat (cunpacknum_ item.zt word)))) ++ [.ARRAY_NEW_FIXED x n])
  /- a copy traps where one of the two is missing or too short; else it moves one item and copies the others, from the side that overwrites nothing still to be read -/
  | .ARRAY_COPY x y => fun z held after given => ∃ one other i j n, held = [one, .CONST (.I32 i), other, .CONST (.I32 j), .CONST (.I32 n)] ∧ after = z ∧
      ((given = [.TRAP] ∧ (one = .REF_NULL_ADDR ∨ other = .REF_NULL_ADDR ∨ (∃ address kept, one = .REF_ARRAY_ADDR address ∧ (arrayinst_z z)[address]? = some kept ∧ kept.FIELDS.size < i.toNat + n.toNat) ∨
          ∃ address kept, other = .REF_ARRAY_ADDR address ∧ (arrayinst_z z)[address]? = some kept ∧ kept.FIELDS.size < j.toNat + n.toNat)) ∨
        ∃ a b, one = .REF_ARRAY_ADDR a ∧ other = .REF_ARRAY_ADDR b ∧ ((n = 0 ∧ given = []) ∨ (n ≠ 0 ∧ ∃ type item, type_z z y = some type ∧ expanddt type = some (.ARRAY item) ∧
          ((i.toNat ≤ j.toNat ∧ given = [.REF_ARRAY_ADDR a, .CONST (.I32 i), .REF_ARRAY_ADDR b, .CONST (.I32 j), .ARRAY_GET (sx_of_zt item.zt) y, .ARRAY_SET x,
              .REF_ARRAY_ADDR a, .CONST (.I32 (i + 1)), .REF_ARRAY_ADDR b, .CONST (.I32 (j + 1)), .CONST (.I32 (n - 1)), .ARRAY_COPY x y]) ∨
            (j.toNat < i.toNat ∧ given = [.REF_ARRAY_ADDR a, .CONST (.I32 (i + n - 1)), .REF_ARRAY_ADDR b, .CONST (.I32 (j + n - 1)), .ARRAY_GET (sx_of_zt item.zt) y, .ARRAY_SET x,
              .REF_ARRAY_ADDR a, .CONST (.I32 i), .REF_ARRAY_ADDR b, .CONST (.I32 j), .CONST (.I32 (n - 1)), .ARRAY_COPY x y])))))
  | .REF_NULL _ => fun z held after given => held = [] ∧ after = z ∧ given = [.REF_NULL_ADDR]
  /- a call of what a table holds: that is read, cast to the function's type and called -/
  | .CALL_INDIRECT x type => fun z held after given => held = [] ∧ after = z ∧ given = [.TABLE_GET x, .REF_CAST (type.toSynreftype (some .NULL)), .CALL_REF type]
  | .TABLE_GET x => fun z held after given => ∃ n table, held = [.CONST n] ∧ after = z ∧ table_z z x = some table ∧
      ((table.REFS.size ≤ n.toBits.toNat ∧ given = [.TRAP]) ∨ ∃ r, table.REFS[n.toBits.toNat]? = some r ∧ given = [val_to_instr (.ref r)])
  | .TABLE_SET x => fun z held after given => ∃ n value r table, held = [.CONST n, value] ∧ instr_is_ref value = some r ∧ table_z z x = some table ∧
      ((table.REFS.size ≤ n.toBits.toNat ∧ after = z ∧ given = [.TRAP]) ∨ (n.toBits.toNat < table.REFS.size ∧ with_table z x n.toBits.toNat r = some after ∧ given = []))
  /- a table may refuse to grow and gives -1 then -/
  | .TABLE_GROW x => fun z held after given => ∃ n value r, ∃ kind : addrtype, held = [value, .CONST n] ∧ instr_is_ref value = some r ∧ n.ntype = kind.toNumtype ∧
      ((∃ table grown, table_z z x = some table ∧ growtable table n.toBits.toNat r = some grown ∧ with_tableinst z x grown = some after ∧ given = [.CONST (numval.ofBits kind.toNumtype (UInt64.ofNat table.REFS.size))]) ∨
        (after = z ∧ given = [.CONST (numval.ofBits kind.toNumtype (UInt64.ofNat (inv_signed_ (size_ kind.toNumtype) (-1))))]))
  /- a stretch of a segment put into a table: it traps where one of the two is too short, else it writes the first and goes on with the others -/
  | .TABLE_INIT x y => fun z held after given => ∃ i j n, ∃ kind : addrtype, held = [.CONST i, .CONST (.I32 j), .CONST (.I32 n)] ∧ i.ntype = kind.toNumtype ∧ after = z ∧
      ((given = [.TRAP] ∧ ∃ table segment, table_z z x = some table ∧ elem_z z y = some segment ∧ (i.toBits.toNat + n.toNat > table.REFS.size ∨ j.toNat + n.toNat > segment.REFS.size)) ∨
        ((∀ table, table_z z x = some table → ∀ segment, elem_z z y = some segment → ¬ (i.toBits.toNat + n.toNat > table.REFS.size ∨ j.toNat + n.toNat > segment.REFS.size)) ∧
          ((n = 0 ∧ given = []) ∨ (n ≠ 0 ∧ ∃ segment r, elem_z z y = some segment ∧ segment.REFS[j.toNat]? = some r ∧
            given = [.CONST i, val_to_instr (.ref r), .TABLE_SET x, .CONST (numval.ofBits kind.toNumtype (i.toBits + 1)), .CONST (.I32 (j + 1)), .CONST (.I32 (n - 1)), .TABLE_INIT x y]))))
  | .MEMORY_SIZE x => fun z held after given => ∃ kept pages, held = [] ∧ after = z ∧ mem_z z x = some kept ∧ kept.BYTES.size = pages * (64 * Ki) ∧
      given = [.CONST (numval.ofBits kept.TYPE.at_.toNumtype (UInt64.ofNat pages))]
  /- memory is given: of a run in which it is refused nothing is said -/
  | .MEMORY_GROW x => fun z held after given => ∃ n kept more, ∃ kind : addrtype, held = [.CONST n] ∧ n.ntype = kind.toNumtype ∧ mem_z z x = some kept ∧
      growmem kept n.toBits.toNat = some more ∧ with_meminst z x more = some after ∧ given = [.CONST (numval.ofBits kind.toNumtype (UInt64.ofNat (kept.BYTES.size / (64 * Ki))))]
  | .LOAD type none x place => fun z held after given => ∃ i kept, held = [.CONST i] ∧ after = z ∧ mem_z z x = some kept ∧
      ((i.toBits.toNat + place.offset.toNat + size_ type / 8 > kept.BYTES.size ∧ given = [.TRAP]) ∨ (i.toBits.toNat + place.offset.toNat + size_ type / 8 ≤ kept.BYTES.size ∧
        given = [.CONST (nbytes_decode type ((kept.BYTES.toList.drop (i.toBits.toNat + place.offset.toNat)).take (size_ type / 8)))]))
  | .LOAD type (some narrow) x place => fun z held after given => ∃ i kept, held = [.CONST i] ∧ after = z ∧ mem_z z x = some kept ∧
      ((i.toBits.toNat + place.offset.toNat + narrow.size.toNat / 8 > kept.BYTES.size ∧ given = [.TRAP]) ∨ (
        ∃ c, ibytes_ narrow.size.toNat c = (kept.BYTES.toList.drop (i.toBits.toNat + place.offset.toNat)).take (narrow.size.toNat / 8) ∧
          given = [.CONST (numval.ofBits type (UInt64.ofNat (extend__ narrow.size.toNat (size_ type) narrow.sx c)))]))
  | .STORE type none x place => fun z held after given => ∃ i value kept, held = [.CONST i, .CONST value] ∧ mem_z z x = some kept ∧
      ((i.toBits.toNat + place.offset.toNat + size_ type / 8 > kept.BYTES.size ∧ after = z ∧ given = [.TRAP]) ∨ (i.toBits.toNat + place.offset.toNat + size_ type / 8 ≤ kept.BYTES.size ∧
        with_mem z x (i.toBits.toNat + place.offset.toNat) (size_ type / 8) (ByteArray.mk (nbytes_encode value).toArray) = some after ∧ given = []))
  | .STORE type (some narrow) x place => fun z held after given => ∃ i value kept, held = [.CONST i, .CONST value] ∧ mem_z z x = some kept ∧
      ((i.toBits.toNat + place.offset.toNat + narrow.size.toNat / 8 > kept.BYTES.size ∧ after = z ∧ given = [.TRAP]) ∨ (i.toBits.toNat + place.offset.toNat + narrow.size.toNat / 8 ≤ kept.BYTES.size ∧
        with_mem z x (i.toBits.toNat + place.offset.toNat) (narrow.size.toNat / 8) (ByteArray.mk (ibytes_ narrow.size.toNat (wrap__ (size_ type) narrow.size.toNat value.toBits.toNat)).toArray) = some after ∧ given = []))
  | .REF_FUNC x => fun z held after given => ∃ address, (moduleinst_z z).FUNCS[x.toNat]? = some address ∧ held = [] ∧ after = z ∧ given = [.REF_FUNC_ADDR address]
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

theorem own_follows {start next : config} (step : Step start next) : ¬ Refused start.2 next.2 → ∀ {taken}, Values taken → start.2 = taken ++ [instruction] →
    ∃ under held given, taken = under ++ held ∧ next.2 = under ++ given ∧ does instruction start.1 held next.1 given := by
  induction step with
  | ctxt_instrs step _ among ih =>
    intro kept taken known same
    obtain ⟨_, fewer, shape, split⟩ := context_last known (values_rest step) same
    obtain ⟨under, held, given, inner, gives, done⟩ := ih (fun refused => kept (.among refused among)) (taken := fewer) (fun value member => known value (by simp [split, member])) shape
    simp only at gives
    exact ⟨_ ++ under, held, given, by rw [split, inner, List.append_assoc], by simp_all, done⟩
  | pure step =>
    intro kept taken known same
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
    case ref_eq_null both => exact ⟨_, _, _, _, rfl, by assumption, by assumption, rfl, .inl ⟨both.1.trans both.2.symm, rfl⟩⟩
    case ref_eq_true => exact ⟨_, _, _, _, rfl, by assumption, by assumption, rfl, .inl ⟨rfl, rfl⟩⟩
    case ref_eq_false => exact ⟨_, _, _, _, rfl, by assumption, by assumption, rfl, .inr ⟨by assumption, rfl⟩⟩
    case ref_as_non_null_null => exact ⟨_, _, rfl, by assumption, rfl, .inl ⟨by assumption, rfl⟩⟩
    case ref_as_non_null_addr => exact ⟨_, _, rfl, by assumption, rfl, .inr ⟨by assumption, rfl⟩⟩
    case nop => exact ⟨rfl, rfl, rfl⟩
    case call_indirect => exact ⟨rfl, rfl, rfl⟩
    case unreachable => exact ⟨rfl, rfl, rfl⟩
    case br_if_true => exact ⟨_, rfl, rfl, by simp_all⟩
    case cvtop_val => exact ⟨_, rfl, by assumption, rfl, .inl ⟨_, by assumption, rfl⟩⟩
    case cvtop_trap => exact ⟨_, rfl, by assumption, rfl, .inr ⟨by assumption, rfl⟩⟩
    case br_if_false => exact ⟨_, rfl, rfl, by simp_all⟩
  | read step => 
    intro kept taken known same
    cases step
    case throw_ref_instrs => exact ⟨[], taken, _, rfl, rfl, by rw [amid known (by simp [Values, instr_is_val]) same rfl rfl]; trivial⟩
    all_goals root same
    case block => exact ⟨_, _, _, by assumption, by assumption, rfl, rfl, by simp_all⟩
    case loop => exact ⟨_, _, _, by assumption, by assumption, rfl, rfl, by simp_all⟩
    case try_table => exact ⟨_, _, _, by assumption, by assumption, rfl, rfl, by simp_all⟩
    case call => exact ⟨_, _, by assumption, by assumption, rfl, rfl, by simp_all⟩
    case return_call => exact ⟨_, _, by assumption, by assumption, rfl, rfl, by simp_all⟩
    case call_ref_null => exact .inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    case call_ref_func => exact .inr ⟨rfl, .inr ⟨_, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by omega, rfl, by simp_all⟩⟩
    case local_get => exact ⟨_, by assumption, rfl, rfl, rfl⟩
    case global_get => exact ⟨_, by assumption, rfl, rfl, rfl⟩
    case ref_cast_succeed => exact ⟨_, _, rfl, by assumption, rfl, .inl rfl⟩
    case ref_cast_fail => exact ⟨_, _, rfl, by assumption, rfl, .inr ⟨by assumption, rfl⟩⟩
    case ref_test_true => exact ⟨_, _, rfl, by assumption, rfl, .inl rfl⟩
    case ref_test_false => exact ⟨_, _, rfl, by assumption, rfl, .inr ⟨by assumption, rfl⟩⟩
    case struct_get_null => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    case array_get_null => exact ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
    case array_get_oob => exact ⟨_, rfl, .inr ⟨_, _, rfl, by assumption, .inl ⟨by assumption, rfl⟩⟩⟩
    case array_get_array => exact ⟨_, rfl, .inr ⟨_, _, rfl, by assumption, .inr ⟨_, _, _, by assumption, by assumption, rfl⟩⟩⟩
    case array_len_null => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    case array_len_array => exact ⟨rfl, .inr ⟨_, _, rfl, by assumption, rfl⟩⟩
    case array_new_default => exact ⟨_, _, _, _, rfl, rfl, by assumption, by assumption, by assumption, rfl⟩
    case array_new_data_oob => exact ⟨_, _, _, _, _, _, rfl, rfl, by assumption, by assumption, by assumption, by assumption, .inl ⟨by assumption, rfl⟩⟩
    case array_new_data_num => exact ⟨_, _, _, _, _, _, rfl, rfl, by assumption, by assumption, by assumption, by assumption, .inr (.inr ⟨_, _, by assumption, by assumption, rfl⟩)⟩
    case array_new_data_vec => exact ⟨_, _, _, _, _, _, rfl, rfl, by assumption, by assumption, by assumption, by assumption, .inr (.inl ⟨_, by assumption⟩)⟩
    case array_copy_null1 => exact ⟨_, _, _, _, _, rfl, rfl, .inl ⟨rfl, .inl rfl⟩⟩
    case array_copy_null2 => exact ⟨_, _, _, _, _, rfl, rfl, .inl ⟨rfl, .inr (.inl rfl)⟩⟩
    case array_copy_oob1 => exact ⟨_, _, _, _, _, rfl, rfl, .inl ⟨rfl, .inr (.inr (.inl ⟨_, _, rfl, by assumption, by assumption⟩))⟩⟩
    case array_copy_oob2 => exact ⟨_, _, _, _, _, rfl, rfl, .inl ⟨rfl, .inr (.inr (.inr ⟨_, _, rfl, by assumption, by assumption⟩))⟩⟩
    case array_copy_zero => exact ⟨_, _, _, _, _, rfl, rfl, .inr ⟨_, _, rfl, rfl, .inl ⟨by assumption, rfl⟩⟩⟩
    case array_copy_le => exact ⟨_, _, _, _, _, rfl, rfl, .inr ⟨_, _, rfl, rfl, .inr ⟨by assumption, _, _, by assumption, by assumption, .inl ⟨by assumption, rfl⟩⟩⟩⟩
    case array_copy_gt => exact ⟨_, _, _, _, _, rfl, rfl, .inr ⟨_, _, rfl, rfl, .inr ⟨by assumption, _, _, by assumption, by assumption, .inr ⟨by assumption, rfl⟩⟩⟩⟩
    case table_get_oob => exact ⟨_, _, rfl, rfl, by assumption, .inl ⟨by assumption, rfl⟩⟩
    case table_get_val => exact ⟨_, _, rfl, rfl, by assumption, .inr ⟨_, by assumption, rfl⟩⟩
    case ref_null => exact ⟨rfl, rfl, rfl⟩
    case ref_func => exact ⟨_, by assumption, rfl, rfl, rfl⟩
    case table_init_oob => exact ⟨_, _, _, _, rfl, by assumption, rfl, .inl ⟨rfl, _, _, by assumption, by assumption, by assumption⟩⟩
    case table_init_zero => exact ⟨_, _, _, _, rfl, by assumption, rfl, .inr ⟨by assumption, .inl ⟨by assumption, rfl⟩⟩⟩
    case table_init_succ => exact ⟨_, _, _, _, rfl, by assumption, rfl, .inr ⟨by assumption, .inr ⟨by assumption, _, _, by assumption, by assumption, rfl⟩⟩⟩
    case memory_size => exact ⟨_, _, rfl, rfl, by assumption, by assumption, rfl⟩
    case load_num_oob => exact ⟨_, _, rfl, rfl, by assumption, .inl ⟨by assumption, rfl⟩⟩
    case load_num_val => exact ⟨_, _, rfl, rfl, by assumption, .inr ⟨by assumption, by simp_all⟩⟩
    case load_pack_oob => exact ⟨_, _, rfl, rfl, by assumption, .inl ⟨by assumption, rfl⟩⟩
    case load_pack_val => exact ⟨_, _, rfl, rfl, by assumption, .inr ⟨_, by assumption, rfl⟩⟩
    case struct_get_struct => exact ⟨rfl, .inr ⟨_, _, _, _, _, rfl, by assumption, by assumption, by assumption, rfl⟩⟩
  | local_set | global_set => intro kept taken known same; root same; exact ⟨_, by assumption, rfl, rfl⟩
  | throw => intro kept taken known same; root same; exact ⟨_, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by omega, rfl, rfl, by simp_all⟩
  | struct_new => intro kept taken known same; root same; exact ⟨_, _, _, _, by assumption, by assumption, by omega, by assumption, rfl, rfl, by simp_all⟩
  | struct_set_null => intro kept taken known same; root same; exact ⟨_, .inl ⟨rfl, rfl, rfl⟩⟩
  | struct_set_struct => intro kept taken known same; root same; exact ⟨_, .inr ⟨_, _, _, _, _, rfl, by assumption, by assumption, by assumption, by assumption, by assumption, rfl⟩⟩
  | array_new_fixed => intro kept taken known same; root same; exact ⟨_, _, _, _, by assumption, by assumption, by assumption, by assumption, rfl, rfl, by simp_all⟩
  | array_set_null => intro kept taken known same; root same; exact ⟨_, _, .inl ⟨rfl, rfl, rfl⟩⟩
  | array_set_oob => intro kept taken known same; root same; exact ⟨_, _, .inr ⟨_, _, rfl, by assumption, .inl ⟨by assumption, rfl, rfl⟩⟩⟩
  | array_set_array => intro kept taken known same; root same; exact ⟨_, _, .inr ⟨_, _, rfl, by assumption, .inr ⟨_, _, _, by assumption, by assumption, by assumption, by assumption, by assumption, rfl⟩⟩⟩
  | table_set_oob => intro kept taken known same; root same; exact ⟨_, _, _, _, rfl, by assumption, by assumption, .inl ⟨by assumption, rfl, rfl⟩⟩
  | table_set_val => intro kept taken known same; root same; exact ⟨_, _, _, _, rfl, by assumption, by assumption, .inr ⟨by assumption, by assumption, rfl⟩⟩
  | table_grow_succeed => intro kept taken known same; root same; exact ⟨_, _, _, _, rfl, by assumption, by assumption, .inl ⟨_, _, by assumption, by assumption, by assumption, rfl⟩⟩
  | table_grow_fail => intro kept taken known same; root same; exact ⟨_, _, _, _, rfl, by assumption, by assumption, .inr ⟨rfl, rfl⟩⟩
  | memory_grow_succeed => intro kept taken known same; root same; exact ⟨_, _, _, _, rfl, by assumption, by assumption, by assumption, by assumption, rfl⟩
  | memory_grow_fail is => intro kept; exact absurd (is ▸ .grow) kept
  | store_num_oob => intro kept taken known same; root same; exact ⟨_, _, _, rfl, by assumption, .inl ⟨by assumption, rfl, rfl⟩⟩
  | store_num_val => intro kept taken known same; root same; exact ⟨_, _, _, rfl, by assumption, .inr ⟨by assumption, by assumption, rfl⟩⟩
  | store_pack_oob => intro kept taken known same; root same; exact ⟨_, _, _, rfl, by assumption, .inl ⟨by assumption, rfl, rfl⟩⟩
  | store_pack_val => intro kept taken known same; root same; exact ⟨_, _, _, rfl, by assumption, .inr ⟨by assumption, by assumption, rfl⟩⟩
  | _ => intro kept taken known same; root same
theorem call_follows {start next : config} (call : Amid HostCall start next) : ∀ {taken}, Values taken → start.2 = taken ++ [instruction] →
    ∃ under held given, taken = under ++ held ∧ next.2 = under ++ given ∧ does instruction start.1 held next.1 given := by
  induction call with
  | here call =>
    intro taken known same
    have whole := call
    cases call <;> (root same; exact .inl whole)
  | among inner _ ih =>
    intro taken known same
    obtain ⟨_, fewer, shape, split⟩ := context_last known (call_not_values inner) same
    obtain ⟨under, held, given, inner, gives, done⟩ := ih (taken := fewer) (fun value member => known value (by simp [split, member])) shape
    simp only at gives
    exact ⟨_ ++ under, held, given, by rw [split, inner, List.append_assoc], by simp_all, done⟩
  | _ => intro taken known same; root same
theorem follows : Follows instruction (does instruction) := by
  intro start next step
  cases step with
  | own step kept => exact own_follows step kept
  | host call => exact call_follows call
end Language.Wasm
