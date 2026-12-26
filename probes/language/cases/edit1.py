#!/usr/bin/env python3
from pathlib import Path
p=Path("instructions.lean"); t=p.read_text()
def sub(a,b,n=1):
    global t
    assert t.count(a)>=1,(a[:60],t.count(a))
    t=t.replace(a,b) if n==0 else t.replace(a,b,n)
sub("open _root_.Wasm\n","open _root_.Wasm\nvariable [Hosted]\nset_option linter.unusedSectionVars false\n")
sub("""/-- A step among values before""","""theorem call_not_values {start next : config} (call : Amid HostCall start next) : ¬ Values start.2 := by
  induction call with
  | here call => intro known; cases call <;> simp [Values, instr_is_val, or_imp, forall_and] at known
  | among _ _ ih => intro known; exact ih fun value member => known value (by simp [member])
  | _ => intro known; simp [Values, instr_is_val] at known

/-- A step among values before""")
sub("/-- Every step the specification allows an","/-- Every step the specification and the host allow an")
sub("start next : config}, Step start next → ∀ {taken}, Values taken → start.2","start next : config}, Moves start next → ∀ {taken}, Values taken → start.2")
sub("  | .CALL_REF _ => fun z held after given => after = z ∧ ((held","""  /- a call of the host's own function, else of one of a module's or of none -/
  | .CALL_REF type => fun z held after given => HostCall (z, held ++ [.CALL_REF type]) (after, given) ∨ after = z ∧ ((held""")
sub("  | .REF_FUNC x => fun z held after given => ∃ address,","""  | .MEMORY_SIZE x => fun z held after given => ∃ kept pages, held = [] ∧ after = z ∧ mem_z z x = some kept ∧ kept.BYTES.size = pages * (64 * Ki) ∧
      given = [.CONST (numval.ofBits kept.TYPE.at_.toNumtype (UInt64.ofNat pages))]
  /- memory is given: of a run in which it is refused nothing is said -/
  | .MEMORY_GROW x => fun z held after given => ∃ n kept more, ∃ kind : addrtype, held = [.CONST n] ∧ n.ntype = kind.toNumtype ∧ mem_z z x = some kept ∧
      growmem kept n.toBits.toNat = some more ∧ with_meminst z x more = some after ∧ given = [.CONST (numval.ofBits kind.toNumtype (UInt64.ofNat (kept.BYTES.size / (64 * Ki))))]
  | .LOAD type none x place => fun z held after given => ∃ i kept, held = [.CONST i] ∧ after = z ∧ mem_z z x = some kept ∧
      ((i.toBits.toNat + place.offset.toNat + size_ type / 8 > kept.BYTES.size ∧ given = [.TRAP]) ∨ (i.toBits.toNat + place.offset.toNat + size_ type / 8 ≤ kept.BYTES.size ∧
        given = [.CONST (nbytes_decode type ((kept.BYTES.toList.drop (i.toBits.toNat + place.offset.toNat)).take (size_ type / 8)))]))
  | .STORE type none x place => fun z held after given => ∃ i value kept, held = [.CONST i, .CONST value] ∧ mem_z z x = some kept ∧
      ((i.toBits.toNat + place.offset.toNat + size_ type / 8 > kept.BYTES.size ∧ after = z ∧ given = [.TRAP]) ∨ (i.toBits.toNat + place.offset.toNat + size_ type / 8 ≤ kept.BYTES.size ∧
        with_mem z x (i.toBits.toNat + place.offset.toNat) (size_ type / 8) (ByteArray.mk (nbytes_encode value).toArray) = some after ∧ given = []))
  | .STORE type (some narrow) x place => fun z held after given => ∃ i value kept, held = [.CONST i, .CONST value] ∧ mem_z z x = some kept ∧
      ((i.toBits.toNat + place.offset.toNat + narrow.size.toNat / 8 > kept.BYTES.size ∧ after = z ∧ given = [.TRAP]) ∨ (i.toBits.toNat + place.offset.toNat + narrow.size.toNat / 8 ≤ kept.BYTES.size ∧
        with_mem z x (i.toBits.toNat + place.offset.toNat) (narrow.size.toNat / 8) (ByteArray.mk (ibytes_ narrow.size.toNat (wrap__ (size_ type) narrow.size.toNat value.toBits.toNat)).toArray) = some after ∧ given = []))
  | .REF_FUNC x => fun z held after given => ∃ address,""")
i=t.index("theorem follows : Follows")
h,b=t[:i],t[i:]
b=b.replace("""theorem follows : Follows instruction (does instruction) := by
  intro start next step
  induction step with""","""theorem own_follows {start next : config} (step : Step start next) : ¬ Amid Refusal start next → ∀ {taken}, Values taken → start.2 = taken ++ [instruction] →
    ∃ under held given, taken = under ++ held ∧ next.2 = under ++ given ∧ does instruction start.1 held next.1 given := by
  induction step with""")
b=b.replace("intro taken known same","intro kept taken known same")
b=b.replace("  | ctxt_instrs step _ _ ih =>","  | ctxt_instrs step among _ ih =>").replace(":= ih (taken := fewer)",":= ih (fun refused => kept (.among refused among)) (taken := fewer)")
b=b.replace("case call_ref_null => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩","case call_ref_null => exact .inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩")
b=b.replace("case call_ref_func => exact ⟨rfl, .inr ⟨_, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by omega, rfl, by simp_all⟩⟩","case call_ref_func => exact .inr ⟨rfl, .inr ⟨_, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by omega, rfl, by simp_all⟩⟩")
b=b.replace("""    case struct_get_struct =>""","""    case memory_size => exact ⟨_, _, rfl, rfl, by assumption, by assumption, rfl⟩
    case load_num_oob => exact ⟨_, _, rfl, rfl, by assumption, .inl ⟨by assumption, rfl⟩⟩
    case load_num_val is => exact ⟨_, _, rfl, rfl, by assumption, .inr ⟨by assumption, by rw [is]⟩⟩
    case struct_get_struct =>""")
b=b.replace("""  | _ => intro kept""","""  | memory_grow_succeed => intro kept taken known same; root same; exact ⟨_, _, _, _, rfl, by assumption, by assumption, by assumption, by assumption, rfl⟩
  | memory_grow_fail is => intro kept; exact absurd (is ▸ .here .grow) kept
  | store_num_oob => intro kept taken known same; root same; exact ⟨_, _, _, rfl, by assumption, .inl ⟨by assumption, rfl, rfl⟩⟩
  | store_num_val => intro kept taken known same; root same; exact ⟨_, _, _, rfl, by assumption, .inr ⟨by assumption, by assumption, rfl⟩⟩
  | store_pack_oob => intro kept taken known same; root same; exact ⟨_, _, _, rfl, by assumption, .inl ⟨by assumption, rfl, rfl⟩⟩
  | store_pack_val => intro kept taken known same; root same; exact ⟨_, _, _, rfl, by assumption, .inr ⟨by assumption, by assumption, rfl⟩⟩
  | _ => intro kept""")
b=b.replace("end Language.Wasm","""theorem call_follows {start next : config} (call : Amid HostCall start next) : ∀ {taken}, Values taken → start.2 = taken ++ [instruction] →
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
end Language.Wasm""")
t=h+b
p.write_text(t)
