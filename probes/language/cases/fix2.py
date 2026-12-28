t=open('rows.lean').read()
def rep(a,b):
    global t
    assert t.count(a)==1,(t.count(a),a[:80]); t=t.replace(a,b)
rep("""/-- What each guard leaves: 0""","""/-- The count of a shift is in the machine's reach: 0 to 63. -/
def count_test (r : localidx) : List instr := [.LOCAL_GET r, .CONST (.I64 64), .RELOP (.inn .I64) (.int (.GE .U))]
/-- The operand comes back where its result is shifted back. -/
def reversible_test (l r o : localidx) : List instr := [.LOCAL_GET o, .LOCAL_GET r, .BINOP (.inn .I64) (.int (.SHR .S)), .LOCAL_GET l, .RELOP (.inn .I64) (.int .NE)]
abbrev or_test : instr := .BINOP (.inn .I32) (.int .OR)

/-- What each guard leaves: 0""")
rep("""theorem operands_pass :""","""def count_word (b : u64) : u32 := boolToU32 (decide (b ≥ 64))
def reversible_word (a b w : u64) : u32 := boolToU32 (WasmIntOps.ishr_s (N := 64) w b.toBitVec.toNat.toUInt32 != a)

theorem operands_pass :""")
rep("""/-- The rows this validator knows, by their names in the kernel's table; the last three are bit by bit: and, or, xor. -/""","""theorem straight_count (is : At locals r (int64 b)) : straight locals stack (count_test r ++ rest) = straight locals (number (.I32 (count_word b)) :: stack) rest := by
  rw [count_test, List.cons_append, straight_get is]; rfl
theorem straight_reversible (one : At locals l (int64 a)) (two : At locals r (int64 b)) (three : At locals o (int64 w)) :
    straight locals stack (reversible_test l r o ++ rest) = straight locals (number (.I32 (reversible_word a b w)) :: stack) rest := by
  rw [reversible_test, List.cons_append, straight_get three, List.cons_append, straight_get two, List.cons_append]
  show straight locals (_ :: stack) (.LOCAL_GET l :: _) = _
  rw [straight_get one]; rfl

/-- The rows this validator knows, by their names in the kernel's table; `both`, `either` and `differing` are bit by bit: and, or, xor. -/""")
rep("| both | either | differing\nderiving","| both | either | differing | shift_left | shift_right\nderiving")
rep('| differing => "int.xor"','| differing => "int.xor"\n  | shift_left => "int.shl" | shift_right => "int.shr"')
rep("| differing => .BINOP (.inn .I64) (.int .XOR)","| differing => .BINOP (.inn .I64) (.int .XOR)\n  | shift_left => .BINOP (.inn .I64) (.int .SHL) | shift_right => .BINOP (.inn .I64) (.int (.SHR .S))")
rep("""  else operands_test l r ++ (result_test o ++ [.BINOP (.inn .I32) (.int .OR)])""","""  else if row = shift_right then operands_test l r ++ (count_test r ++ [or_test])
  else if row = shift_left then operands_test l r ++ (count_test r ++ (or_test :: (reversible_test l r o ++ [or_test])))
  else operands_test l r ++ (result_test o ++ [or_test])""")
i=t.index("/-- Where the row has a result. -/"); j=t.index("def result (row : Row)")
t=t[:i]+"""/-- What the row computes on whole numbers. -/
def gives (row : Row) (a b : Int) : Language.Forms.Value := match row with
  | below => .truth (a < b) | not_above => .truth (a ≤ b) | above => .truth (a > b) | not_below => .truth (a ≥ b)
  | sum => .int (a + b) | difference => .int (a - b) | product => .int (a * b)
  | quotient => .int (a.tdiv b) | remainder => .int (a.tmod b)
  | both => .int (Language.Forms.bitsAnd a b) | either => .int (Language.Forms.bitsOr a b) | differing => .int (Language.Forms.bitsXor a b)
  | shift_left => .int (Language.Forms.shifted a b) | shift_right => .int (Language.Forms.shifted a (-b))
/-- Where the row has a result, and one a machine has room for. -/
def asked (row : Row) (a b : Int) : Prop := (row.divides = true → b ≠ 0) ∧ ∀ n, row.gives a b = .int n → n.natAbs.log2 < Language.Forms.leastUnsaidBits
/-- The row's result as a property of its value in a store. -/
def right (heap : Heap functions) (row : Row) (a b : Int) : Right := match row.gives a b with
  | .int n => heap.whole n
  | .truth yes => truth yes
  | _ => fun _ _ => False
"""+t[j:]
t=t.replace("have divisor := asked rfl","have divisor := asked.1 rfl")
rep("  | product =>\n    refine","""  | shift_right =>
    refine go (int64 (WasmIntOps.ishr_s (N := 64) u v.toBitVec.toNat.toUInt32)) (fun rest => rfl) ⟨WasmIntOps.ior (N := 32) (operands_word u v) (count_word v), fun h => ?_, fun out _ hl hr _ => ?_⟩
    · obtain ⟨p, q⟩ := (either_fails _ _).mp h
      obtain ⟨p, p'⟩ := operands_pass.mp p
      obtain ⟨less, count⟩ := count_passes q (value_v p')
      have is := machine_right u v less
      refine heap.small_whole ready (by rw [is]; exact right_small _ p) ?_
      rw [is, right_exact, value_u p, count, Language.Forms.shifted_right]
    · rw [Row.test, ite_eq_right (by simp [Row.compares, Row.keeps]), ite_eq_right nofun, ite_eq_left rfl, List.append_assoc, straight_operands hl hr, List.append_assoc, straight_count hr]; rfl
  | shift_left =>
    refine go (int64 (WasmIntOps.ishl (N := 64) u v.toBitVec.toNat.toUInt32)) (fun rest => rfl)
      ⟨WasmIntOps.ior (N := 32) (WasmIntOps.ior (N := 32) (operands_word u v) (count_word v)) (reversible_word u v (WasmIntOps.ishl (N := 64) u v.toBitVec.toNat.toUInt32)), fun h => ?_, fun out _ hl hr ho => ?_⟩
    · obtain ⟨p, back⟩ := (either_fails _ _).mp h
      obtain ⟨p, q⟩ := (either_fails _ _).mp p
      obtain ⟨p, p'⟩ := operands_pass.mp p
      obtain ⟨less, count⟩ := count_passes q (value_v p')
      sorry
    · rw [Row.test, ite_eq_right (by simp [Row.compares, Row.keeps]), ite_eq_right nofun, ite_eq_right nofun, ite_eq_left rfl, List.append_assoc, straight_operands hl hr, List.append_assoc, straight_count hr]
      show straight out (_ :: stack) ((reversible_test l r o ++ [or_test]) ++ []) = _
      rw [List.append_assoc, straight_reversible hl hr ho]; rfl
  | product =>
    refine""")
open('rows.lean','w').write(t)
