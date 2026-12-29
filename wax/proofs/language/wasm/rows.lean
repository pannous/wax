/- The int rows as the emitter writes them (wax/core/emit/primitives.wax checked_int): the machine's instruction, the
   guards on its operands and its result, and the slow word where one fails. -/
import calls
import bits
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false

theorem straight_append (h : straight locals stack first = some (locals', stack')) : straight locals stack (first ++ next) = straight locals' stack' next := by
  fun_induction straight locals stack first <;> simp_all [straight]

/-- What a local holds. -/
abbrev At (locals : Locals) (x : localidx) (value : val) : Prop := locals[x.toNat]? = some (some value)

theorem at_same {locals : Locals} (inside : x.toNat < locals.size) : At (locals.set! x.toNat (some value)) x value := by
  simp [At, Array.set!_eq_setIfInBounds, inside]
theorem at_other {locals : Locals} (apart : x ≠ y) (h : At locals x value) : At (locals.set! y.toNat other) x value := by
  have : y.toNat ≠ x.toNat := fun same => apart (UInt32.toNat_inj.mp same).symm
  simpa [At, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, this] using h
theorem size_set {locals : Locals} : (locals.set! i v).size = locals.size := by simp [Array.set!_eq_setIfInBounds]

theorem straight_get (h : At locals x value) : straight locals stack (.LOCAL_GET x :: rest) = straight locals (value :: stack) rest := by
  rw [straight, h]
theorem straight_set {locals : Locals} (inside : x.toNat < locals.size) : straight locals (value :: stack) (.LOCAL_SET x :: rest) = straight (locals.set! x.toNat (some value)) stack rest := by
  rw [straight]; simp only [inside, ite_true]

/-- A local flipped by itself shifted. -/
def flipped (shift : ibinop) (count : u64) (x : localidx) : List instr :=
  [.LOCAL_GET x, .LOCAL_GET x, .CONST (.I64 count), .BINOP (.inn .I64) (.int shift), .BINOP (.inn .I64) (.int .XOR)]

theorem straight_doubled (h : At locals x (int64 word)) : straight locals stack (flipped .SHL 1 x ++ rest) = straight locals (int64 (doubled64 word) :: stack) rest := by
  rw [flipped, List.cons_append, straight_get h, List.cons_append, straight_get h]; rfl
theorem straight_signed (h : At locals x (int64 word)) : straight locals stack (flipped (.SHR .S) 63 x ++ rest) = straight locals (int64 (signed64 word) :: stack) rest := by
  rw [flipped, List.cons_append, straight_get h, List.cons_append, straight_get h]; rfl

abbrev below_zero : List instr := [.CONST (.I64 0), .RELOP (.inn .I64) (.int (.LT .S))]
def operands_test (l r : localidx) : List instr := flipped .SHL 1 l ++ (flipped .SHL 1 r ++ (.BINOP (.inn .I64) (.int .OR) :: below_zero))
def result_test (o : localidx) : List instr := flipped .SHL 1 o ++ below_zero
def factors_test (l r : localidx) : List instr :=
  flipped (.SHR .S) 63 l ++ (flipped (.SHR .S) 63 r ++ [.BINOP (.inn .I64) (.int .OR), .CONST (.I64 0x7fffffff), .RELOP (.inn .I64) (.int (.GE .S))])

/-- The count of a shift is in the machine's reach: 0 to 63. -/
def count_test (r : localidx) : List instr := [.LOCAL_GET r, .CONST (.I64 64), .RELOP (.inn .I64) (.int (.GE .U))]
/-- The operand comes back where its result is shifted back. -/
def reversible_test (l r o : localidx) : List instr := [.LOCAL_GET o, .LOCAL_GET r, .BINOP (.inn .I64) (.int (.SHR .S)), .LOCAL_GET l, .RELOP (.inn .I64) (.int .NE)]
abbrev or_test : instr := .BINOP (.inn .I32) (.int .OR)

/-- What each guard leaves: 0 where it lets the machine's result stand. -/
def operands_word (a b : u64) : u32 := WasmIntOps.ilt_s (N := 64) (doubled64 a ||| doubled64 b) 0
def result_word (a : u64) : u32 := WasmIntOps.ilt_s (N := 64) (doubled64 a) 0
def factors_guard (a b : u64) : u32 := WasmIntOps.ige_s (N := 64) (signed64 a ||| signed64 b) 0x7fffffff

def count_word (b : u64) : u32 := boolToU32 (decide (b ≥ 64))
def reversible_word (a b w : u64) : u32 := boolToU32 (WasmIntOps.ishr_s (N := 64) w b.toBitVec.toNat.toUInt32 != a)

theorem operands_pass : operands_word a b = 0 ↔ Small a.toBitVec.toInt ∧ Small b.toBitVec.toInt :=
  (passes_or (doubled64 a) (doubled64 b)).trans (and_congr (passes_small a) (passes_small b))
theorem result_passes : result_word a = 0 ↔ Small a.toBitVec.toInt := passes_small a

theorem straight_operands (one : At locals l (int64 a)) (two : At locals r (int64 b)) :
    straight locals stack (operands_test l r ++ rest) = straight locals (number (.I32 (operands_word a b)) :: stack) rest := by
  rw [operands_test, List.append_assoc, straight_doubled one, List.append_assoc, straight_doubled two]; rfl
theorem straight_result (is : At locals o (int64 a)) :
    straight locals stack (result_test o ++ rest) = straight locals (number (.I32 (result_word a)) :: stack) rest := by
  rw [result_test, List.append_assoc, straight_doubled is]; rfl
/-- The code that takes a word for an int, or an int for a word: the word itself where it is a small int's, else what the slow word makes of it. -/
def taken_code (a o tested : localidx) (slow : funcidx) : List instr :=
  ([.LOCAL_SET a, .LOCAL_GET a, .NOP, .LOCAL_SET o] ++ result_test tested) ++ [.IF (._RESULT (some (.numtype (.inn .I64)))) [.LOCAL_GET a, .CALL slow] [.LOCAL_GET o]]
theorem taken_ends {s : store} {m : moduleinst} {locals : Locals} (either : tested = a ∨ tested = o) (small : Small word.toBitVec.toInt) (a_inside : a.toNat < locals.size) (o_inside : o.toNat < locals.size)
    (h : Within d (s, ⟨locals, m⟩) (pushed (int64 word :: stack)) (taken_code a o tested slow ++ rest) after outcome) :
    Within d (s, ⟨(locals.set! a.toNat (some (int64 word))).set! o.toNat (some (int64 word)), m⟩) (pushed (int64 word :: stack)) rest after outcome := by
  have o_inside' : o.toNat < (locals.set! a.toNat (some (int64 word))).size := by rw [size_set]; exact o_inside
  have at_o := at_same (value := int64 word) o_inside'
  have at_tested : At ((locals.set! a.toNat (some (int64 word))).set! o.toNat (some (int64 word))) tested (int64 word) := by
    rcases either with rfl | rfl
    · by_cases same : tested = o
      · exact same ▸ at_o
      · exact at_other same (at_same a_inside)
    · exact at_o
  have runs : straight locals (int64 word :: stack) ([.LOCAL_SET a, .LOCAL_GET a, .NOP, .LOCAL_SET o] ++ result_test tested) =
      some ((locals.set! a.toNat (some (int64 word))).set! o.toNat (some (int64 word)), number (.I32 0) :: stack) := by
    simp only [List.cons_append, List.nil_append]
    rw [straight_set a_inside, straight_get (at_same a_inside)]
    show straight _ (int64 word :: stack) (.LOCAL_SET o :: _) = _
    rw [straight_set o_inside', ← List.append_nil (result_test tested), straight_result at_tested, result_passes.mpr small]; rfl
  rw [taken_code, List.append_assoc] at h
  obtain ⟨_, _, _, body, leaves, h⟩ := choice_ends (straight_ends runs h)
  have body := straight_ends (code := [.LOCAL_GET o]) (rest := []) (stack := []) (stack' := [int64 word]) (by rw [straight_get at_o]; rfl) (by simpa using body)
  obtain ⟨rfl, rfl⟩ := ends_done body
  cases leaves
  rw [pushed_cons]; exact values_within (given := [val_to_instr (int64 word)]) (values_cons (val_to_instr_is_val _) values_nil) h
instance : Decidable (Small n) := inferInstanceAs (Decidable (_ ∧ _))
/-- The test the other way round: whether the word is a small int's. -/
theorem straight_small {locals : Locals} (inside : o.toNat < locals.size) : straight locals (int64 a :: stack) (.LOCAL_SET o :: (result_test o ++ [.TESTOP (.inn .I32) .EQZ])) =
    some (locals.set! o.toNat (some (int64 a)), number (.I32 (boolToU32 (decide (Small a.toBitVec.toInt)))) :: stack) := by
  rw [straight_set inside, straight_result (at_same inside), decide_eq_decide.mpr (result_passes (a := a)).symm]; rfl
theorem straight_factors (one : At locals l (int64 a)) (two : At locals r (int64 b)) :
    straight locals stack (factors_test l r ++ rest) = straight locals (number (.I32 (factors_guard a b)) :: stack) rest := by
  rw [factors_test, List.append_assoc, straight_signed one, List.append_assoc, straight_signed two]; rfl

theorem straight_count (is : At locals r (int64 b)) : straight locals stack (count_test r ++ rest) = straight locals (number (.I32 (count_word b)) :: stack) rest := by
  rw [count_test, List.cons_append, straight_get is]; rfl
theorem straight_reversible (one : At locals l (int64 a)) (two : At locals r (int64 b)) (three : At locals o (int64 w)) :
    straight locals stack (reversible_test l r o ++ rest) = straight locals (number (.I32 (reversible_word a b w)) :: stack) rest := by
  rw [reversible_test, List.cons_append, straight_get three, List.cons_append, straight_get two, List.cons_append]
  show straight locals (_ :: stack) (.LOCAL_GET l :: _) = _
  rw [straight_get one]; rfl

/-- The rows this validator knows, by their names in the kernel's table; `both`, `either` and `differing` are bit by bit: and, or, xor. -/
inductive Row where
  | below | not_above | above | not_below | sum | difference | product | quotient | remainder | both | either | differing | shift_left | shift_right
deriving DecidableEq, Repr

namespace Row
def name : Row → String
  | below => "int.lt" | not_above => "int.le" | above => "int.gt" | not_below => "int.ge" | sum => "int.add" | difference => "int.sub" | product => "int.mul"
  | quotient => "int.div" | remainder => "int.rem" | both => "int.and" | either => "int.or" | differing => "int.xor"
  | shift_left => "int.shl" | shift_right => "int.shr"
def machine : Row → instr
  | below => .RELOP (.inn .I64) (.int (.LT .S)) | not_above => .RELOP (.inn .I64) (.int (.LE .S))
  | above => .RELOP (.inn .I64) (.int (.GT .S)) | not_below => .RELOP (.inn .I64) (.int (.GE .S))
  | sum => .BINOP (.inn .I64) (.int .ADD) | difference => .BINOP (.inn .I64) (.int .SUB) | product => .BINOP (.inn .I64) (.int .MUL)
  | quotient => .BINOP (.inn .I64) (.int (.DIV .S)) | remainder => .BINOP (.inn .I64) (.int (.REM .S))
  | both => .BINOP (.inn .I64) (.int .AND) | either => .BINOP (.inn .I64) (.int .OR) | differing => .BINOP (.inn .I64) (.int .XOR)
  | shift_left => .BINOP (.inn .I64) (.int .SHL) | shift_right => .BINOP (.inn .I64) (.int (.SHR .S))
def compares : Row → Bool | below | not_above | above | not_below => true | _ => false
/-- A row whose result is a small int wherever its operands are. -/
def keeps : Row → Bool | remainder | both | either | differing => true | _ => false
/-- A row bit by bit. -/
def bitwise (row : Row) : Bool := Language.Forms.bitwise.contains row.name
def test (row : Row) (l r o : localidx) : List instr :=
  if row.compares ∨ row.keeps then operands_test l r
  else if row = product then factors_test l r
  else if row = shift_right then operands_test l r ++ (count_test r ++ [or_test])
  else if row = shift_left then operands_test l r ++ (count_test r ++ (or_test :: (result_test o ++ (or_test :: (reversible_test l r o ++ [or_test])))))
  else operands_test l r ++ (result_test o ++ [or_test])
/-- A row that divides; the machine traps where its divisor is 0. -/
def divides : Row → Bool | quotient | remainder => true | _ => false
/-- What the row computes on whole numbers. -/
def gives (row : Row) (a b : Int) : Language.Forms.Value := match row with
  | below => .truth (a < b) | not_above => .truth (a ≤ b) | above => .truth (a > b) | not_below => .truth (a ≥ b)
  | sum => .int (a + b) | difference => .int (a - b) | product => .int (a * b)
  | quotient => .int (a.tdiv b) | remainder => .int (a.tmod b)
  | both => .int (Language.Forms.bitsAnd a b) | either => .int (Language.Forms.bitsOr a b) | differing => .int (Language.Forms.bitsXor a b)
  | shift_left => .int (Language.Forms.shifted a b) | shift_right => .int (Language.Forms.shifted a (-b))
/-- Where the row has a result, and one a machine has room for. -/
def asked (row : Row) (a b : Int) : Prop := (row.divides = true → b ≠ 0) ∧ ∀ n, row.gives a b = .int n → n.natAbs.log2 < Language.Forms.leastUnsaidBits
/-- The row's result, where it is an int, is small or one of these. -/
def kept (row : Row) (ints : List Int) (a b : Int) : Prop := ∀ n, row.gives a b = .int n → Language.Forms.inWord n = true ∨ n ∈ ints
/-- The row's result as a property of its value in a store. -/
def right (heap : Heap functions) (row : Row) (a b : Int) : Right := match row.gives a b with
  | .int n => heap.whole n
  | .truth yes => truth yes
  | _ => fun _ _ => False
def result (row : Row) : valtype := .numtype (.inn (if row.compares then .I32 else .I64))
end Row

/-- The row's code on its operands: into its scratch locals, the machine's result, the guards, the choice. -/
def row_code (row : Row) (l r o : localidx) (slow : funcidx) : List instr :=
  ([.LOCAL_SET r, .LOCAL_SET l, .LOCAL_GET l, .LOCAL_GET r, row.machine, .LOCAL_SET o] ++ row.test l r o) ++
    [.IF (._RESULT (some row.result)) ([.LOCAL_GET l, .LOCAL_GET r] ++ [.CALL slow]) [.LOCAL_GET o]]

theorem either_fails (a b : u32) : (WasmIntOps.ior (N := 32) a b : u32) = 0 ↔ a = 0 ∧ b = 0 := by
  show a ||| b = 0 ↔ _
  simp only [← UInt32.toBitVec_inj, UInt32.toBitVec_or]
  exact BitVec.or_eq_zero_iff

/-- The machine's shifts by a count in its reach. -/
theorem machine_count {v : u64} (less : v.toBitVec.toNat < 64) : (v.toBitVec.toNat.toUInt32.toNat.toUInt64 % 64).toBitVec.toNat = v.toBitVec.toNat := by
  change v.toNat < 64 at less
  show (v.toNat.toUInt32.toNat.toUInt64 % 64).toNat = v.toNat
  have : v.toNat.toUInt32.toNat = v.toNat := by rw [Nat.toUInt32, UInt32.toNat_ofNat']; omega
  rw [this, UInt64.toNat_mod, Nat.toUInt64, UInt64.toNat_ofNat']
  show v.toNat % 2 ^ 64 % 64 = _
  omega
theorem machine_left (u v : u64) (less : v.toBitVec.toNat < 64) : (WasmIntOps.ishl (N := 64) u v.toBitVec.toNat.toUInt32).toBitVec = u.toBitVec <<< v.toBitVec.toNat := by
  show (u <<< (v.toBitVec.toNat.toUInt32.toNat.toUInt64 % 64)).toBitVec = _
  have count := machine_count less
  generalize v.toBitVec.toNat.toUInt32.toNat.toUInt64 % 64 = k at *
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.toNat_umod, count]
  congr 1; exact Nat.mod_eq_of_lt less
theorem machine_right_unsigned (u v : u64) (less : v.toBitVec.toNat < 64) : (WasmIntOps.ishr_u (N := 64) u v.toBitVec.toNat.toUInt32).toBitVec = u.toBitVec >>> v.toBitVec.toNat := by
  show (u >>> (v.toBitVec.toNat.toUInt32.toNat.toUInt64 % 64)).toBitVec = _
  have count := machine_count less
  generalize v.toBitVec.toNat.toUInt32.toNat.toUInt64 % 64 = k at *
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod, count]
  congr 1; exact Nat.mod_eq_of_lt less
theorem machine_right (u v : u64) (less : v.toBitVec.toNat < 64) : (WasmIntOps.ishr_s (N := 64) u v.toBitVec.toNat.toUInt32).toBitVec = u.toBitVec.sshiftRight v.toBitVec.toNat := by
  simp only [WasmIntOps.ishr_s]
  have count := machine_count less
  generalize v.toBitVec.toNat.toUInt32.toNat.toUInt64 % 64 = k at *
  rw [← count] at less ⊢
  have sign : (u &&& (0x8000000000000000 : UInt64) == 0) = !u.toBitVec.msb := by
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toBitVec_inj, UInt64.toBitVec_and]
    show u.toBitVec &&& BitVec.twoPow 64 63 = 0#64 ↔ _
    rw [BitVec.and_twoPow, BitVec.msb_eq_getLsbD_last]
    cases u.toBitVec.getLsbD 63 <;> simp <;> decide
  have right : (u >>> k).toBitVec = u.toBitVec >>> k.toBitVec.toNat := by
    rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod]; congr 1; exact Nat.mod_eq_of_lt less
  rw [sign]
  cases neg : u.toBitVec.msb
  · simp only [Bool.not_false, ite_true]; rw [right, BitVec.sshiftRight_eq_of_msb_false neg]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    split
    · next none => rw [beq_iff_eq] at none; subst none; simp
    · next some =>
      have low : 0 < k.toBitVec.toNat := by
        refine Nat.pos_of_ne_zero fun zero => some ?_
        rw [beq_iff_eq, ← UInt64.toBitVec_inj]; exact BitVec.eq_of_toNat_eq zero
      have back : ((64 - k).toBitVec % 64).toNat = 64 - k.toBitVec.toNat := by
        rw [UInt64.toBitVec_sub, BitVec.toNat_umod, BitVec.toNat_sub]; show (2 ^ 64 - _ + 64) % 2 ^ 64 % 64 = _; omega
      rw [UInt64.toBitVec_or, right, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', back]
      ext i inside
      simp only [BitVec.getElem_or, BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft, BitVec.getElem_sshiftRight, neg]
      by_cases here : k.toBitVec.toNat + i < 64
      · rw [dif_pos here, BitVec.getLsbD_eq_getElem here]; simp [show i < 64 - k.toNat from Nat.lt_sub_iff_add_lt'.mpr here]
      · rw [dif_neg here, BitVec.getLsbD_of_ge _ _ (by omega)]
        have : ¬ i < 64 - k.toBitVec.toNat := by omega
        simp only [this, decide_false, Bool.not_false, Bool.true_and, Bool.false_or]
        exact BitVec.getElem_allOnes (v := 64) _ (by omega)
theorem count_passes {v : u64} (h : count_word v = 0) (is : v.toBitVec.toInt = b) : v.toBitVec.toNat < 64 ∧ b = v.toBitVec.toNat := by
  have less : v.toBitVec.toNat < 64 := by
    unfold count_word boolToU32 at h
    by_cases big : v ≥ 64
    · simp [big] at h
    · have := UInt64.not_le.mp big
      simpa [UInt64.lt_iff_toNat_lt] using this
  refine ⟨less, ?_⟩
  rw [← is, BitVec.toInt_eq_toNat_of_lt (by omega)]
/-- A count from 0 to 61 passes its guard, and a small product by its power of two comes back. -/
theorem count_low {v : u64} (is : v.toBitVec.toInt = b) (low : 0 ≤ b ∧ b < 62) : count_word v = 0 ∧ v.toBitVec.toNat = b.toNat := by
  have size := v.toBitVec.isLt
  have here : v.toBitVec.toNat = b.toNat := by rw [BitVec.toInt_eq_toNat_cond] at is; split at is <;> omega
  refine ⟨?_, here⟩
  have not_big : ¬ v ≥ 64 := by
    rw [ge_iff_le, UInt64.not_le, UInt64.lt_iff_toNat_lt]; show v.toBitVec.toNat < 64; omega
  simp [count_word, boolToU32, not_big]
theorem left_small {u v w : u64} (is : w.toBitVec = u.toBitVec <<< v.toBitVec.toNat) (less : v.toBitVec.toNat < 64) (small : Small (u.toBitVec.toInt * 2 ^ v.toBitVec.toNat)) :
    w.toBitVec.toInt = u.toBitVec.toInt * 2 ^ v.toBitVec.toNat ∧ reversible_word u v w = 0 := by
  have wide : w.toBitVec.toInt = u.toBitVec.toInt * 2 ^ v.toBitVec.toNat := by
    have power : (u.toBitVec <<< v.toBitVec.toNat).toInt = (u.toBitVec.toInt * 2 ^ v.toBitVec.toNat).bmod (2 ^ 64) := by
      rw [BitVec.toInt_shiftLeft, Nat.shiftLeft_eq, Int.natCast_mul, Int.natCast_pow, ← Int.bmod_mul_bmod, ← BitVec.toInt_eq_toNat_bmod]; simp
    rw [is, power]; unfold Small at small
    generalize u.toBitVec.toInt * 2 ^ v.toBitVec.toNat = n at small ⊢
    simp only [Int.bmod]; omega
  refine ⟨wide, ?_⟩
  have back : WasmIntOps.ishr_s (N := 64) w v.toBitVec.toNat.toUInt32 = u := by
    apply UInt64.toBitVec_inj.mp
    rw [machine_right w v less]
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight, wide, Int.shiftRight_eq_div_pow]
    have some_power : ((2 ^ v.toBitVec.toNat : Nat) : Int) ≠ 0 := by have := Nat.two_pow_pos v.toBitVec.toNat; omega
    rw [Int.natCast_pow] at some_power ⊢; exact Int.mul_ediv_cancel _ some_power
  unfold reversible_word boolToU32; rw [back]; simp
theorem reversible_passes {u v w : u64} (less : v.toBitVec.toNat < 64) (h : reversible_word u v w = 0) : w.toBitVec.sshiftRight v.toBitVec.toNat = u.toBitVec := by
  rw [← machine_right w v less]
  unfold reversible_word boolToU32 at h
  split at h
  · cases h
  · next same => rw [Bool.not_eq_true, bne_eq_false_iff_eq] at same; rw [same]

variable {heap : Heap functions}

theorem in_word {n : Int} (h : Language.Forms.inWord n = true) : Small n := by simpa [Language.Forms.inWord, Small] using h
/-- Only the word 0 stands for 0. -/
theorem Heap.zero (ready : heap.ready s) (one : heap.holds s word n) : word.toBitVec.toInt = 0 ↔ n = 0 := by
  constructor
  · intro zero; rw [(heap.small ready (by rw [zero]; unfold Small; omega)).mp one] at zero; exact zero
  · intro zero; subst zero
    rw [(heap.one_word ready one ((heap.small (word := 0) ready (by unfold Small; decide)).mpr rfl)).mpr rfl]; rfl

/-- A small int is its own word. -/
theorem Heap.small_word (ready : heap.ready s) (one : heap.holds s word n) (small : Small n) : word.toBitVec.toInt = n := by
  have same : (UInt64.ofBitVec (BitVec.ofInt 64 n)).toBitVec.toInt = n := by
    rw [UInt64.toBitVec_ofBitVec, BitVec.toInt_ofInt]
    unfold Small at small
    simp only [Int.bmod]; omega
  rw [(heap.one_word ready one ((heap.small ready (by rw [same]; exact small)).mpr same)).mpr rfl, same]

/-- The machine compares a small int with any int that is not too low as numbers: a big one's word is above every small one's. -/
theorem Heap.reached (ready : heap.ready s) (one : heap.holds s at_ i) (small : Small i) (two : heap.holds s limit n) (enough : -2 ^ 62 ≤ n) :
    irelop_i64 (.GE .S) at_ limit = boolToU32 !decide (i < n) := by
  show boolToU32 (decide (int64_signed at_ ≥ int64_signed limit)) = _
  rw [signed_int, signed_int, heap.small_word ready one small]
  congr 1
  have is : i ≥ limit.toBitVec.toInt ↔ ¬ i < n := by
    by_cases low : Small n
    · rw [heap.small_word ready two low]; omega
    · have least := heap.range ready two
      have big : ¬ Small limit.toBitVec.toInt := fun is => low ((heap.small ready is).mp two ▸ is)
      unfold Small at *; omega
  rw [← decide_not]; exact decide_eq_decide.mpr is

/-- The machine's result and the guards' word: where that is 0 the result is right. -/
theorem row_exact {locals : Locals} (row : Row) (asked : row.asked a b) (ready : heap.ready s) (one : heap.holds s u a) (two : heap.holds s v b)
    (size : l.toNat < locals.size ∧ r.toNat < locals.size ∧ o.toNat < locals.size) (apart : l ≠ r ∧ l ≠ o ∧ r ≠ o) :
    ∃ fast test, (test = 0 → row.right heap a b s fast) ∧ (Language.Forms.inside row.name [.int a, .int b] = true → test = 0) ∧
      straight locals (int64 v :: int64 u :: stack) ([.LOCAL_SET r, .LOCAL_SET l, .LOCAL_GET l, .LOCAL_GET r, row.machine, .LOCAL_SET o] ++ row.test l r o) =
        some (((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))).set! o.toNat (some fast), number (.I32 test) :: stack) := by
  obtain ⟨lsize, rsize, osize⟩ := size
  obtain ⟨lr, lo, ro⟩ := apart
  have holds_l : At ((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))) l (int64 u) := at_same (by rw [size_set]; exact lsize)
  have holds_r : At ((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))) r (int64 v) := at_other (Ne.symm lr) (at_same rsize)
  have start (machine rest) : straight locals (int64 v :: int64 u :: stack) ([.LOCAL_SET r, .LOCAL_SET l, .LOCAL_GET l, .LOCAL_GET r, machine, .LOCAL_SET o] ++ rest) =
      straight ((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))) (int64 v :: int64 u :: stack) (machine :: .LOCAL_SET o :: rest) := by
    simp only [List.cons_append, List.nil_append]
    rw [straight_set rsize, straight_set (by rw [size_set]; exact lsize), straight_get holds_l, straight_get holds_r]
  have osize' : o.toNat < ((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))).size := by rw [size_set, size_set]; exact osize
  rw [start]
  generalize (locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u)) = locals' at holds_l holds_r osize' ⊢
  -- the machine's instruction puts this result there, and the guards read it with the operands
  have go (fast : val) (machine : ∀ rest, straight locals' (int64 v :: int64 u :: stack) (row.machine :: rest) = straight locals' (fast :: stack) rest)
      (tested : ∃ test, (test = 0 → row.right heap a b s fast) ∧ (Language.Forms.inside row.name [.int a, .int b] = true → test = 0) ∧ ∀ out, out = locals'.set! o.toNat (some fast) → At out l (int64 u) → At out r (int64 v) → At out o fast →
        straight out stack (row.test l r o ++ []) = some (out, number (.I32 test) :: stack)) :
      ∃ fast test, (test = 0 → row.right heap a b s fast) ∧ (Language.Forms.inside row.name [.int a, .int b] = true → test = 0) ∧ straight locals' (int64 v :: int64 u :: stack) (row.machine :: .LOCAL_SET o :: row.test l r o) =
        some (locals'.set! o.toNat (some fast), number (.I32 test) :: stack) := by
    obtain ⟨test, good, passes, tested⟩ := tested
    refine ⟨fast, test, good, passes, ?_⟩
    rw [machine, straight_set osize', ← List.append_nil (row.test l r o)]
    exact tested _ rfl (at_other lo holds_l) (at_other ro holds_r) (at_same osize')
  have value_u (small : Small u.toBitVec.toInt) := (heap.small ready small).mp one
  have value_v (small : Small v.toBitVec.toInt) := (heap.small ready small).mp two
  have word_u (h : Language.Forms.inWord a = true) := heap.small_word ready one (in_word h)
  have word_v (h : Language.Forms.inWord b = true) := heap.small_word ready two (in_word h)
  have smalls (h : Language.Forms.inWord a = true) (g : Language.Forms.inWord b = true) : operands_word u v = 0 :=
    operands_pass.mpr ⟨by rw [word_u h]; exact in_word h, by rw [word_v g]; exact in_word g⟩
  -- a comparison needs small operands alone
  have compared (operation : irelop) (yes : Bool) (machine : row.machine = .RELOP (.inn .I64) (.int operation)) (kind : row.compares = true)
      (ins : Language.Forms.inside row.name [.int a, .int b] = true → Language.Forms.inWord a = true ∧ Language.Forms.inWord b = true) (is : row.right heap a b = truth yes) (computes : u.toBitVec.toInt = a → v.toBitVec.toInt = b → irelop_i64 operation u v = boolToU32 yes) :=
    go (number (.I32 (irelop_i64 operation u v))) (by intro rest; rw [machine]; rfl) (by
      refine ⟨operands_word u v, fun h => ?_, fun h => smalls (ins h).1 (ins h).2, fun out _ hl hr _ => ?_⟩
      · obtain ⟨p, q⟩ := operands_pass.mp h
        rw [is, truth, computes (value_u p) (value_v q)]
      · rw [Row.test, ite_eq_left (.inl kind), straight_operands hl hr]; rfl)
  -- a sum or a difference needs small operands and a small result
  have summed (operation : ibinop) (n : Int) (w : u64) (computes : binopTyped (.inn .I64) (.int operation) (.I64 u) (.I64 v) = [.I64 w])
      (machine : row.machine = .BINOP (.inn .I64) (.int operation)) (tests : ∀ l r o, row.test l r o = operands_test l r ++ (result_test o ++ [or_test]))
      (ins : Language.Forms.inside row.name [.int a, .int b] = true → Language.Forms.inWord a = true ∧ Language.Forms.inWord b = true ∧ Language.Forms.inWord n = true)
      (is : row.right heap a b = heap.whole n) (exact_there : Small u.toBitVec.toInt → Small v.toBitVec.toInt → w.toBitVec.toInt = n) :=
    go (int64 w) (by intro rest; rw [machine, straight]; simp only [computes]) (by
      refine ⟨WasmIntOps.ior (N := 32) (operands_word u v) (result_word w), fun h => ?_, fun h => ?_, fun out _ hl hr ho => ?_⟩
      · obtain ⟨p, q⟩ := (either_fails _ _).mp h
        obtain ⟨p, p'⟩ := operands_pass.mp p
        rw [is]; exact heap.small_whole ready (result_passes.mp q) (exact_there p p')
      · obtain ⟨p, q, there⟩ := ins h
        refine (either_fails _ _).mpr ⟨smalls p q, result_passes.mpr ?_⟩
        rw [exact_there (by rw [word_u p]; exact in_word p) (by rw [word_v q]; exact in_word q)]; exact in_word there
      · rw [tests, List.append_assoc, straight_operands hl hr, List.append_assoc, straight_result ho]; rfl)
  -- a bitwise row needs small operands alone
  have bitwise (operation : ibinop) (n : Int) (w : u64) (machine : row.machine = .BINOP (.inn .I64) (.int operation)) (kind : row.keeps = true) (ins : Language.Forms.inside row.name [.int a, .int b] = true → Language.Forms.inWord a = true ∧ Language.Forms.inWord b = true) (is : row.right heap a b = heap.whole n)
      (computes : binopTyped (.inn .I64) (.int operation) (.I64 u) (.I64 v) = [.I64 w])
      (exact_there : u.toBitVec.toInt = a → v.toBitVec.toInt = b → Small u.toBitVec.toInt → Small v.toBitVec.toInt → w.toBitVec.toInt = n ∧ Small w.toBitVec.toInt) :=
    go (int64 w) (by intro rest; rw [machine, straight]; simp only [computes]) (by
      refine ⟨operands_word u v, fun h => ?_, fun h => smalls (ins h).1 (ins h).2, fun out _ hl hr _ => ?_⟩
      · obtain ⟨p, q⟩ := operands_pass.mp h
        obtain ⟨same, small⟩ := exact_there (value_u p) (value_v q) p q
        rw [is]; exact heap.small_whole ready small same
      · rw [Row.test, ite_eq_left (.inr kind), straight_operands hl hr]; rfl)
  cases row with
  | both => exact bitwise .AND _ (u &&& v) rfl rfl (fun h => by simpa [Language.Forms.inside, Row.name, and_assoc] using h) rfl rfl fun x y p q => by rw [UInt64.toBitVec_and]; exact ⟨by rw [and_exact, x, y], and_small p q⟩
  | either => exact bitwise .OR _ (u ||| v) rfl rfl (fun h => by simpa [Language.Forms.inside, Row.name, and_assoc] using h) rfl rfl fun x y p q => by rw [UInt64.toBitVec_or]; exact ⟨by rw [or_exact, x, y], or_small p q⟩
  | differing => exact bitwise .XOR _ (u ^^^ v) rfl rfl (fun h => by simpa [Language.Forms.inside, Row.name, and_assoc] using h) rfl rfl fun x y p q => by rw [UInt64.toBitVec_xor]; exact ⟨by rw [xor_exact, x, y], xor_small p q⟩
  | below => exact compared (.LT .S) (decide (a < b)) rfl rfl (fun h => by simpa [Language.Forms.inside, Row.name, and_assoc] using h) rfl fun x y => by rw [← x, ← y, ← signed_int, ← signed_int]; rfl
  | not_above => exact compared (.LE .S) (decide (a ≤ b)) rfl rfl (fun h => by simpa [Language.Forms.inside, Row.name, and_assoc] using h) rfl fun x y => by rw [← x, ← y, ← signed_int, ← signed_int]; rfl
  | above => exact compared (.GT .S) (decide (a > b)) rfl rfl (fun h => by simpa [Language.Forms.inside, Row.name, and_assoc] using h) rfl fun x y => by rw [← x, ← y, ← signed_int, ← signed_int]; rfl
  | not_below => exact compared (.GE .S) (decide (a ≥ b)) rfl rfl (fun h => by simpa [Language.Forms.inside, Row.name, and_assoc] using h) rfl fun x y => by rw [← x, ← y, ← signed_int, ← signed_int]; rfl
  | sum => exact summed .ADD (a + b) (u + v) rfl rfl (fun _ _ _ => rfl) (fun h => by simpa [Language.Forms.inside, Row.name, and_assoc] using h) rfl fun p q => by rw [UInt64.toBitVec_add, sum_exact p q, value_u p, value_v q]
  | difference => exact summed .SUB (a - b) (u - v) rfl rfl (fun _ _ _ => rfl) (fun h => by simpa [Language.Forms.inside, Row.name, and_assoc] using h) rfl fun p q => by rw [UInt64.toBitVec_sub, difference_exact p q, value_u p, value_v q]
  | quotient =>
    have divisor := asked.1 rfl
    obtain ⟨w, computes, is⟩ := quotient_word (u := u) (v := v) (mt (heap.zero ready two).mp divisor) (by have := heap.range ready one; omega)
    exact summed (.DIV .S) (a.tdiv b) w computes rfl (fun _ _ _ => rfl) (fun h => by simpa [Language.Forms.inside, Row.name, and_assoc] using h) rfl fun p q => by rw [is, value_u p, value_v q]
  | remainder =>
    have divisor := asked.1 rfl
    obtain ⟨w, computes, is⟩ := remainder_word (u := u) (v := v) (mt (heap.zero ready two).mp divisor)
    refine go (int64 w) (by intro rest; rw [Row.machine, straight]; simp only [computes]) ⟨operands_word u v, fun h => ?_, fun h => ?_, fun out _ hl hr _ => ?_⟩
    · obtain ⟨p, q⟩ := operands_pass.mp h
      have divisor_size := Int.natAbs_tmod a b
      have small := Nat.mod_lt a.natAbs (y := b.natAbs) (by omega)
      rw [value_u p, value_v q] at is
      rw [value_u p] at p; rw [value_v q] at q
      exact heap.small_whole ready (by unfold Small at p q ⊢; omega) is
    · have h : Language.Forms.inWord a = true ∧ Language.Forms.inWord b = true := by simpa [Language.Forms.inside, Row.name] using h
      exact smalls h.1 h.2
    · rw [Row.test, ite_eq_left (.inr rfl), straight_operands hl hr]; rfl
  | shift_right =>
    refine go (int64 (WasmIntOps.ishr_s (N := 64) u v.toBitVec.toNat.toUInt32)) (fun rest => rfl) ⟨WasmIntOps.ior (N := 32) (operands_word u v) (count_word v), fun h => ?_, fun h => ?_, fun out _ hl hr _ => ?_⟩
    · obtain ⟨p, q⟩ := (either_fails _ _).mp h
      obtain ⟨p, p'⟩ := operands_pass.mp p
      obtain ⟨less, count⟩ := count_passes q (value_v p')
      have is := machine_right u v less
      refine heap.small_whole ready (by rw [is]; exact right_small _ p) ?_
      rw [is, right_exact, value_u p, count, Language.Forms.shifted_right]
    · have h : Language.Forms.inWord a = true ∧ 0 ≤ b ∧ b < 62 := by simpa [Language.Forms.inside, Row.name] using h
      have count := heap.small_word ready two (by unfold Small; omega)
      exact (either_fails _ _).mpr ⟨operands_pass.mpr ⟨by rw [word_u h.1]; exact in_word h.1, by rw [count]; unfold Small; omega⟩, (count_low count h.2).1⟩
    · rw [Row.test, ite_eq_right (by simp [Row.compares, Row.keeps]), ite_eq_right nofun, ite_eq_left rfl, List.append_assoc, straight_operands hl hr, List.append_assoc, straight_count hr]; rfl
  | shift_left =>
    generalize wide : WasmIntOps.ishl (N := 64) u v.toBitVec.toNat.toUInt32 = w
    refine go (int64 w) (fun rest => by rw [← wide]; rfl)
      ⟨WasmIntOps.ior (N := 32) (WasmIntOps.ior (N := 32) (WasmIntOps.ior (N := 32) (operands_word u v) (count_word v)) (result_word w)) (reversible_word u v w), fun h => ?_, fun h => ?_, fun out _ hl hr ho => ?_⟩
    · obtain ⟨p, back⟩ := (either_fails _ _).mp h
      obtain ⟨p, small⟩ := (either_fails _ _).mp p
      obtain ⟨p, q⟩ := (either_fails _ _).mp p
      obtain ⟨p, p'⟩ := operands_pass.mp p
      obtain ⟨less, count⟩ := count_passes q (value_v p')
      have is := machine_left u v less
      rw [wide] at is
      refine heap.small_whole ready (result_passes.mp small) ?_
      have back := reversible_passes less back
      rw [is] at back ⊢
      rw [left_exact less back, value_u p, count, Language.Forms.shifted_left]
    · have h : Language.Forms.inWord a = true ∧ 0 ≤ b ∧ b < 62 ∧ Language.Forms.inWord (a * 2 ^ b.toNat) = true := by simpa [Language.Forms.inside, Row.name] using h
      have count := heap.small_word ready two (by unfold Small; omega)
      obtain ⟨passes, place⟩ := count_low count ⟨h.2.1, h.2.2.1⟩
      have is := machine_left u v (by omega)
      rw [wide] at is
      obtain ⟨value, back⟩ := left_small is (by omega) (by rw [word_u h.1, place]; exact in_word h.2.2.2)
      refine (either_fails _ _).mpr ⟨(either_fails _ _).mpr ⟨(either_fails _ _).mpr ⟨operands_pass.mpr ⟨by rw [word_u h.1]; exact in_word h.1, by rw [count]; unfold Small; omega⟩, passes⟩, result_passes.mpr ?_⟩, back⟩
      rw [value, word_u h.1, place]; exact in_word h.2.2.2
    · rw [Row.test, ite_eq_right (by simp [Row.compares, Row.keeps]), ite_eq_right nofun, ite_eq_right nofun, ite_eq_left rfl, List.append_assoc, straight_operands hl hr, List.append_assoc, straight_count hr]
      show straight out (_ :: stack) ((result_test o ++ (or_test :: (reversible_test l r o ++ [or_test]))) ++ []) = _
      rw [List.append_assoc, straight_result ho]
      show straight out (_ :: stack) ((reversible_test l r o ++ [or_test]) ++ []) = _
      rw [List.append_assoc, straight_reversible hl hr ho]; rfl
  | product =>
    refine go (int64 (u * v)) (fun rest => rfl) ⟨factors_guard u v, fun h => ?_, fun h => ?_, fun out _ hl hr _ => ?_⟩
    · have factors := (factors_word u v).mp h
      obtain ⟨exact_there, small⟩ := product_exact factors
      obtain ⟨one_size, two_size⟩ := factors_size _ _ factors
      rw [value_u (by unfold Small; omega), value_v (by unfold Small; omega)] at exact_there small
      exact heap.small_whole ready (by rw [UInt64.toBitVec_mul, exact_there]; exact small) (by rw [UInt64.toBitVec_mul]; exact exact_there)
    · have h : (-2 ^ 30 ≤ a ∧ a < 2 ^ 30) ∧ -2 ^ 30 ≤ b ∧ b < 2 ^ 30 := by simpa [Language.Forms.inside, Row.name, and_assoc] using h
      refine (factors_word u v).mpr (factors_pass _ _ ?_ ?_)
      · rw [heap.small_word ready one (by unfold Small; omega)]; exact h.1
      · rw [heap.small_word ready two (by unfold Small; omega)]; exact h.2
    · rw [Row.test, ite_eq_right (by simp [Row.compares, Row.keeps]), ite_eq_left rfl, straight_factors hl hr]; rfl

/-- The slow word of a row does the row's operation, where its result is small or one of these ints. -/
def Heap.Slow (heap : Heap functions) (ints : List Int) (m : moduleinst) (row : Row) (slow : funcidx) : Prop :=
  heap.Computes m slow (fun a b => row.asked a b ∧ row.kept ints a b) (row.right heap)

/-- A division by the word 0 traps. -/
theorem machine_traps {m : moduleinst} {locals : Locals} {stack : List val} {row : Row} (machine : row.machine = .BINOP (.inn .I64) (.int operation)) (is : operation = .DIV .S ∨ operation = .REM .S) (zero : v.toBitVec.toInt = 0)
    (h : Within d (s, ⟨locals, m⟩) (pushed (int64 v :: int64 u :: stack)) (row.machine :: rest) after outcome) : after = (s, ⟨locals, m⟩) ∧ outcome = .trap := by
  rw [machine] at h
  obtain ⟨under, held, between, given, shape, ⟨a', b', rfl, rfl, gives⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons, pushed_cons] at shape
  obtain ⟨below, one, two⟩ := last_two shape
  cases one; cases two
  rw [by_zero zero is] at gives
  simp only [List.not_mem_nil, false_and, exists_false, true_and, false_or] at gives
  subst gives
  exact ends_trap h

/-- A row whose divisor is 0 traps. -/
theorem row_traps {m : moduleinst} {locals : Locals} {stack : List val} (row : Row) (divides : row.divides = true) (ready : heap.ready s) (two : heap.holds s v 0)
    (size : l.toNat < locals.size ∧ r.toNat < locals.size ∧ o.toNat < locals.size) (apart : l ≠ r)
    (h : Within d (s, ⟨locals, m⟩) (pushed (int64 v :: int64 u :: stack)) (row_code row l r o slow ++ rest) after outcome) :
    after = ((s : store), ⟨(locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u)), m⟩) ∧ outcome = .trap := by
  have zero := (heap.zero ready two).mpr rfl
  obtain ⟨operation, machine, is⟩ : ∃ operation, row.machine = .BINOP (.inn .I64) (.int operation) ∧ (operation = .DIV .S ∨ operation = .REM .S) := by
    cases row <;> first | cases divides; done | exact ⟨_, rfl, by simp⟩
  have holds_l : At ((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))) l (int64 u) := at_same (by rw [size_set]; exact size.1)
  have holds_r : At ((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))) r (int64 v) := at_other (Ne.symm apart) (at_same size.2.1)
  have start : straight locals (int64 v :: int64 u :: stack) [.LOCAL_SET r, .LOCAL_SET l, .LOCAL_GET l, .LOCAL_GET r] =
      some ((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u)), int64 v :: int64 u :: stack) := by
    rw [straight_set size.2.1, straight_set (by rw [size_set]; exact size.1), straight_get holds_l, straight_get holds_r]; rfl
  rw [row_code] at h
  simp only [List.append_assoc] at h
  exact machine_traps machine is zero (straight_ends start h)

/-- A row runs to its operation on what its operands stand for; only its scratch locals change. -/
theorem row_runs {m : moduleinst} {locals : Locals} {stack : List val} (row : Row) (slow_right : Language.Forms.inside row.name [.int a, .int b] = true ∨ ∃ ints, heap.Slow ints m row slow ∧ row.kept ints a b) (short : d ≤ 2 ^ 62) (asked : row.asked a b) (ready : heap.ready s) (one : heap.holds s u a) (two : heap.holds s v b)
    (size : l.toNat < locals.size ∧ r.toNat < locals.size ∧ o.toNat < locals.size) (apart : l ≠ r ∧ l ≠ o ∧ r ≠ o)
    (h : Within d (s, ⟨locals, m⟩) (pushed (int64 v :: int64 u :: stack)) (row_code row l r o slow ++ rest) after outcome) :
    ∃ s' value fast, heap.Quiet s s' ∧ row.right heap a b s' value ∧
      Within d (s', ⟨((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))).set! o.toNat (some fast), m⟩) (pushed (value :: stack)) rest after outcome := by
  obtain ⟨fast, test, good, passes, code⟩ := row_exact (stack := stack) row asked ready one two size apart
  rw [row_code, List.append_assoc] at h
  have h := straight_ends code h
  have sizes : l.toNat < (locals.set! r.toNat (some (int64 v))).size ∧ o.toNat < ((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))).size := by
    simp only [size_set]; exact ⟨size.1, size.2.2⟩
  have at_l := at_other (other := fast) apart.2.1 (at_same (value := int64 u) sizes.1)
  have at_r := at_other (other := fast) apart.2.2 (at_other (other := int64 u) (Ne.symm apart.1) (at_same (value := int64 v) size.2.1))
  have at_o := at_same (value := fast) sizes.2
  have slow_right : test ≠ 0 → heap.Computes m slow (fun x y => x = a ∧ y = b) (row.right heap) := fun past => by
    obtain ⟨ints, ⟨address, there, does⟩, kept⟩ := slow_right.resolve_left fun is => past (passes is)
    exact ⟨address, there, fun short is => by obtain ⟨rfl, rfl⟩ := is; exact does short ⟨asked, kept⟩⟩
  obtain ⟨s', value, later, right, h⟩ := guarded slow_right short ⟨rfl, rfl⟩ ready (by rw [straight_get at_l, straight_get at_r]; rfl) (by rw [straight_get at_o]; rfl) one two good h
  exact ⟨s', value, fast, later, right, h⟩

/-! ### A word's own operations, which ask for no room -/

/-- The machine's instruction that a word's own operation is. -/
def wordMachine : String → Option instr
  | "i64.add" => some Row.sum.machine | "i64.sub" => some Row.difference.machine | "i64.mul" => some Row.product.machine | "i64.and" => some Row.both.machine | "i64.or" => some Row.either.machine | "i64.xor" => some Row.differing.machine
  | "i64.shl" => some Row.shift_left.machine | "i64.shr_s" => some Row.shift_right.machine | "i64.shr_u" => some (.BINOP (.inn .I64) (.int (.SHR .U))) | _ => none

theorem Heap.small_iff (ready : heap.ready s) (holds : heap.holds s word n) : decide (Small word.toBitVec.toInt) = Language.Forms.inWord n := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  refine ⟨fun small => ?_, fun small => by rw [heap.small_word ready holds (in_word small)]; exact in_word small⟩
  have is := (heap.small ready small).mp holds
  rw [is] at small; simpa [Language.Forms.inWord, Small] using small
theorem wrapped {n : Int} (small : Small n) : n.bmod (2 ^ 64) = n := by unfold Small at small; simp only [Int.bmod]; omega
theorem shifted_word (x : BitVec 64) (k : Nat) : (x <<< k).toInt = (x.toInt * 2 ^ k).bmod (2 ^ 64) := by
  rw [BitVec.toInt_shiftLeft, Nat.shiftLeft_eq, Int.natCast_mul, Int.natCast_pow, BitVec.toInt_eq_toNat_bmod, Int.bmod_mul_bmod]; rfl

theorem word_kept (x : BitVec 64) : x.toInt.bmod (2 ^ 64) = x.toInt := by rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_bmod]
/-- The number in a value is its word's own. -/
theorem Heap.word_inside (ready : heap.ready s) (is : Worded heap.holds s word value) (inside : value.inside = some n) : word.toBitVec.toInt = n := by
  unfold Language.Forms.Value.inside at inside
  split at inside
  · split at inside <;> cases inside
    next small => exact heap.small_word ready is (in_word small)
  · cases inside; exact is.1
  · cases inside
/-- A word is what it is said to be. -/
theorem Heap.of_word (ready : heap.ready s) (is : word.toBitVec.toInt = n) : Worded heap.holds s word (Language.Forms.ofWord n) := by
  unfold Language.Forms.ofWord
  split
  · next small => exact (heap.small ready (is ▸ in_word small)).mpr is
  · next large => exact ⟨is, fun small => large (by simpa [Language.Forms.inWord, Small] using small)⟩
theorem place_cut (v : u64) : v.toBitVec.toNat.toUInt32.toNat.toUInt64 % 64 = (v % 64).toBitVec.toNat.toUInt32.toNat.toUInt64 % 64 := by
  apply UInt64.toNat_inj.mp
  have := v.toNat_lt
  simp only [UInt64.toNat_mod, UInt64.toNat_ofNat', UInt32.toNat_ofNat', UInt64.toNat_toBitVec]
  simp
/-- The count a shift takes of a word is what is left of it by 64. -/
theorem count_left (v : u64) : v.toBitVec.toInt % 64 = ((v % 64).toBitVec.toNat : Int) ∧ (v % 64).toBitVec.toNat < 64 := by
  have := v.toNat_lt
  have is := BitVec.toInt_eq_toNat_cond v.toBitVec
  simp only [UInt64.toNat_toBitVec, UInt64.toNat_mod] at *
  simp
  split at is <;> omega

/-- A word's own operation is the machine's. -/
theorem worded_runs {name : String} (known : wordMachine name = some machine) (said : Language.Forms.worded name [x, y] = .value value) (ready : heap.ready s) (one : Worded heap.holds s u x) (two : Worded heap.holds s v y) :
    ∃ w, Worded heap.holds s w value ∧ ∀ (locals : Locals) stack rest, straight locals (int64 v :: int64 u :: stack) (machine :: rest) = straight locals (int64 w :: stack) rest := by
  have given : ∀ {operation}, Language.Forms.wordRows.lookup name = some operation → value = Language.Forms.ofWord ((operation u.toBitVec.toInt v.toBitVec.toInt).bmod (2 ^ 64)) := by
    intro operation is
    simp only [Language.Forms.worded, is] at said
    split at said <;> cases said
    next a b => rw [heap.word_inside ready one a, heap.word_inside ready two b]
  have right (w : u64) (n : Int) (is : value = Language.Forms.ofWord n) (same : w.toBitVec.toInt = n) : Worded heap.holds s w value := is ▸ heap.of_word ready same
  have ⟨left, less⟩ := count_left v
  unfold wordMachine at known
  split at known <;> cases known
  all_goals have is := given rfl
  · exact ⟨u + v, right _ _ is (by rw [UInt64.toBitVec_add, BitVec.toInt_add]), fun _ _ _ => rfl⟩
  · exact ⟨u - v, right _ _ is (by rw [UInt64.toBitVec_sub, BitVec.toInt_sub]), fun _ _ _ => rfl⟩
  · exact ⟨u * v, right _ _ is (by rw [UInt64.toBitVec_mul, BitVec.toInt_mul]), fun _ _ _ => rfl⟩
  · exact ⟨u &&& v, right _ _ is (by rw [UInt64.toBitVec_and, ← and_exact, word_kept]), fun _ _ _ => rfl⟩
  · exact ⟨u ||| v, right _ _ is (by rw [UInt64.toBitVec_or, ← or_exact, word_kept]), fun _ _ _ => rfl⟩
  · exact ⟨u ^^^ v, right _ _ is (by rw [UInt64.toBitVec_xor, ← xor_exact, word_kept]), fun _ _ _ => rfl⟩
  · refine ⟨WasmIntOps.ishl (N := 64) u v.toBitVec.toNat.toUInt32, right _ _ is ?_, fun _ _ _ => rfl⟩
    have same : WasmIntOps.ishl (N := 64) u v.toBitVec.toNat.toUInt32 = WasmIntOps.ishl (N := 64) u (v % 64).toBitVec.toNat.toUInt32 := by
      show u <<< _ = u <<< _
      rw [place_cut]
    rw [same, machine_left u _ less, shifted_word, left, Language.Forms.shifted_left]
  · refine ⟨WasmIntOps.ishr_s (N := 64) u v.toBitVec.toNat.toUInt32, right _ _ is ?_, fun _ _ _ => rfl⟩
    have same : WasmIntOps.ishr_s (N := 64) u v.toBitVec.toNat.toUInt32 = WasmIntOps.ishr_s (N := 64) u (v % 64).toBitVec.toNat.toUInt32 := by
      simp only [WasmIntOps.ishr_s]; rw [place_cut]
    rw [same, machine_right u _ less, left, Language.Forms.shifted_right, ← right_exact, word_kept]
  · refine ⟨WasmIntOps.ishr_u (N := 64) u v.toBitVec.toNat.toUInt32, right _ _ is ?_, fun _ _ _ => rfl⟩
    have same : WasmIntOps.ishr_u (N := 64) u v.toBitVec.toNat.toUInt32 = WasmIntOps.ishr_u (N := 64) u (v % 64).toBitVec.toNat.toUInt32 := by
      show u >>> _ = u >>> _
      rw [place_cut]
    have whole : u.toBitVec.toInt % 2 ^ 64 = (u.toBitVec.toNat : Int) := by have := u.toBitVec.isLt; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    rw [same, machine_right_unsigned u _ less, left, Language.Forms.shifted_right, whole, BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ushiftRight]; rfl
end Language.Wasm
