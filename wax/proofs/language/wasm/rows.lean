/- The int rows as the emitter writes them (wax/core/emit/primitives.wax checked_int): the machine's instruction, the
   guards on its operands and its result, and the slow word where one fails. -/
import calls
namespace Language.Wasm
open _root_.Wasm Language.Words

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

/-- What each guard leaves: 0 where it lets the machine's result stand. -/
def operands_word (a b : u64) : u32 := WasmIntOps.ilt_s (N := 64) (doubled64 a ||| doubled64 b) 0
def result_word (a : u64) : u32 := WasmIntOps.ilt_s (N := 64) (doubled64 a) 0
def factors_guard (a b : u64) : u32 := WasmIntOps.ige_s (N := 64) (signed64 a ||| signed64 b) 0x7fffffff

theorem operands_pass : operands_word a b = 0 ↔ Small a.toBitVec.toInt ∧ Small b.toBitVec.toInt :=
  (passes_or (doubled64 a) (doubled64 b)).trans (and_congr (passes_small a) (passes_small b))
theorem result_passes : result_word a = 0 ↔ Small a.toBitVec.toInt := passes_small a

theorem straight_operands (one : At locals l (int64 a)) (two : At locals r (int64 b)) :
    straight locals stack (operands_test l r ++ rest) = straight locals (number (.I32 (operands_word a b)) :: stack) rest := by
  rw [operands_test, List.append_assoc, straight_doubled one, List.append_assoc, straight_doubled two]; rfl
theorem straight_result (is : At locals o (int64 a)) :
    straight locals stack (result_test o ++ rest) = straight locals (number (.I32 (result_word a)) :: stack) rest := by
  rw [result_test, List.append_assoc, straight_doubled is]; rfl
theorem straight_factors (one : At locals l (int64 a)) (two : At locals r (int64 b)) :
    straight locals stack (factors_test l r ++ rest) = straight locals (number (.I32 (factors_guard a b)) :: stack) rest := by
  rw [factors_test, List.append_assoc, straight_signed one, List.append_assoc, straight_signed two]; rfl

/-- The rows this validator knows, by their names in the kernel's table. -/
inductive Row where
  | below | not_above | above | not_below | sum | difference | product | quotient | remainder
deriving DecidableEq, Repr

namespace Row
def name : Row → String
  | below => "int.lt" | not_above => "int.le" | above => "int.gt" | not_below => "int.ge" | sum => "int.add" | difference => "int.sub" | product => "int.mul"
  | quotient => "int.div" | remainder => "int.rem"
def machine : Row → instr
  | below => .RELOP (.inn .I64) (.int (.LT .S)) | not_above => .RELOP (.inn .I64) (.int (.LE .S))
  | above => .RELOP (.inn .I64) (.int (.GT .S)) | not_below => .RELOP (.inn .I64) (.int (.GE .S))
  | sum => .BINOP (.inn .I64) (.int .ADD) | difference => .BINOP (.inn .I64) (.int .SUB) | product => .BINOP (.inn .I64) (.int .MUL)
  | quotient => .BINOP (.inn .I64) (.int (.DIV .S)) | remainder => .BINOP (.inn .I64) (.int (.REM .S))
def compares : Row → Bool | below | not_above | above | not_below => true | _ => false
def test (row : Row) (l r o : localidx) : List instr :=
  if row.compares ∨ row = remainder then operands_test l r
  else if row = product then factors_test l r
  else operands_test l r ++ (result_test o ++ [.BINOP (.inn .I32) (.int .OR)])
/-- A row that divides; the machine traps where its divisor is 0. -/
def divides : Row → Bool | quotient | remainder => true | _ => false
/-- Where the row has a result. -/
def asked (row : Row) (_ b : Int) : Prop := row.divides = true → b ≠ 0
/-- What the row computes on whole numbers, as a property of its value in a store. -/
def right (heap : Heap functions) (row : Row) (a b : Int) : Right := match row with
  | below => truth (decide (a < b)) | not_above => truth (decide (a ≤ b)) | above => truth (decide (a > b)) | not_below => truth (decide (a ≥ b))
  | sum => heap.whole (a + b) | difference => heap.whole (a - b) | product => heap.whole (a * b)
  | quotient => heap.whole (a.tdiv b) | remainder => heap.whole (a.tmod b)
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

variable {heap : Heap functions}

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
    ∃ fast test, (test = 0 → row.right heap a b s fast) ∧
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
      (tested : ∃ test, (test = 0 → row.right heap a b s fast) ∧ ∀ out, out = locals'.set! o.toNat (some fast) → At out l (int64 u) → At out r (int64 v) → At out o fast →
        straight out stack (row.test l r o ++ []) = some (out, number (.I32 test) :: stack)) :
      ∃ fast test, (test = 0 → row.right heap a b s fast) ∧ straight locals' (int64 v :: int64 u :: stack) (row.machine :: .LOCAL_SET o :: row.test l r o) =
        some (locals'.set! o.toNat (some fast), number (.I32 test) :: stack) := by
    obtain ⟨test, good, tested⟩ := tested
    refine ⟨fast, test, good, ?_⟩
    rw [machine, straight_set osize', ← List.append_nil (row.test l r o)]
    exact tested _ rfl (at_other lo holds_l) (at_other ro holds_r) (at_same osize')
  have value_u (small : Small u.toBitVec.toInt) := (heap.small ready small).mp one
  have value_v (small : Small v.toBitVec.toInt) := (heap.small ready small).mp two
  -- a comparison needs small operands alone
  have compared (operation : irelop) (yes : Bool) (machine : row.machine = .RELOP (.inn .I64) (.int operation)) (kind : row.compares = true)
      (is : row.right heap a b = truth yes) (computes : u.toBitVec.toInt = a → v.toBitVec.toInt = b → irelop_i64 operation u v = boolToU32 yes) :=
    go (number (.I32 (irelop_i64 operation u v))) (by intro rest; rw [machine]; rfl) (by
      refine ⟨operands_word u v, fun h => ?_, fun out _ hl hr _ => ?_⟩
      · obtain ⟨p, q⟩ := operands_pass.mp h
        rw [is, truth, computes (value_u p) (value_v q)]
      · rw [Row.test, ite_eq_left (.inl kind), straight_operands hl hr]; rfl)
  -- a sum or a difference needs small operands and a small result
  have summed (operation : ibinop) (n : Int) (w : u64) (computes : binopTyped (.inn .I64) (.int operation) (.I64 u) (.I64 v) = [.I64 w])
      (machine : row.machine = .BINOP (.inn .I64) (.int operation)) (kind : row.compares = false) (other : row ≠ .product ∧ row ≠ .remainder)
      (is : row.right heap a b = heap.whole n) (exact_there : Small u.toBitVec.toInt → Small v.toBitVec.toInt → w.toBitVec.toInt = n) :=
    go (int64 w) (by intro rest; rw [machine, straight]; simp only [computes]) (by
      refine ⟨WasmIntOps.ior (N := 32) (operands_word u v) (result_word w), fun h => ?_, fun out _ hl hr ho => ?_⟩
      · obtain ⟨p, q⟩ := (either_fails _ _).mp h
        obtain ⟨p, p'⟩ := operands_pass.mp p
        rw [is]; exact heap.small_whole ready (result_passes.mp q) (exact_there p p')
      · rw [Row.test, ite_eq_right (by simp [kind, other]), ite_eq_right other.1, List.append_assoc, straight_operands hl hr, List.append_assoc, straight_result ho]; rfl)
  cases row with
  | below => exact compared (.LT .S) (decide (a < b)) rfl rfl rfl fun x y => by rw [← x, ← y, ← signed_int, ← signed_int]; rfl
  | not_above => exact compared (.LE .S) (decide (a ≤ b)) rfl rfl rfl fun x y => by rw [← x, ← y, ← signed_int, ← signed_int]; rfl
  | above => exact compared (.GT .S) (decide (a > b)) rfl rfl rfl fun x y => by rw [← x, ← y, ← signed_int, ← signed_int]; rfl
  | not_below => exact compared (.GE .S) (decide (a ≥ b)) rfl rfl rfl fun x y => by rw [← x, ← y, ← signed_int, ← signed_int]; rfl
  | sum => exact summed .ADD (a + b) (u + v) rfl rfl rfl ⟨nofun, nofun⟩ rfl fun p q => by rw [UInt64.toBitVec_add, sum_exact p q, value_u p, value_v q]
  | difference => exact summed .SUB (a - b) (u - v) rfl rfl rfl ⟨nofun, nofun⟩ rfl fun p q => by rw [UInt64.toBitVec_sub, difference_exact p q, value_u p, value_v q]
  | quotient =>
    have divisor := asked rfl
    obtain ⟨w, computes, is⟩ := quotient_word (u := u) (v := v) (mt (heap.zero ready two).mp divisor) (by have := heap.range ready one; omega)
    exact summed (.DIV .S) (a.tdiv b) w computes rfl rfl ⟨nofun, nofun⟩ rfl fun p q => by rw [is, value_u p, value_v q]
  | remainder =>
    have divisor := asked rfl
    obtain ⟨w, computes, is⟩ := remainder_word (u := u) (v := v) (mt (heap.zero ready two).mp divisor)
    refine go (int64 w) (by intro rest; rw [Row.machine, straight]; simp only [computes]) ⟨operands_word u v, fun h => ?_, fun out _ hl hr _ => ?_⟩
    · obtain ⟨p, q⟩ := operands_pass.mp h
      have divisor_size := Int.natAbs_tmod a b
      have small := Nat.mod_lt a.natAbs (y := b.natAbs) (by omega)
      rw [value_u p, value_v q] at is
      rw [value_u p] at p; rw [value_v q] at q
      exact heap.small_whole ready (by unfold Small at p q ⊢; omega) is
    · rw [Row.test, ite_eq_left (.inr rfl), straight_operands hl hr]; rfl
  | product =>
    refine go (int64 (u * v)) (fun rest => rfl) ⟨factors_guard u v, fun h => ?_, fun out _ hl hr _ => ?_⟩
    · have factors := (factors_word u v).mp h
      obtain ⟨exact_there, small⟩ := product_exact factors
      obtain ⟨one_size, two_size⟩ := factors_size _ _ factors
      rw [value_u (by unfold Small; omega), value_v (by unfold Small; omega)] at exact_there small
      exact heap.small_whole ready (by rw [UInt64.toBitVec_mul, exact_there]; exact small) (by rw [UInt64.toBitVec_mul]; exact exact_there)
    · rw [Row.test, ite_eq_right (by simp [Row.compares]), ite_eq_left rfl, straight_factors hl hr]; rfl

/-- The slow word of each row does the row's operation. -/
def Heap.Slow (heap : Heap functions) (m : moduleinst) (row : Row) (slow : funcidx) : Prop := heap.Computes m slow row.asked (row.right heap)

/-- A row whose divisor is 0 traps. -/
theorem row_traps {m : moduleinst} {locals : Locals} {stack : List val} (row : Row) (divides : row.divides = true) (ready : heap.ready s) (two : heap.holds s v 0)
    (size : l.toNat < locals.size ∧ r.toNat < locals.size ∧ o.toNat < locals.size) (apart : l ≠ r)
    (h : Within d (s, ⟨locals, m⟩) (pushed (int64 v :: int64 u :: stack)) (row_code row l r o slow ++ rest) after outcome) :
    after = (s, ⟨(locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u)), m⟩) ∧ outcome = .trap := by
  have zero := (heap.zero ready two).mpr rfl
  obtain ⟨operation, machine, is⟩ : ∃ operation, row.machine = .BINOP (.inn .I64) (.int operation) ∧ (operation = .DIV .S ∨ operation = .REM .S) := by
    cases row <;> first | cases divides; done | exact ⟨_, rfl, by simp⟩
  have holds_l : At ((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))) l (int64 u) := at_same (by rw [size_set]; exact size.1)
  have holds_r : At ((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))) r (int64 v) := at_other (Ne.symm apart) (at_same size.2.1)
  have start : straight locals (int64 v :: int64 u :: stack) [.LOCAL_SET r, .LOCAL_SET l, .LOCAL_GET l, .LOCAL_GET r] =
      some ((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u)), int64 v :: int64 u :: stack) := by
    rw [straight_set size.2.1, straight_set (by rw [size_set]; exact size.1), straight_get holds_l, straight_get holds_r]; rfl
  rw [row_code, machine] at h
  simp only [List.append_assoc] at h
  have h := straight_ends start h
  obtain ⟨under, held, between, given, shape, ⟨a', b', rfl, rfl, gives⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons, pushed_cons] at shape
  obtain ⟨below, one, two⟩ := last_two shape
  cases one; cases two
  rw [by_zero zero is] at gives
  simp only [List.not_mem_nil, false_and, exists_false, true_and, false_or] at gives
  subst gives
  exact ends_trap h

/-- A row runs to its operation on what its operands stand for; only its scratch locals change. -/
theorem row_runs {m : moduleinst} {locals : Locals} {stack : List val} (row : Row) (slow_right : heap.Slow m row slow) (asked : row.asked a b) (ready : heap.ready s) (one : heap.holds s u a) (two : heap.holds s v b)
    (size : l.toNat < locals.size ∧ r.toNat < locals.size ∧ o.toNat < locals.size) (apart : l ≠ r ∧ l ≠ o ∧ r ≠ o)
    (h : Within d (s, ⟨locals, m⟩) (pushed (int64 v :: int64 u :: stack)) (row_code row l r o slow ++ rest) after outcome) :
    ∃ s' value fast, heap.Quiet s s' ∧ row.right heap a b s' value ∧
      Within d (s', ⟨((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))).set! o.toNat (some fast), m⟩) (pushed (value :: stack)) rest after outcome := by
  obtain ⟨fast, test, good, code⟩ := row_exact (stack := stack) row asked ready one two size apart
  rw [row_code, List.append_assoc] at h
  have h := straight_ends code h
  have sizes : l.toNat < (locals.set! r.toNat (some (int64 v))).size ∧ o.toNat < ((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))).size := by
    simp only [size_set]; exact ⟨size.1, size.2.2⟩
  have at_l := at_other (other := fast) apart.2.1 (at_same (value := int64 u) sizes.1)
  have at_r := at_other (other := fast) apart.2.2 (at_other (other := int64 u) (Ne.symm apart.1) (at_same (value := int64 v) size.2.1))
  have at_o := at_same (value := fast) sizes.2
  obtain ⟨s', value, later, right, h⟩ := guarded slow_right asked ready (by rw [straight_get at_l, straight_get at_r]; rfl) (by rw [straight_get at_o]; rfl) one two good h
  exact ⟨s', value, fast, later, right, h⟩
end Language.Wasm
