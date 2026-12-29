/- The program's function that writes a number's decimal digits, `text(int)` of wax/types/texts.wax: it counts them, makes a text of so many zeros and
   writes each digit into it, from the last to the first. -/
import tens
import told_digits
namespace Language.Wasm
open _root_.Wasm Language.Words
open Language.Kernel.Runtime (decimals)
variable [Hosted]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {functions : Array funcinst} {heap : Heap functions} {m : moduleinst} {s : Memory}

theorem few_digits {k : Nat} (low : Small (-(k : Int))) : (decimals k).length ≤ 19 := Kernel.Runtime.decimals_length (by decide) (by unfold Small at low; omega)
theorem digits_more {k : Nat} (high : ¬ k < 10) : (decimals k).length = (decimals (k / 10)).length + 1 := by rw [decimals, ite_eq_right high]; simp
theorem digits_one {k : Nat} (low : k < 10) : (decimals k).length = 1 := by rw [decimals, ite_eq_left low]; rfl
theorem tenth_is {k : Nat} : (-(k : Int)).tdiv 10 = -((k / 10 : Nat) : Int) := by rw [Int.neg_tdiv]; rfl
theorem last_is {k : Nat} : (-(k : Int)).tmod 10 = -((k % 10 : Nat) : Int) := by rw [Int.neg_tmod]; rfl

/-- A jump to a loop's own label is one more round. -/
theorem leaves_here (h : LeavesLabel 0 continuation (.branch 0 []) given) : given = continuation := by
  generalize none_ : ([] : List instr) = stack at h
  cases h with
  | here none => obtain ⟨_, rfl⟩ := List.append_eq_nil_iff.mp none_.symm; rfl
  | outer more => exact absurd more (by decide)

/-- One round of the count: while the number has more than one digit it loses the last, and one more is counted. -/
def counted_round (slow : Row → funcidx) (tens : funcidx) : List instr :=
  [.LOCAL_GET 2, .CONST (.I64 18446744073709551606)] ++ (row_code .not_above 3 4 5 (slow .not_above) ++ ([.TESTOP (.inn .I32) .EQZ] ++ .BR_IF 1 :: ([.LOCAL_GET 2] ++ .CALL tens :: ([.LOCAL_TEE 2, .DROP, .LOCAL_GET 1, .CONST (.I64 1)] ++
    (row_code .sum 3 4 6 (slow .sum) ++ ([.LOCAL_TEE 1, .DROP] ++ [.BR 0]))))))

theorem counted_ends {slow : Row → funcidx} (ready : heap.ready s) (tens : Tens s.FUNCS m slow rem x) : ∀ (k : Nat) {d} {word count : u64} {c : Nat} {x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 after outcome}, Small (-(k : Int)) → c + (decimals k).length < 2 ^ 60 → heap.holds s word (-(k : Int)) → heap.holds s count c →
    Within d (s.tostore, ⟨#[n, some (int64 count), some (int64 word), x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16], m⟩) [] [.LOOP (._RESULT none) (counted_round slow x)] after outcome →
      ∃ count' fin r1 r2 r3 r4, after = (s.tostore, ⟨#[n, some (int64 count'), fin, r1, r2, r3, r4, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16], m⟩) ∧ outcome = .branch 0 [] ∧ heap.holds s count' (c + (decimals k).length - 1 : Nat) := by
  intro k
  induction k using decimals.induct with
  | case1 k one =>
    intro d word count c x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 after outcome low few word_is count_is h
    obtain ⟨_, _, _, _, less, body, leaves, h⟩ := loop_ends (stack := []) h
    have h' := looks_ends (code := [.LOCAL_GET 2, .CONST (.I64 18446744073709551606)]) (stack := []) (locals' := #[n, some (int64 count), some (int64 word), x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16]) (stack' := [int64 18446744073709551606, int64 word]) (by looking []) body
    obtain ⟨_, f, right, h'⟩ := row_still .not_above (by simp [Row.name, Language.Forms.inside, in_words low]; decide) nofun nofun ready word_is (holds_small (n := -10) ready 18446744073709551606) (by simp) (by decide) h'
    have right : _ = number (.I32 (boolToU32 (decide (-(k : Int) ≤ -10)))) := right
    rw [decide_eq_false (by omega)] at right; subst right
    have h' := looks_ends (code := [.TESTOP (.inn .I32) .EQZ]) (stack := [number (.I32 (boolToU32 false))]) (locals' := #[n, some (int64 count), some (int64 word), some (int64 word), some (int64 18446744073709551606), some f, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16]) (stack' := [number (.I32 1)]) (by looking []; decide) h'
    obtain ⟨rfl, rfl⟩ := jump_ends (stack := []) h'
    cases leaves
    obtain ⟨rfl, rfl⟩ := ends_branch h
    exact ⟨count, _, _, _, _, _, rfl, rfl, by rw [digits_one one]; exact count_is⟩
  | case2 k high ih =>
    intro d word count c x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 after outcome low few word_is count_is h
    obtain ⟨_, _, _, _, less, body, leaves, h⟩ := loop_ends (stack := []) h
    have h' := looks_ends (code := [.LOCAL_GET 2, .CONST (.I64 18446744073709551606)]) (stack := []) (locals' := #[n, some (int64 count), some (int64 word), x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16]) (stack' := [int64 18446744073709551606, int64 word]) (by looking []) body
    obtain ⟨_, f, right, h'⟩ := row_still .not_above (by simp [Row.name, Language.Forms.inside, in_words low]; decide) nofun nofun ready word_is (holds_small (n := -10) ready 18446744073709551606) (by simp) (by decide) h'
    have right : _ = number (.I32 (boolToU32 (decide (-(k : Int) ≤ -10)))) := right
    rw [decide_eq_true (by omega)] at right; subst right
    have h' := looks_ends (code := [.TESTOP (.inn .I32) .EQZ]) (stack := [number (.I32 (boolToU32 true))]) (locals' := #[n, some (int64 count), some (int64 word), some (int64 word), some (int64 18446744073709551606), some f, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16]) (stack' := [number (.I32 0)]) (by looking []; decide) h'
    have h' : Within _ _ _ _ _ _ := jump_ends (stack := []) h'
    have h' := looks_ends (code := [.LOCAL_GET 2]) (stack := []) (locals' := #[n, some (int64 count), some (int64 word), some (int64 word), some (int64 18446744073709551606), some f, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16]) (stack' := [int64 word]) (by looking []) h'
    obtain ⟨_, ⟨next, rfl, next_is⟩, h'⟩ := (tens_passes ready tens word_is low).call (stack := []) h'
    rw [tenth_is] at next_is
    have h' := looks_ends (code := [.LOCAL_TEE 2, .DROP, .LOCAL_GET 1, .CONST (.I64 1)]) (stack := [int64 next]) (locals' := #[n, some (int64 count), some (int64 next), some (int64 word), some (int64 18446744073709551606), some f, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16]) (stack' := [int64 1, int64 count]) (by looking []) h'
    obtain ⟨_, f', ⟨count', rfl, count_is'⟩, h'⟩ := row_still (a := c) (b := 1) .sum (by simp [Row.name, Language.Forms.inside, Language.Forms.inWord]; omega) nofun (fun n is => by cases is; unfold Small; omega) ready count_is (holds_small (n := 1) ready 1) (by simp) (by decide) h'
    have h' := looks_ends (code := [.LOCAL_TEE 1, .DROP]) (stack := [int64 count']) (locals' := #[n, some (int64 count'), some (int64 next), some (int64 count), some (int64 1), some f, some f', x7, x8, x9, x10, x11, x12, x13, x14, x15, x16]) (stack' := []) (by looking []) h'
    obtain ⟨rfl, rfl⟩ := ends_branch h'
    cases leaves_here leaves
    obtain ⟨final, r, r1, r2, r3, r4, rfl, rfl, is⟩ := ih (c := c + 1) (by unfold Small at *; omega) (by rw [digits_more high] at few; omega) next_is (by simpa using count_is') (by simpa using h)
    exact ⟨final, r, r1, r2, r3, r4, rfl, rfl, by rw [digits_more high, show c + ((decimals (k / 10)).length + 1) - 1 = c + 1 + (decimals (k / 10)).length - 1 by omega]; exact is⟩

/-- A text that is being written: so many zeros still, then these digits. -/
def half_written (left : Nat) (digits : List Nat) : String := String.ofList (List.replicate left (Char.ofNat 0)) ++ Kernel.Runtime.numeral digits
abbrev half_bytes (left : Nat) (digits : List Nat) : List byte := List.replicate left 0 ++ digits.map fun digit => UInt8.ofNat (48 + digit)
theorem zero_bytes : (String.ofList (List.replicate left (Char.ofNat 0))).toUTF8.toList = List.replicate left 0 := by
  show (String.ofList _).toByteArray.toList = _
  rw [String.toByteArray_ofList]
  induction left with
  | zero => decide +kernel
  | succ left ih =>
    have joined (a b : ByteArray) : (a ++ b).toList = a.toList ++ b.toList := by simp [Kernel.Runtime.bytes_are]
    rw [List.replicate_succ, List.utf8Encode_cons, joined, ih, show [Char.ofNat 0].utf8Encode.toList = [0] by decide +kernel]; rfl
theorem half_is (decimal : Kernel.Runtime.Decimal digits) : (half_written left digits).toUTF8.toList = half_bytes left digits := by
  rw [half_written, joined_bytes, zero_bytes, Kernel.Runtime.numeral_bytes decimal]
theorem half_size (decimal : Kernel.Runtime.Decimal digits) : (half_written left digits).toUTF8.size = left + digits.length := by
  rw [← Kernel.byte_size, half_is decimal]; simp

theorem digit_letter {digit : Nat} (low : digit < 10) : "0123456789".toUTF8.toList[digit]? = some (UInt8.ofNat (48 + digit)) := by
  have : ∀ digit : Fin 10, "0123456789".toUTF8.toList[digit.1]? = some (UInt8.ofNat (48 + digit.1)) := by decide +kernel
  exact this ⟨digit, low⟩

/-- The word a small number is held in says it itself. -/
theorem low_word (ready : heap.ready s) (held : heap.holds s word a) (low : Small a) : word.toBitVec.toInt = a := by
  have is : (UInt64.ofBitVec (BitVec.ofInt 64 a)).toBitVec.toInt = a := by
    show (BitVec.ofInt 64 a).toInt = a
    rw [BitVec.toInt_ofInt]; unfold Small at low; simp only [Int.bmod]; omega
  rw [(heap.one_word ready held (holds_small ready _ is low)).mpr rfl, is]

theorem one_past {word : u64} {n : Nat} (is : word.toBitVec.toInt = n) (few : n < 2 ^ 32) : (word + 1).toBitVec.toInt = (n + 1 : Nat) := by
  have one : (1 : u64).toBitVec.toInt = 1 := by decide
  rw [UInt64.toBitVec_add, sum_exact (by rw [is]; unfold Small; omega) (by rw [one]; unfold Small; omega), is, one]; rfl

/-- The low half of a small word. -/
theorem cut_word {word : u64} {n : Nat} (is : word.toBitVec.toInt = n) (few : n < 2 ^ 32) : word.toUInt32.toNat = n := by
  have : word.toNat = n := by
    have size := word.toBitVec.isLt
    show word.toBitVec.toNat = n
    rw [BitVec.toInt_eq_toNat_cond] at is; split at is <;> omega
  rw [UInt64.toNat_toUInt32, this]; exact Nat.mod_eq_of_lt few

/-- One round of the writing: the number's last digit goes into its place, and the number loses it. -/
def written_round (made : Listing) (slow : Row → funcidx) (rem tens owned : funcidx) (numerals : globalidx) : List instr :=
  [.LOCAL_GET 11, .LOCAL_GET 12, .RELOP (.inn .I64) (.int (.GE .S))] ++ .BR_IF 1 :: ([.LOCAL_GET 11, .CONST (.I64 1), .BINOP (.inn .I64) (.int .ADD), .LOCAL_TEE 11, .DROP, .LOCAL_GET 10, .LOCAL_GET 11] ++ (row_code .sum 3 4 6 (slow .sum) ++
    ([.CONST (.I64 1)] ++ (row_code .difference 3 4 6 (slow .difference) ++ ([.LOCAL_TEE 13, .DROP, .LOCAL_GET 8, .LOCAL_GET 1, .LOCAL_GET 13] ++ (row_code .difference 3 4 6 (slow .difference) ++ ([narrow] ++ .GLOBAL_GET numerals ::
      ([.CONST (.I64 0), .LOCAL_GET 9, .CONST (.I64 10)] ++ .CALL rem :: (row_code .difference 3 4 6 (slow .difference) ++ ([narrow, .LOCAL_SET 15, .LOCAL_SET 14, .LOCAL_GET 14, .STRUCT_GET none made.place 0, .LOCAL_GET 14, .STRUCT_GET none made.place 1, .LOCAL_GET 15,
        .BINOP (.inn .I32) (.int .ADD)] ++ .ARRAY_GET (some .U) made.items :: ([widen, narrow, .LOCAL_SET 16, .LOCAL_SET 15, .LOCAL_SET 14, .LOCAL_GET 14, .STRUCT_GET none made.place 3] ++ .IF (._RESULT none) [.LOCAL_GET 14, .CALL owned] [] ::
          ([.LOCAL_GET 14, .STRUCT_GET none made.place 0, .LOCAL_GET 14, .STRUCT_GET none made.place 1, .LOCAL_GET 15, .BINOP (.inn .I32) (.int .ADD), .LOCAL_GET 16] ++ .ARRAY_SET made.items ::
            ([.LOCAL_GET 9] ++ .CALL tens :: ([.LOCAL_TEE 9, .DROP] ++ [.BR 0]))))))))))))))

section
variable {made : Listing} {items place : deftype} {slow : Row → funcidx} {rem tens owned : funcidx} {numerals : globalidx} {size : u32} {n one_ : Option val}
theorem written_loop (ready : heap.ready s) (spelled : heap.spelling = some made) (items_is : heap.types made.items = some items) (place_is : heap.types made.place = some place) (bytes : Bytes m made.items items)
    (tens_ : Tens s.FUNCS m slow rem tens) (finds : ∀ s, heap.ready s → ∃ address kept, m.GLOBALS[numerals.toNat]? = some address ∧ s.GLOBALS[address]? = some kept ∧ heap.text s kept.VALUE "0123456789")
    {count limit : u64} (count_is : count.toBitVec.toInt = size.toNat) (limit_is : limit.toBitVec.toInt = size.toNat) :
    ∀ (r k : Nat) {d} {at_ rest : u64} {tail : List Nat} {y2 y3 y4 y5 y6 y7 y13 y14 y15 y16 after outcome}, (r = 0 ∨ r = (decimals k).length) → Small (-(k : Int)) → Kernel.Runtime.Decimal tail → size.toNat = r + tail.length → at_.toBitVec.toInt = tail.length → rest.toBitVec.toInt = -(k : Int) →
      Within d ((s.written items place size (half_bytes r tail)).tostore, ⟨#[n, some (int64 count), y2, y3, y4, y5, y6, y7, some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (int64 rest), some (int64 1), some (int64 at_), some (int64 limit), y13, y14, y15, y16], m⟩) [] [.LOOP (._RESULT none) (written_round made slow rem tens owned numerals)] after outcome →
        ∃ locals : Locals, locals[8]? = some (some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size))) ∧ after = ((s.written items place size (half_bytes 0 (if r = 0 then tail else decimals k ++ tail))).tostore, ⟨locals, m⟩) ∧ outcome = .branch 0 [] := by
  intro r
  induction r with
  | zero =>
    intro k d at_ rest tail y2 y3 y4 y5 y6 y7 y13 y14 y15 y16 after outcome _ _ _ sized at_is _ h
    obtain ⟨_, _, _, _, less, body, leaves, h⟩ := loop_ends (stack := []) h
    have over : irelop_i64 (.GE .S) at_ limit = 1 := by
      show boolToU32 (decide (int64_signed at_ ≥ int64_signed limit)) = _
      rw [signed_int, signed_int, at_is, limit_is, decide_eq_true (by omega)]; rfl
    have h' := looks_ends (code := [.LOCAL_GET 11, .LOCAL_GET 12, .RELOP (.inn .I64) (.int (.GE .S))]) (stack := []) (locals' := #[n, some (int64 count), y2, y3, y4, y5, y6, y7, some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (int64 rest), some (int64 1), some (int64 at_), some (int64 limit), y13, y14, y15, y16]) (stack' := [number (.I32 1)]) (by looking []; exact over) body
    obtain ⟨rfl, rfl⟩ := jump_ends (stack := []) h'
    cases leaves
    obtain ⟨rfl, rfl⟩ := ends_branch h
    exact ⟨_, rfl, rfl, rfl⟩
  | succ r ih =>
    intro k d at_ rest tail y2 y3 y4 y5 y6 y7 y13 y14 y15 y16 after outcome long low decimal sized at_is rest_is h
    have few := size.toNat_lt
    have quiet (left : Nat) (digits : List Nat) (decimal : Kernel.Runtime.Decimal digits) (same : size.toNat = left + digits.length) := written_quiet (t := half_written left digits) ready spelled items_is place_is (by rw [half_size decimal]; exact same)
    have ready' := (quiet _ _ decimal sized).1.later.1
    rw [half_is decimal] at ready'
    obtain ⟨_, _, _, _, less, body, leaves, h⟩ := loop_ends (stack := []) h
    have over : irelop_i64 (.GE .S) at_ limit = 0 := by
      show boolToU32 (decide (int64_signed at_ ≥ int64_signed limit)) = _
      rw [signed_int, signed_int, at_is, limit_is, decide_eq_false (by omega)]; rfl
    have h' := looks_ends (code := [.LOCAL_GET 11, .LOCAL_GET 12, .RELOP (.inn .I64) (.int (.GE .S))]) (stack := []) (locals' := #[n, some (int64 count), y2, y3, y4, y5, y6, y7, some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (int64 rest), some (int64 1), some (int64 at_), some (int64 limit), y13, y14, y15, y16]) (stack' := [number (.I32 0)]) (by looking []; exact over) body
    have h' : Within _ _ _ _ _ _ := jump_ends (stack := []) h'
    obtain ⟨next, next_word, next_is⟩ : ∃ next, at_ + 1 = next ∧ next.toBitVec.toInt = (tail.length + 1 : Nat) := ⟨_, rfl, one_past at_is (by omega)⟩
    have add : binopTyped (.inn .I64) (.int .ADD) (.I64 at_) (.I64 1) = [.I64 next] := by rw [← next_word]; rfl
    have decimal2 : Kernel.Runtime.Decimal (k % 10 :: tail) := fun digit is => by
      rcases List.mem_cons.mp is with rfl | is
      · omega
      · exact decimal _ is
    have ready2 := (quiet r _ decimal2 (by simp; omega)).1.later.1
    rw [half_is decimal2] at ready2
    have rest_held := (heap.small ready' (by rw [rest_is]; exact low)).mpr rest_is
    have rest_held2 := (heap.small ready2 (by rw [rest_is]; exact low)).mpr rest_is
    have count_held := (heap.small ready' (by rw [count_is]; unfold Small; omega)).mpr count_is
    have next_held := (heap.small ready' (by rw [next_is]; unfold Small; omega)).mpr next_is
    have here_struct : (s.written items place size (half_bytes (r + 1) tail)).tostore.STRUCTS[s.STRUCTS.size]? = some ⟨place, #[.val (.ref (.REF_ARRAY_ADDR s.ARRAYS.size)), .val (number (.I32 0)), .val (number (.I32 size)), .val (number (.I32 0))]⟩ := by simp [Memory.written]
    have here_array : (s.written items place size (half_bytes (r + 1) tail)).tostore.ARRAYS[s.ARRAYS.size]? = some ⟨items, lettered (List.replicate r 0 ++ 0 :: tail.map fun digit => UInt8.ofNat (48 + digit))⟩ := by
      simp [Memory.written, half_bytes, List.replicate_succ']
    have h' := looks_ends (code := [.LOCAL_GET 11, .CONST (.I64 1), .BINOP (.inn .I64) (.int .ADD), .LOCAL_TEE 11, .DROP, .LOCAL_GET 10, .LOCAL_GET 11]) (stack := []) (locals' := #[n, some (int64 count), y2, y3, y4, y5, y6, y7, some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (int64 rest), some (int64 1), some (int64 next), some (int64 limit), y13, y14, y15, y16]) (stack' := [int64 next, int64 1]) (by looking [add]) h'
    obtain ⟨_, f1, ⟨past, rfl, past_is⟩, h'⟩ := row_still (stack := []) (a := 1) (b := (tail.length + 1 : Nat)) .sum (by simp [Row.name, Language.Forms.inside, Language.Forms.inWord]; omega) nofun (fun n is => by cases is; unfold Small; omega) ready' (holds_small ready' 1) next_held (by simp) (by decide) h'
    have h' := looks_ends (code := [.CONST (.I64 1)]) (stack := [int64 past]) (locals' := #[n, some (int64 count), y2, some (int64 1), some (int64 next), y5, some f1, y7, some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (int64 rest), some (int64 1), some (int64 next), some (int64 limit), y13, y14, y15, y16]) (stack' := [int64 1, int64 past]) (by looking []) h'
    obtain ⟨_, f2, ⟨back, rfl, back_is⟩, h'⟩ := row_still (stack := []) (a := 1 + (tail.length + 1 : Nat)) (b := 1) .difference (by simp [Row.name, Language.Forms.inside, Language.Forms.inWord]; omega) nofun (fun n is => by cases is; unfold Small; omega) ready' past_is (holds_small ready' 1) (by simp) (by decide) h'
    have h' := looks_ends (code := [.LOCAL_TEE 13, .DROP, .LOCAL_GET 8, .LOCAL_GET 1, .LOCAL_GET 13]) (stack := [int64 back]) (locals' := #[n, some (int64 count), y2, some (int64 past), some (int64 1), y5, some f2, y7, some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (int64 rest), some (int64 1), some (int64 next), some (int64 limit), some (int64 back), y14, y15, y16]) (stack' := [int64 back, int64 count, .ref (.REF_STRUCT_ADDR s.STRUCTS.size)]) (by looking []) h'
    obtain ⟨_, f3, ⟨spot, rfl, spot_is⟩, h'⟩ := row_still (stack := [.ref (.REF_STRUCT_ADDR s.STRUCTS.size)]) (a := size.toNat) (b := 1 + (tail.length + 1 : Nat) - 1) .difference (by simp [Row.name, Language.Forms.inside, Language.Forms.inWord]; omega) nofun (fun n is => by cases is; unfold Small; omega) ready' count_held back_is (by simp) (by decide) h'
    have spot_word := low_word ready' spot_is (by unfold Small; omega)
    have spot_cut : spot.toUInt32.toNat = r := cut_word (by rw [spot_word]; omega) (by omega)
    obtain ⟨address, kept, at_global, global_there, digits_there⟩ := finds _ ready'
    obtain ⟨from_, kind, array, start, ten, more, held, kept_is, at_struct, _, ten_is, fits, at_array, spelt⟩ := heap.text_there spelled ready' digits_there
    have h' := looks_ends (code := [narrow]) (stack := [int64 spot, .ref (.REF_STRUCT_ADDR s.STRUCTS.size)]) (locals' := #[n, some (int64 count), y2, some (int64 count), some (int64 back), y5, some f3, y7, some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (int64 rest), some (int64 1), some (int64 next), some (int64 limit), some (int64 back), y14, y15, y16]) (stack' := [number (.I32 spot.toUInt32), .ref (.REF_STRUCT_ADDR s.STRUCTS.size)]) (by looking []) h'
    replace h' := global_ends (stack := [number (.I32 spot.toUInt32), .ref (.REF_STRUCT_ADDR s.STRUCTS.size)]) at_global global_there h'
    rw [kept_is] at h'
    have h' := looks_ends (code := [.CONST (.I64 0), .LOCAL_GET 9, .CONST (.I64 10)]) (stack := [.ref (.REF_STRUCT_ADDR from_), number (.I32 spot.toUInt32), .ref (.REF_STRUCT_ADDR s.STRUCTS.size)]) (locals' := #[n, some (int64 count), y2, some (int64 count), some (int64 back), y5, some f3, y7, some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (int64 rest), some (int64 1), some (int64 next), some (int64 limit), some (int64 back), y14, y15, y16]) (stack' := [int64 10, int64 rest, int64 0, .ref (.REF_STRUCT_ADDR from_), number (.I32 spot.toUInt32), .ref (.REF_STRUCT_ADDR s.STRUCTS.size)]) (by looking []) h'
    obtain ⟨_, ⟨last, rfl, last_held⟩, h'⟩ := (rem_passes ready' tens_ rest_held low).call (stack := [int64 0, .ref (.REF_STRUCT_ADDR from_), number (.I32 spot.toUInt32), .ref (.REF_STRUCT_ADDR s.STRUCTS.size)]) h'
    rw [last_is] at last_held
    obtain ⟨_, f4, ⟨digit, rfl, digit_is⟩, h'⟩ := row_still (stack := [.ref (.REF_STRUCT_ADDR from_), number (.I32 spot.toUInt32), .ref (.REF_STRUCT_ADDR s.STRUCTS.size)]) (a := 0) (b := -((k % 10 : Nat) : Int)) .difference (by simp [Row.name, Language.Forms.inside, Language.Forms.inWord]; omega) nofun (fun n is => by cases is; unfold Small; omega) ready' (holds_small ready' 0) last_held (by simp) (by decide) h'
    have digit_word := low_word ready' digit_is (by unfold Small; omega)
    have digit_cut : digit.toUInt32.toNat = k % 10 := cut_word (by rw [digit_word]; omega) (by omega)
    have h' := looks_ends (code := [narrow, .LOCAL_SET 15, .LOCAL_SET 14, .LOCAL_GET 14, .STRUCT_GET none made.place 0, .LOCAL_GET 14, .STRUCT_GET none made.place 1, .LOCAL_GET 15, .BINOP (.inn .I32) (.int .ADD)]) (stack := [int64 digit, .ref (.REF_STRUCT_ADDR from_), number (.I32 spot.toUInt32), .ref (.REF_STRUCT_ADDR s.STRUCTS.size)]) (locals' := #[n, some (int64 count), y2, some (int64 0), some (int64 last), y5, some f4, y7, some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (int64 rest), some (int64 1), some (int64 next), some (int64 limit), some (int64 back), some (.ref (.REF_STRUCT_ADDR from_)), some (number (.I32 digit.toUInt32)), y16]) (stack' := [number (.I32 (start + digit.toUInt32)), .ref (.REF_ARRAY_ADDR array), number (.I32 spot.toUInt32), .ref (.REF_STRUCT_ADDR s.STRUCTS.size)]) (by looking [at_struct, text_fields]) h'
    have at_digit : (start + digit.toUInt32).toNat = start.toNat + k % 10 := by
      rw [UInt32.toNat_add, digit_cut]; exact Nat.mod_eq_of_lt (by rw [ten_is, show "0123456789".toUTF8.size = 10 from by decide +kernel] at fits; omega)
    have h' := byte_ends at_array (b := UInt8.ofNat (48 + k % 10)) (stack := [number (.I32 spot.toUInt32), .ref (.REF_STRUCT_ADDR s.STRUCTS.size)]) (by rw [at_digit]; exact spelt _ _ (digit_letter (by omega))) h'
    have h' := looks_ends (code := [widen, narrow, .LOCAL_SET 16, .LOCAL_SET 15, .LOCAL_SET 14, .LOCAL_GET 14, .STRUCT_GET none made.place 3]) (stack := [number (.I32 (UInt32.ofNat (UInt8.ofNat (48 + k % 10)).toNat)), number (.I32 spot.toUInt32), .ref (.REF_STRUCT_ADDR s.STRUCTS.size)]) (locals' := #[n, some (int64 count), y2, some (int64 0), some (int64 last), y5, some f4, y7, some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (int64 rest), some (int64 1), some (int64 next), some (int64 limit), some (int64 back), some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (number (.I32 spot.toUInt32)), some (number (.I32 (UInt32.ofNat (UInt8.ofNat (48 + k % 10)).toNat)))]) (stack' := [number (.I32 0)]) (by looking [here_struct]) h'
    obtain ⟨_, _, _, skipped, none_, h'⟩ := choice_not (stack := []) h'
    obtain ⟨rfl, rfl⟩ := ends_done skipped
    cases none_
    have h' := looks_ends (code := [.LOCAL_GET 14, .STRUCT_GET none made.place 0, .LOCAL_GET 14, .STRUCT_GET none made.place 1, .LOCAL_GET 15, .BINOP (.inn .I32) (.int .ADD), .LOCAL_GET 16]) (stack := []) (locals' := #[n, some (int64 count), y2, some (int64 0), some (int64 last), y5, some f4, y7, some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (int64 rest), some (int64 1), some (int64 next), some (int64 limit), some (int64 back), some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (number (.I32 spot.toUInt32)), some (number (.I32 (UInt32.ofNat (UInt8.ofNat (48 + k % 10)).toNat)))]) (stack' := [number (.I32 (UInt32.ofNat (UInt8.ofNat (48 + k % 10)).toNat)), number (.I32 (0 + spot.toUInt32)), .ref (.REF_ARRAY_ADDR s.ARRAYS.size)]) (by looking [here_struct]) h'
    replace h' := letter_ends (stack := []) (front := List.replicate r 0) (old := 0) (back := tail.map fun digit => UInt8.ofNat (48 + digit)) bytes (letter _) here_array (by rw [UInt32.zero_add, spot_cut]; simp) h'
    have wrote : ({ (s.written items place size (half_bytes (r + 1) tail)).tostore with ARRAYS := (s.written items place size (half_bytes (r + 1) tail)).tostore.ARRAYS.set! s.ARRAYS.size ⟨items, lettered (List.replicate r 0 ++ UInt8.ofNat (48 + k % 10) :: tail.map fun digit => UInt8.ofNat (48 + digit))⟩ } : store) = (s.written items place size (half_bytes r (k % 10 :: tail))).tostore := by
      simp only [Memory.written, last_put]; rfl
    rw [wrote] at h'
    have h' := looks_ends (code := [.LOCAL_GET 9]) (stack := []) (locals' := #[n, some (int64 count), y2, some (int64 0), some (int64 last), y5, some f4, y7, some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (int64 rest), some (int64 1), some (int64 next), some (int64 limit), some (int64 back), some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (number (.I32 spot.toUInt32)), some (number (.I32 (UInt32.ofNat (UInt8.ofNat (48 + k % 10)).toNat)))]) (stack' := [int64 rest]) (by looking []) h'
    obtain ⟨_, ⟨fewer, rfl, fewer_is⟩, h'⟩ := (tens_passes ready2 tens_ rest_held2 low).call (stack := []) h'
    rw [tenth_is] at fewer_is
    have h' := looks_ends (code := [.LOCAL_TEE 9, .DROP]) (stack := [int64 fewer]) (locals' := #[n, some (int64 count), y2, some (int64 0), some (int64 last), y5, some f4, y7, some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (int64 fewer), some (int64 1), some (int64 next), some (int64 limit), some (int64 back), some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (number (.I32 spot.toUInt32)), some (number (.I32 (UInt32.ofNat (UInt8.ofNat (48 + k % 10)).toNat)))]) (stack' := []) (by looking []) h'
    obtain ⟨rfl, rfl⟩ := ends_branch h'
    cases leaves_here leaves
    have low' : Small (-((k / 10 : Nat) : Int)) := by unfold Small at *; omega
    have fewer_word := low_word ready2 fewer_is low'
    have long' : r = 0 ∨ r = (decimals (k / 10)).length := by
      by_cases one : k < 10
      · rw [digits_one one] at long; omega
      · rw [digits_more one] at long; omega
    obtain ⟨locals, there, rfl, rfl⟩ := ih (k / 10) long' low' decimal2 (by simp; omega) next_is fewer_word h
    refine ⟨_, there, ?_, rfl⟩
    rw [ite_eq_right (Nat.succ_ne_zero r)]
    by_cases one : k < 10
    · rw [digits_one one] at long; rw [ite_eq_left (by omega), decimals, ite_eq_left one, Nat.mod_eq_of_lt one]; rfl
    · rw [digits_more one] at long; rw [ite_eq_right (by have := Kernel.Runtime.decimals_some (k / 10); have := List.length_pos_iff.mpr this; omega), decimals.eq_def k, ite_eq_right one, List.append_assoc]; rfl
end
/-- What `negated_digits` compiles to: the digits of the number below. -/
def negated_code (made : Listing) (slow : Row → funcidx) (rem tens owned : funcidx) (numerals : globalidx) : List instr :=
  [.CONST (.I64 1), .LOCAL_TEE 1, .DROP, .LOCAL_GET 0, .LOCAL_TEE 2, .DROP] ++ .BLOCK (._RESULT none) [.LOOP (._RESULT none) (counted_round slow tens)] :: ([.LOCAL_GET 1, narrow, .LOCAL_SET 7, .LOCAL_GET 7] ++ .ARRAY_NEW_DEFAULT made.items ::
    ([.CONST (.I32 0), .LOCAL_GET 7, .CONST (.I32 0)] ++ .STRUCT_NEW made.place :: ([.LOCAL_TEE 8, .DROP, .LOCAL_GET 0, .LOCAL_TEE 9, .DROP, .CONST (.I64 1), .LOCAL_TEE 10, .DROP, .CONST (.I64 0), .LOCAL_TEE 11, .DROP, .LOCAL_GET 1, .CONST (.I64 1)] ++
      (row_code .sum 3 4 6 (slow .sum) ++ ([.LOCAL_GET 10] ++ (row_code .difference 3 4 6 (slow .difference) ++ ([.LOCAL_SET 12, .CONST (.I64 0), .LOCAL_TEE 11, .DROP] ++ .BLOCK (._RESULT none) [.LOOP (._RESULT none) (written_round made slow rem tens owned numerals)] ::
        [.LOCAL_GET 8])))))))

/-- The digits of a small number, given as its negative, are written into a new text and nothing else changes. -/
theorem negated_ends {made : Listing} {items place : deftype} {slow : Row → funcidx} {rem tens owned : funcidx} {numerals : globalidx} (ready : heap.ready s) (spelled : heap.spelling = some made) (items_is : heap.types made.items = some items) (place_is : heap.types made.place = some place)
    (bytes : Bytes m made.items items) (structs : Spelled m made.place place) (tens_ : Tens s.FUNCS m slow rem tens)
    (finds : ∀ s, heap.ready s → ∃ address kept, m.GLOBALS[numerals.toNat]? = some address ∧ s.GLOBALS[address]? = some kept ∧ heap.text s kept.VALUE "0123456789")
    {k : Nat} (low : Small (-(k : Int))) (rest_held : heap.holds s rest (-(k : Int))) {x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 after outcome} (h : Within d (s.tostore, ⟨#[some (int64 rest), x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16], m⟩) [] (negated_code made slow rem tens owned numerals) after outcome) :
    ∃ (s' : Memory) (locals : Locals) (v : val), heap.Quiet s s' ∧ heap.text s' v (Kernel.Runtime.numeral (decimals k)) ∧ after = (s'.tostore, ⟨locals, m⟩) ∧ outcome = .values (pushed [v]) := by
  have h := looks_ends (code := [.CONST (.I64 1), .LOCAL_TEE 1, .DROP, .LOCAL_GET 0, .LOCAL_TEE 2, .DROP]) (stack := []) (locals' := #[some (int64 rest), some (int64 1), some (int64 rest), x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16]) (stack' := []) (by looking []) h
  obtain ⟨_, _, _, _, _, body, leaves, h⟩ := block_ends (stack := []) h
  obtain ⟨count, fin, r1, r2, r3, r4, rfl, rfl, count_held⟩ := counted_ends ready tens_ k (c := 1) low (by have := few_digits low; omega) rest_held (holds_small ready 1) body
  obtain rfl := leaves_here (continuation := []) leaves
  have some_ := List.length_pos_iff.mpr (Kernel.Runtime.decimals_some k)
  have few := few_digits low
  rw [show 1 + (decimals k).length - 1 = (decimals k).length by omega] at count_held
  have count_is := low_word ready count_held (by unfold Small; omega)
  obtain ⟨size, size_word, size_is⟩ : ∃ size, count.toUInt32 = size ∧ size.toNat = (decimals k).length := ⟨_, rfl, cut_word count_is (by omega)⟩
  rw [← size_is] at count_is
  have h := looks_ends (code := [.LOCAL_GET 1, narrow, .LOCAL_SET 7, .LOCAL_GET 7]) (stack := []) (locals' := #[some (int64 rest), some (int64 count), fin, r1, r2, r3, r4, some (number (.I32 size)), x8, x9, x10, x11, x12, x13, x14, x15, x16]) (stack' := [number (.I32 size)]) (by looking [size_word]) h
  have h := letters_fresh (stack := []) bytes h
  have h := looks_ends (code := [.CONST (.I32 0), .LOCAL_GET 7, .CONST (.I32 0)]) (stack := [.ref (.REF_ARRAY_ADDR s.ARRAYS.size)]) (locals' := #[some (int64 rest), some (int64 count), fin, r1, r2, r3, r4, some (number (.I32 size)), x8, x9, x10, x11, x12, x13, x14, x15, x16]) (stack' := [number (.I32 0), number (.I32 size), number (.I32 0), .ref (.REF_ARRAY_ADDR s.ARRAYS.size)]) (by looking []) h
  obtain ⟨in_module, fields, expands, four, plain⟩ := structs
  have h := struct_ends (vs := [number (.I32 0), number (.I32 size), number (.I32 0), .ref (.REF_ARRAY_ADDR s.ARRAYS.size)]) (stack := []) in_module expands plain (by simp [four]) h
  have h : Within _ ((s.written items place size (List.replicate size.toNat 0)).tostore, _) _ _ after outcome := h
  rw [show List.replicate size.toNat (0 : byte) = half_bytes size.toNat [] by simp [half_bytes]] at h
  have quiet (left : Nat) (digits : List Nat) (decimal : Kernel.Runtime.Decimal digits) (same : size.toNat = left + digits.length) := written_quiet (t := half_written left digits) ready spelled items_is place_is (by rw [half_size decimal]; exact same)
  have none_ : Kernel.Runtime.Decimal [] := fun _ is => nomatch is
  have ready' := (quiet size.toNat [] none_ (by simp)).1.later.1
  rw [half_is none_] at ready'
  have low_size : Small (size.toNat : Int) := by unfold Small; omega
  have count_held := (heap.small ready' (by rw [count_is]; exact low_size)).mpr count_is
  have h := looks_ends (code := [.LOCAL_TEE 8, .DROP, .LOCAL_GET 0, .LOCAL_TEE 9, .DROP, .CONST (.I64 1), .LOCAL_TEE 10, .DROP, .CONST (.I64 0), .LOCAL_TEE 11, .DROP, .LOCAL_GET 1, .CONST (.I64 1)]) (stack := [.ref (.REF_STRUCT_ADDR s.STRUCTS.size)]) (locals' := #[some (int64 rest), some (int64 count), fin, r1, r2, r3, r4, some (number (.I32 size)), some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (int64 rest), some (int64 1), some (int64 0), x12, x13, x14, x15, x16]) (stack' := [int64 1, int64 count]) (by looking []) h
  obtain ⟨_, f1, ⟨past, rfl, past_is⟩, h⟩ := row_still (stack := []) (a := size.toNat) (b := 1) .sum (by simp [Row.name, Language.Forms.inside, Language.Forms.inWord]; omega) nofun (fun n is => by cases is; unfold Small; omega) ready' count_held (holds_small ready' 1) (by simp) (by decide) h
  have h := looks_ends (code := [.LOCAL_GET 10]) (stack := [int64 past]) (locals' := #[some (int64 rest), some (int64 count), fin, some (int64 count), some (int64 1), r3, some f1, some (number (.I32 size)), some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (int64 rest), some (int64 1), some (int64 0), x12, x13, x14, x15, x16]) (stack' := [int64 1, int64 past]) (by looking []) h
  obtain ⟨_, f2, ⟨limit, rfl, limit_is⟩, h⟩ := row_still (stack := []) (a := size.toNat + 1) (b := 1) .difference (by simp [Row.name, Language.Forms.inside, Language.Forms.inWord]; omega) nofun (fun n is => by cases is; unfold Small; omega) ready' past_is (holds_small ready' 1) (by simp) (by decide) h
  have h := looks_ends (code := [.LOCAL_SET 12, .CONST (.I64 0), .LOCAL_TEE 11, .DROP]) (stack := [int64 limit]) (locals' := #[some (int64 rest), some (int64 count), fin, some (int64 past), some (int64 1), r3, some f2, some (number (.I32 size)), some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)), some (int64 rest), some (int64 1), some (int64 0), some (int64 limit), x13, x14, x15, x16]) (stack' := []) (by looking []) h
  have limit_is := low_word ready' limit_is (by unfold Small; omega)
  obtain ⟨_, _, _, _, _, body, leaves, h⟩ := block_ends (stack := []) h
  obtain ⟨locals, there, rfl, rfl⟩ := written_loop ready spelled items_is place_is bytes tens_ finds count_is (by rw [limit_is]; omega) size.toNat k (.inr size_is) low none_ (by simp) (at_ := 0) (by decide) (low_word ready rest_held low) body
  obtain rfl := leaves_here (continuation := []) leaves
  rw [ite_eq_right (by omega), List.append_nil] at h
  have h := straight_ends (code := [.LOCAL_GET 8]) (rest := []) (stack := []) (stack' := [.ref (.REF_STRUCT_ADDR s.STRUCTS.size)]) (by rw [straight_get there]; rfl) h
  obtain ⟨rfl, rfl⟩ := ends_done h
  have decimal := Kernel.Runtime.decimals_decimal k
  have done := quiet 0 (decimals k) decimal (by omega)
  rw [half_is decimal] at done
  exact ⟨_, locals, .ref (.REF_STRUCT_ADDR s.STRUCTS.size), done.1, by have := done.2; rwa [half_written, List.replicate_zero, String.ofList_nil, String.empty_append] at this, rfl, rfl⟩
end Language.Wasm
