/- The program's function that joins two texts, `joined` of wax/types/texts.wax: a text of zeros as long as both, the bytes of the one and then the
   other copied into it. -/
import copying
import equating
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false

theorem joined_bytes (a b : String) : (a ++ b).toUTF8.toList = a.toUTF8.toList ++ b.toUTF8.toList := by
  rw [_root_.Wasm.ByteArray.toList_eq_data_toList, _root_.Wasm.ByteArray.toList_eq_data_toList, _root_.Wasm.ByteArray.toList_eq_data_toList]
  simp [String.toUTF8]
theorem empty_text {t : String} (none : t.toUTF8.size = 0) : t = "" :=
  Kernel.same_text (by rw [List.eq_nil_of_length_eq_zero ((Kernel.byte_size t).trans none), List.eq_nil_of_length_eq_zero (Kernel.byte_size "")])

/-- The last of the arrays written anew. -/
theorem last_put {xs : Array α} {x y : α} : (xs ++ #[x]).set! xs.size y = xs ++ #[y] := by
  refine Array.ext_getElem? fun k => ?_
  by_cases here : xs.size = k
  · subst here; rw [set_there (by simp)]; simp
  · rw [set_else here]; simp [Array.getElem?_push, Ne.symm here]

/-- The number of a text's bytes, on the stack. -/
def bytes_of (made : Listing) (x : localidx) : List instr := [.LOCAL_GET x, .STRUCT_GET none made.place 2, widen]
/-- Whether a text has none. -/
def none_of (made : Listing) (x : localidx) : List instr := bytes_of made x ++ [.CONST (.I64 0), .RELOP (.inn .I64) (.int .EQ)]
def joining_code (made : Listing) (slow copied : funcidx) : List instr :=
  none_of made 1 ++ .IF (._RESULT none) [.LOCAL_GET 0, .RETURN] [] :: (none_of made 0 ++ .IF (._RESULT none) [.LOCAL_GET 1, .RETURN] [] :: ((bytes_of made 0 ++ bytes_of made 1) ++ (row_code .sum 2 3 4 slow ++
    ([narrow, .LOCAL_SET 5, .LOCAL_GET 5] ++ .ARRAY_NEW_DEFAULT made.items :: ([.CONST (.I32 0), .LOCAL_GET 5, .CONST (.I32 0)] ++ .STRUCT_NEW made.place ::
      ((.LOCAL_TEE 6 :: .DROP :: .LOCAL_GET 0 :: .CONST (.I64 0) :: (bytes_of made 0 ++ [.LOCAL_GET 6, .CONST (.I64 0)])) ++ .CALL copied ::
        ((.LOCAL_GET 1 :: .CONST (.I64 0) :: (bytes_of made 1 ++ .LOCAL_GET 6 :: bytes_of made 0)) ++ [.CALL copied, .LOCAL_GET 6])))))))

/-- The function at this place is written so, takes so many values and gives so many. -/
def Coded (functions : Array funcinst) (m : moduleinst) (x : funcidx) (takes_ gives_ declared_ : Nat) (code : List instr) : Prop := ∃ address callee takes gives place declared,
  m.FUNCS[x.toNat]? = some address ∧ functions[address]? = some callee ∧ callee.MODULE = m ∧ expanddt callee.TYPE = some (.FUNC takes gives) ∧ takes.length = takes_ ∧ gives.length = gives_ ∧
  callee.CODE = .wasm ⟨place, declared, code⟩ ∧ declared.length = declared_
/-- The function at this place joins texts. -/
def Joining (functions : Array funcinst) (m : moduleinst) (made : Listing) (x : funcidx) : Prop := ∃ slow copied slow' owned,
  Coded functions m x 2 1 5 (joining_code made slow copied) ∧ Coded functions m copied 5 0 8 (copying_code made slow' owned)

/-- A call that copies all bytes of a text into one that is being made. -/
theorem copied_call {made : Listing} {s : store} {m : moduleinst} {old front back : List byte} {array : arrayaddr} {source : arrayinst} {t : String} (written : Coded s.FUNCS m copied 5 0 8 (copying_code made slow owned)) (typed : Bytes m made.items type) (apart : target ≠ array)
    (one : s.STRUCTS[text]? = some ⟨kind, #[.val (.ref (.REF_ARRAY_ADDR array)), .val (number (.I32 start)), .val (number (.I32 size)), more]⟩) (two : s.STRUCTS[new]? = some ⟨kind', spelled target 0 size' 0⟩)
    (at_target : s.ARRAYS[target]? = some ⟨type, lettered (front ++ (old ++ back))⟩) (at_source : s.ARRAYS[array]? = some source) (few : (front ++ (old ++ back)).length < 2 ^ 32)
    (count : size.toNat = t.toUTF8.size) (count' : old.length = t.toUTF8.size) (place : at_.toNat = front.length) (inside : start.toNat + size.toNat ≤ 2 ^ 32)
    (some_ : t.toUTF8.size ≠ 0) (are : ∀ (i : Nat) (b : byte), t.toUTF8.toList[i]? = some b → source.FIELDS[start.toNat + i]? = some (.pack (.PACK .I8 (UInt64.ofNat b.toNat))))
    (h : Within d (s, ⟨locals, m⟩) (pushed ([int64 at_, .ref (.REF_STRUCT_ADDR new), int64 size.toUInt64, int64 0, .ref (.REF_STRUCT_ADDR text)] ++ stack)) (.CALL copied :: rest) after outcome) :
    Within d ({ s with ARRAYS := s.ARRAYS.set! target ⟨type, lettered (front ++ (t.toUTF8.toList ++ back))⟩ }, ⟨locals, m⟩) (pushed stack) rest after outcome := by
  obtain ⟨address, callee, takes, gives, place', declared, at_address, found, home, typed', five, zero, code, eight⟩ := written
  rw [pushed_append] at h
  obtain ⟨_, h⟩ := call_reference at_address h
  obtain ⟨lower, between, last, less, body, _, valued, _⟩ := reference_ends (arguments := [.ref (.REF_STRUCT_ADDR text), int64 0, int64 size.toUInt64, .ref (.REF_STRUCT_ADDR new), int64 at_]) found typed' code (by simp [five]) h
  rw [home] at body
  match declared, eight with
  | [_, _, _, _, _, _, _, _], _ =>
  have wide : size.toUInt64.toNat = size.toNat := by simp
  have low := size.toNat_lt
  obtain ⟨locals', rfl, rfl⟩ := copying_ends typed apart one two at_target at_source few (bytes := t.toUTF8.toList) (from_ := 0) (to_ := size.toUInt64) (Nat.zero_le _) (by rw [Kernel.byte_size, wide, count]; rfl) (by rw [count', wide, count]; rfl) place (by omega) (by omega)
    (by rw [wide, count]; exact Nat.pos_of_ne_zero some_) (fun k b is => are k b is) (by simpa using body)
  simpa using (valued [] zero.symm (.inl rfl)).higher (Nat.le_of_lt less)

/-- A choice whose other side returns a local's value. -/
theorem early_ends {s : store} {m : moduleinst} {yes : Bool} (there : locals[x.toNat]? = some (some v)) (h : Within d (s, ⟨locals, m⟩) (pushed [number (.I32 (boolToU32 yes))]) (.IF (._RESULT none) [.LOCAL_GET x, .RETURN] [] :: rest) after outcome) :
    if yes then after = (s, ⟨locals, m⟩) ∧ outcome = .returned (pushed [v]) else Within d (s, ⟨locals, m⟩) [] rest after outcome := by
  obtain ⟨_, _, _, side, leaves, h⟩ := choice_ends (stack := []) h
  cases yes with
  | false =>
    obtain ⟨rfl, rfl⟩ := ends_done (by simpa [boolToU32] using side)
    cases leaves; simpa using h
  | true =>
    have side := straight_ends (code := [.LOCAL_GET x]) (rest := [.RETURN]) (stack := []) (stack' := [v]) (by rw [straight_get there]; rfl) (by simpa [boolToU32] using side)
    obtain ⟨rfl, rfl⟩ := ends_returned side
    cases leaves
    exact ends_returned (values_within (stack := []) (pushed_values (vs := [v])) (by simpa using h))

namespace Layout
variable {layout : Layout} {mine other : layout.Side} {functions : Array funcinst} {first : Memory} {numbers : layout.Numbers mine other functions first}
theorem joins {m : moduleinst} {made : Listing} (shaped : (layout.heap numbers).Shaped m places) (spelling : (layout.heap numbers).spelling = some made) (joining : Joining functions m made x) : (layout.heap numbers).Joins m x := by
  obtain ⟨slow, copied, slow', owned, ⟨address, callee, takes, gives, place, declared, at_address, found, home, typed, two, one, code_known, five⟩, copying⟩ := joining
  refine ⟨address, at_address, fun {d s own under v w a b type rest after outcome} few ready is_a is_b h => ?_⟩
  have functions_are := Heap.functions_kept _ ready
  obtain ⟨items, texts, items_is, place_is, bytes, structs, _⟩ := shaped.spelled _ spelling
  obtain ⟨lower, between, last, less, ends, _, valued, _⟩ := reference_ends (arguments := [w, v].reverse) (by rw [functions_are]; exact found) typed code_known (by simp [two]) h
  rw [home] at ends
  match declared, five with
  | [_, _, _, _, _], _ =>
  obtain ⟨text, kind, array, start, size, more, held, v_is, at_struct, count, inside, at_array, are, _⟩ := id is_a
  obtain ⟨text', kind', array', start', size', more', held', w_is, at_struct', count', inside', at_array', are', _⟩ := id is_b
  subst v_is; subst w_is
  have zero_word (n : u32) : relopTyped (.inn .I64) (.int .EQ) (.I64 n.toUInt64) (.I64 0) = boolToU32 (decide (n = 0)) := by
    have : n.toUInt64 = 0 ↔ n = 0 := by rw [← UInt64.toNat_inj, ← UInt32.toNat_inj]; simp
    show boolToU32 (n.toUInt64 == 0) = _
    rw [← decide_eq_decide.mpr this]; rfl
  have none_there {n : u32} {t : String} (count : n.toNat = t.toUTF8.size) (is : n = 0) : t = "" := empty_text (by rw [← count, is]; rfl)
  obtain ⟨e1, e2, e3, e4, e5, ends⟩ : ∃ e1 e2 e3 e4 e5, Within lower (s.tostore, ⟨#[some (.ref (.REF_STRUCT_ADDR text)), some (.ref (.REF_STRUCT_ADDR text')), e1, e2, e3, e4, e5], m⟩) [] (joining_code made slow copied) between last :=
    ⟨_, _, _, _, _, by simpa using ends⟩
  have ends := looks_ends (code := none_of made 1) (locals' := #[some (.ref (.REF_STRUCT_ADDR text)), some (.ref (.REF_STRUCT_ADDR text')), e1, e2, e3, e4, e5]) (stack := []) (stack' := [number (.I32 (boolToU32 (decide (size' = 0))))]) (by looking [none_of, bytes_of, at_struct', zero_word]) ends
  have ends := early_ends (v := .ref (.REF_STRUCT_ADDR text)) rfl ends
  by_cases no_b : size' = 0
  · rw [ite_eq_left (by simpa using no_b)] at ends
    obtain ⟨rfl, rfl⟩ := ends
    refine ⟨s, .ref (.REF_STRUCT_ADDR text), .same ready, ?_, by simpa using (valued [.ref (.REF_STRUCT_ADDR text)] one.symm (.inr ⟨[], rfl⟩)).higher (Nat.le_of_lt less)⟩
    rw [none_there count' no_b, String.append_empty]; exact is_a
  rw [ite_eq_right (by simpa using no_b)] at ends
  have ends := looks_ends (code := none_of made 0) (locals' := #[some (.ref (.REF_STRUCT_ADDR text)), some (.ref (.REF_STRUCT_ADDR text')), e1, e2, e3, e4, e5]) (stack := []) (stack' := [number (.I32 (boolToU32 (decide (size = 0))))]) (by looking [none_of, bytes_of, at_struct, zero_word]) ends
  have ends := early_ends (v := .ref (.REF_STRUCT_ADDR text')) rfl ends
  by_cases no_a : size = 0
  · rw [ite_eq_left (by simpa using no_a)] at ends
    obtain ⟨rfl, rfl⟩ := ends
    refine ⟨s, .ref (.REF_STRUCT_ADDR text'), .same ready, ?_, by simpa using (valued [.ref (.REF_STRUCT_ADDR text')] one.symm (.inr ⟨[], rfl⟩)).higher (Nat.le_of_lt less)⟩
    rw [none_there count no_a, String.empty_append]; exact is_b
  rw [ite_eq_right (by simpa using no_a)] at ends
  have ends := looks_ends (code := bytes_of made 0 ++ bytes_of made 1) (locals' := #[some (.ref (.REF_STRUCT_ADDR text)), some (.ref (.REF_STRUCT_ADDR text')), e1, e2, e3, e4, e5]) (stack := []) (stack' := [int64 size'.toUInt64, int64 size.toUInt64])
    (by looking [bytes_of, at_struct, at_struct']) ends
  obtain ⟨sum, computes, sum_is⟩ : ∃ sum, binopTyped (.inn .I64) (.int .ADD) (.I64 size.toUInt64) (.I64 size'.toUInt64) = [.I64 sum] ∧ sum.toNat = size.toNat + size'.toNat :=
    ⟨size.toUInt64 + size'.toUInt64, rfl, by rw [UInt64.toNat_add, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]; exact Nat.mod_eq_of_lt (by omega)⟩
  have low := size.toNat_lt; have low' := size'.toNat_lt
  have ends := low_row rfl computes rfl (small_word (by rw [UInt32.toNat_toUInt64]; omega)) (small_word (by rw [UInt32.toNat_toUInt64]; omega)) (small_word (by omega)) (by simp) (by decide) ends
  obtain ⟨n, n_is, count_n⟩ : ∃ n, sum.toUInt32 = n ∧ n.toNat = size.toNat + size'.toNat := ⟨_, rfl, by rw [UInt64.toNat_toUInt32, sum_is]; exact Nat.mod_eq_of_lt (by omega)⟩
  have ends := looks_ends (code := [narrow, .LOCAL_SET 5, .LOCAL_GET 5]) (locals' := #[some (.ref (.REF_STRUCT_ADDR text)), some (.ref (.REF_STRUCT_ADDR text')), some (int64 size.toUInt64), some (int64 size'.toUInt64), some (int64 sum), some (number (.I32 n)), e5])
    (stack' := [number (.I32 n)]) (by looking [n_is]) ends
  have ends := letters_fresh (stack := []) bytes ends
  have ends := looks_ends (code := [.CONST (.I32 0), .LOCAL_GET 5, .CONST (.I32 0)]) (locals' := #[some (.ref (.REF_STRUCT_ADDR text)), some (.ref (.REF_STRUCT_ADDR text')), some (int64 size.toUInt64), some (int64 size'.toUInt64), some (int64 sum), some (number (.I32 n)), e5])
    (stack' := [number (.I32 0), number (.I32 n), number (.I32 0), .ref (.REF_ARRAY_ADDR s.ARRAYS.size)]) (by looking []) ends
  obtain ⟨in_module, fields, expands, four, plain⟩ := structs
  have ends := struct_ends (vs := [number (.I32 0), number (.I32 n), number (.I32 0), .ref (.REF_ARRAY_ADDR s.ARRAYS.size)]) (stack := []) in_module expands plain (by simp [four]) ends
  /- the two copies write the new text's array alone -/
  let made_of (bytes : List byte) : store := (s.written items texts n bytes).tostore
  have in_store (bytes) : (made_of bytes).STRUCTS[s.STRUCTS.size]? = some ⟨texts, spelled s.ARRAYS.size 0 n 0⟩ := by simp [made_of, Memory.written]
  have in_array (bytes) : (made_of bytes).ARRAYS[s.ARRAYS.size]? = some ⟨items, lettered bytes⟩ := by simp [made_of, Memory.written]
  have put (one two : List byte) : { made_of one with ARRAYS := (made_of one).ARRAYS.set! s.ARRAYS.size ⟨items, lettered two⟩ } = made_of two := by simp only [made_of, Memory.written, last_put]
  have one_there (bytes) : (made_of bytes).STRUCTS[text]? = _ := (kept_grown at_struct).trans at_struct
  have other_there (bytes) : (made_of bytes).STRUCTS[text']? = _ := (kept_grown at_struct').trans at_struct'
  have beyond := (Array.getElem?_eq_some_iff.mp at_array).1; have beyond' := (Array.getElem?_eq_some_iff.mp at_array').1
  have one_bytes (bytes) : (made_of bytes).ARRAYS[array]? = _ := (Array.getElem?_append_left beyond).trans at_array
  have other_bytes (bytes) : (made_of bytes).ARRAYS[array']? = _ := (Array.getElem?_append_left beyond').trans at_array'
  have coded (bytes) : Coded (made_of bytes).FUNCS m copied 5 0 8 (copying_code made slow' owned) := by rw [show (made_of bytes).FUNCS = functions from functions_are]; exact copying
  have ends : Within lower (made_of (List.replicate n.toNat 0), _) _ _ between last := ends
  have ends := looks_ends (code := .LOCAL_TEE 6 :: .DROP :: .LOCAL_GET 0 :: .CONST (.I64 0) :: (bytes_of made 0 ++ [.LOCAL_GET 6, .CONST (.I64 0)])) (stack := [.ref (.REF_STRUCT_ADDR s.STRUCTS.size)])
    (locals' := #[some (.ref (.REF_STRUCT_ADDR text)), some (.ref (.REF_STRUCT_ADDR text')), some (int64 size.toUInt64), some (int64 size'.toUInt64), some (int64 sum), some (number (.I32 n)), some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size))])
    (stack' := [int64 0, .ref (.REF_STRUCT_ADDR s.STRUCTS.size), int64 size.toUInt64, int64 0, .ref (.REF_STRUCT_ADDR text)]) (by looking [bytes_of, one_there]) ends
  have zeros : List.replicate n.toNat (0 : byte) = [] ++ (List.replicate a.toUTF8.size 0 ++ List.replicate b.toUTF8.size 0) := by rw [count_n, count, count', List.nil_append, List.replicate_append_replicate]
  have ends := copied_call (stack := []) (coded _) bytes (Nat.ne_of_gt beyond) (one_there _) (in_store _) ((in_array _).trans (by rw [zeros])) (one_bytes _) (by simp at few ⊢; omega) count (by simp) rfl inside
    (fun is => no_a (UInt32.toNat_inj.mp (count.trans is))) are ends
  rw [put] at ends
  have ends := looks_ends (code := .LOCAL_GET 1 :: .CONST (.I64 0) :: (bytes_of made 1 ++ .LOCAL_GET 6 :: bytes_of made 0)) (stack := [])
    (locals' := #[some (.ref (.REF_STRUCT_ADDR text)), some (.ref (.REF_STRUCT_ADDR text')), some (int64 size.toUInt64), some (int64 size'.toUInt64), some (int64 sum), some (number (.I32 n)), some (.ref (.REF_STRUCT_ADDR s.STRUCTS.size))])
    (stack' := [int64 size.toUInt64, .ref (.REF_STRUCT_ADDR s.STRUCTS.size), int64 size'.toUInt64, int64 0, .ref (.REF_STRUCT_ADDR text')]) (by looking [bytes_of, one_there, other_there]) ends
  have ends := copied_call (stack := []) (front := a.toUTF8.toList) (old := List.replicate b.toUTF8.size 0) (back := []) (coded _) bytes (Nat.ne_of_gt beyond') (other_there _) (in_store _) ((in_array _).trans (by simp)) (other_bytes _)
    (by rw [List.append_nil, List.length_append, Kernel.byte_size, List.length_replicate]; exact few) count' (by simp) (by rw [UInt32.toNat_toUInt64, count, Kernel.byte_size]) inside' (fun is => no_b (UInt32.toNat_inj.mp (count'.trans is))) are' ends
  rw [put, List.append_nil, ← joined_bytes] at ends
  have ends := straight_ends (code := [.LOCAL_GET 6]) (rest := []) (stack := []) (stack' := [.ref (.REF_STRUCT_ADDR s.STRUCTS.size)]) rfl ends
  obtain ⟨rfl, rfl⟩ := ends_done ends
  obtain ⟨quiet, is⟩ := written_quiet (t := a ++ b) ready spelling items_is place_is (by rw [count_n, count, count', ← Kernel.byte_size, ← Kernel.byte_size, ← Kernel.byte_size, joined_bytes, List.length_append])
  exact ⟨_, _, quiet, is, by simpa using (valued [.ref (.REF_STRUCT_ADDR s.STRUCTS.size)] one.symm (.inl rfl)).higher (Nat.le_of_lt less)⟩
rests_on joins
end Layout
end Language.Wasm
