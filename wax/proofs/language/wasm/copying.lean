/- Bytes moved from one text to another that is being made: the array instructions on arrays of bytes, and the program's function that calls them,
   `bytes_copied` of wax/types/text_writes.wax. -/
import texts
import rows
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false

/-- A byte as an array of bytes holds it. -/
abbrev letter_field (b : byte) : fieldval := .pack (.PACK .I8 (UInt64.ofNat b.toNat))
theorem lettered_size (bytes : List byte) : (lettered bytes).size = bytes.length := by simp [lettered]
theorem lettered_at (bytes : List byte) (i : Nat) : (lettered bytes)[i]? = bytes[i]?.map letter_field := by simp only [lettered, List.getElem?_toArray, List.getElem?_map]
/-- One byte of them written. -/
theorem lettered_put (front back : List byte) (old b : byte) : (lettered (front ++ old :: back)).set! front.length (letter_field b) = lettered (front ++ b :: back) := by
  refine Array.ext_getElem? fun k => ?_
  by_cases here : front.length = k
  · subst here
    rw [set_there (by rw [lettered_size]; simp), lettered_at]; simp
  · rw [set_else here, lettered_at, lettered_at]
    rcases Nat.lt_or_ge k front.length with low | high
    · rw [List.getElem?_append_left low, List.getElem?_append_left low]
    · obtain ⟨n, rfl⟩ : ∃ n, k = front.length + 1 + n := ⟨k - front.length - 1, by omega⟩
      rw [List.getElem?_append_right high, List.getElem?_append_right high, show front.length + 1 + n - front.length = n + 1 by omega]; rfl

/-- An array of so many bytes, each 0. -/
theorem letters_fresh {s : store} {m : moduleinst} {stack : List val} (typed : Bytes m x type)
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 n) :: stack)) (.ARRAY_NEW_DEFAULT x :: rest) after outcome) :
    Within d ({ s with ARRAYS := s.ARRAYS ++ #[⟨type, lettered (List.replicate n.toNat 0)⟩] }, ⟨locals, m⟩) (pushed (.ref (.REF_ARRAY_ADDR s.ARRAYS.size) :: stack)) rest after outcome := by
  have ⟨in_module, item, expands, packs⟩ := typed
  obtain ⟨under, taken, next, given, shape, ⟨n', type', item', value, rfl, rfl, type_is, expands', is, rfl⟩, h⟩ := follows.ends rfl rfl h
  cases type_is.symm.trans in_module
  cases expands.symm.trans expands'
  rw [packs] at is
  have is : number (.I32 0) = value := Option.some.inj is
  subst is
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  have vs : List.replicate n.toNat (val_to_instr (number (.I32 0))) = pushed ((List.replicate n.toNat (0 : byte)).map fun b => number (.I32 (UInt32.ofNat b.toNat))).reverse := by simp [pushed, vals_to_instrs]
  rw [vs, List.append_assoc] at h
  have h := values_within pushed_values h
  rw [← pushed_append] at h
  exact letters_fixed typed (by simp) h

/-- A byte's number is stored as the byte, whether it was read with a sign or not. -/
theorem letter_signed (b : byte) : packfield_ (.packtype .I8) (number (.I32 (UInt32.ofNat (extend__ 8 32 .S b.toNat)))) = some (letter_field b) := by
  have low := b.toNat_lt
  have same : (UInt32.ofNat (extend__ 8 32 .S b.toNat)).toNat % 256 = b.toNat := by
    simp only [extend__, iextend_, signed_, inv_signed_, Nat.reducePow, Nat.reduceSub, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show b.toNat < 256 from low)]
    split <;> split <;> omega
  simp only [packfield_, wrap__, psize, Nat.reducePow, same]
/-- A byte written in its place. -/
theorem letter_ends {s : store} {m : moduleinst} {stack : List val} {front back : List byte} {old b : byte} (typed : Bytes m x type) (is : packfield_ (.packtype .I8) v = some (letter_field b)) (there : s.ARRAYS[address]? = some ⟨type, lettered (front ++ old :: back)⟩) (place : i.toNat = front.length)
    (h : Within d (s, ⟨locals, m⟩) (pushed (v :: number (.I32 i) :: .ref (.REF_ARRAY_ADDR address) :: stack)) (.ARRAY_SET x :: rest) after outcome) :
    Within d ({ s with ARRAYS := s.ARRAYS.set! address ⟨type, lettered (front ++ b :: back)⟩ }, ⟨locals, m⟩) (pushed stack) rest after outcome := by
  obtain ⟨at_type, item, expands, packs⟩ := typed
  obtain ⟨under, taken, next, given, shape, ⟨i', value, rule⟩, h⟩ := follows.ends rfl rfl h
  rw [show v :: number (.I32 i) :: .ref (.REF_ARRAY_ADDR address) :: stack = [v, number (.I32 i), .ref (.REF_ARRAY_ADDR address)] ++ stack from rfl, pushed_append] at shape
  rcases rule with ⟨rfl, _⟩ | ⟨address', kept', rfl, there', rule⟩
  · have := (List.append_inj' shape rfl).2; simp [pushed, vals_to_instrs, val_to_instr, ref_to_instr] at this
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  simp only [pushed, vals_to_instrs, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil, List.cons_append, List.cons.injEq, and_true] at same
  obtain ⟨one, two, three⟩ := same
  cases one; cases two; cases one_value three
  simp only [arrayinst_z] at there'
  cases there.symm.trans there'
  rcases rule with ⟨short, _⟩ | ⟨type', item', packed, type_is, expands', _, pack, wrote, rfl⟩
  · rw [lettered_size, place] at short; simp at short; omega
  cases type_is.symm.trans at_type
  cases expands.symm.trans expands'
  rw [packs, is] at pack; cases pack
  simp only [with_array, there, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, place, lettered_put] at wrote
  subst wrote
  exact h

/-- One step of a copy: nothing for no bytes, else one is moved and the others are copied, from the side that overwrites nothing still to be read. -/
theorem letters_steps {s : store} {m : moduleinst} {stack : List val} {source target : arrayinst} (typed : Bytes m x type) (at_a : s.ARRAYS[a]? = some target) (at_b : s.ARRAYS[b]? = some source)
    (room : i.toNat + n.toNat ≤ target.FIELDS.size) (room' : j.toNat + n.toNat ≤ source.FIELDS.size)
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 n) :: number (.I32 j) :: .ref (.REF_ARRAY_ADDR b) :: number (.I32 i) :: .ref (.REF_ARRAY_ADDR a) :: stack)) (.ARRAY_COPY x x :: rest) after outcome) :
    (n = 0 ∧ Within d (s, ⟨locals, m⟩) (pushed stack) rest after outcome) ∨ n ≠ 0 ∧
      ((Within d (s, ⟨locals, m⟩) (pushed (number (.I32 j) :: .ref (.REF_ARRAY_ADDR b) :: number (.I32 i) :: .ref (.REF_ARRAY_ADDR a) :: stack)) (.ARRAY_GET (some .S) x :: .ARRAY_SET x ::
        ([.REF_ARRAY_ADDR a, .CONST (.I32 (i + 1)), .REF_ARRAY_ADDR b, .CONST (.I32 (j + 1)), .CONST (.I32 (n - 1))] ++ .ARRAY_COPY x x :: rest)) after outcome) ∨
      Within d (s, ⟨locals, m⟩) (pushed (number (.I32 (j + n - 1)) :: .ref (.REF_ARRAY_ADDR b) :: number (.I32 (i + n - 1)) :: .ref (.REF_ARRAY_ADDR a) :: stack)) (.ARRAY_GET (some .S) x :: .ARRAY_SET x ::
        ([.REF_ARRAY_ADDR a, .CONST (.I32 i), .REF_ARRAY_ADDR b, .CONST (.I32 j), .CONST (.I32 (n - 1))] ++ .ARRAY_COPY x x :: rest)) after outcome) := by
  obtain ⟨at_type, item, expands, packs⟩ := typed
  obtain ⟨under, taken, next, given, shape, ⟨one, other, i', j', n', rfl, rfl, rule⟩, h⟩ := follows.ends rfl rfl h
  rw [show ∀ a b c d e : val, a :: b :: c :: d :: e :: stack = [a, b, c, d, e] ++ stack from fun _ _ _ _ _ => rfl, pushed_append] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  simp only [pushed, vals_to_instrs, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil, List.cons_append, List.cons.injEq, and_true] at same
  obtain ⟨rfl, one, rfl, two, three⟩ := same
  cases one; cases two; cases three
  rcases rule with ⟨_, bad | bad | ⟨address, kept, same, there, short⟩ | ⟨address, kept, same, there, short⟩⟩ | ⟨a', b', one, two, more⟩
  · cases bad
  · cases bad
  · cases same; cases at_a.symm.trans there; omega
  · cases same; cases at_b.symm.trans there; omega
  · cases one; cases two
    rcases more with ⟨rfl, rfl⟩ | ⟨some_, type', item', type_is, expands', more⟩
    · exact .inl ⟨rfl, by simpa using h⟩
    cases type_is.symm.trans at_type
    cases expands.symm.trans expands'
    refine .inr ⟨some_, ?_⟩
    rcases more with ⟨_, rfl⟩ | ⟨_, rfl⟩
    all_goals rw [packs, show sx_of_zt (.packtype .I8) = some .S from rfl] at h
    · exact .inl (one_more (v := number (.I32 j)) (one_more (v := .ref (.REF_ARRAY_ADDR b)) (one_more (v := number (.I32 i)) (one_more (v := .ref (.REF_ARRAY_ADDR a)) h))))
    · exact .inr (one_more (v := number (.I32 (j + n - 1))) (one_more (v := .ref (.REF_ARRAY_ADDR b)) (one_more (v := number (.I32 (i + n - 1))) (one_more (v := .ref (.REF_ARRAY_ADDR a)) h))))

/-- Bytes copied from one array to another take the place of as many there. -/
theorem letters_copied {m : moduleinst} {stack : List val} {source : arrayinst} (typed : Bytes m x type) (apart : a ≠ b) :
    ∀ (count : Nat) {s : store} {bytes old front back : List byte} {i j n : u32}, bytes.length = count → old.length = count → n.toNat = count → i.toNat = front.length →
      s.ARRAYS[a]? = some ⟨type, lettered (front ++ (old ++ back))⟩ → s.ARRAYS[b]? = some source → (front ++ (old ++ back)).length < 2 ^ 32 → j.toNat + n.toNat ≤ 2 ^ 32 → j.toNat + n.toNat ≤ source.FIELDS.size →
      (∀ k b, bytes[k]? = some b → source.FIELDS[j.toNat + k]? = some (letter_field b)) →
      Within d (s, ⟨locals, m⟩) (pushed (number (.I32 n) :: number (.I32 j) :: .ref (.REF_ARRAY_ADDR b) :: number (.I32 i) :: .ref (.REF_ARRAY_ADDR a) :: stack)) (.ARRAY_COPY x x :: rest) after outcome →
        Within d ({ s with ARRAYS := s.ARRAYS.set! a ⟨type, lettered (front ++ (bytes ++ back))⟩ }, ⟨locals, m⟩) (pushed stack) rest after outcome := by
  intro count
  have unit : (1 : UInt32).toNat = 1 := rfl
  induction count with
  | zero =>
    intro s bytes old front back i j n b_size o_size n_is i_is at_a at_b few low room are h
    cases List.length_eq_zero_iff.mp b_size; cases List.length_eq_zero_iff.mp o_size
    rcases letters_steps typed at_a at_b (by rw [lettered_size]; simp; omega) room h with ⟨_, h⟩ | ⟨some_, _⟩
    · have same : s.ARRAYS.set! a ⟨type, lettered (front ++ ([] ++ back))⟩ = s.ARRAYS := by
        refine Array.ext_getElem? fun k => ?_
        by_cases here : a = k
        · subst here; rw [set_there (Array.getElem?_eq_some_iff.mp at_a).1]; exact at_a.symm
        · exact set_else here
      rw [same]; exact h
    · exact absurd (UInt32.toNat_inj.mp n_is) some_
  | succ count ih =>
    intro s bytes old front back i j n b_size o_size n_is i_is at_a at_b few low room are h
    have in_a := (Array.getElem?_eq_some_iff.mp at_a).1
    have next_n : (n - 1).toNat = count := by rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; omega)]; omega
    have sizes : front.length + (count + 1) + back.length < 2 ^ 32 := by simpa [o_size, Nat.add_assoc] using few
    rcases letters_steps typed at_a at_b (by rw [lettered_size]; simp; omega) room h with ⟨none, _⟩ | ⟨_, h | h⟩
    · subst none; cases n_is
    · obtain ⟨u, bytes, rfl⟩ := List.exists_cons_of_length_eq_add_one b_size
      obtain ⟨o, old, rfl⟩ := List.exists_cons_of_length_eq_add_one o_size
      simp only [List.length_cons, Nat.add_right_cancel_iff] at b_size o_size
      have h := byte_signed at_b (are 0 u rfl) h
      have h := letter_ends typed (letter_signed u) (by simpa using at_a) i_is h
      have h := one_more (v := number (.I32 (n - 1))) (one_more (v := number (.I32 (j + 1))) (one_more (v := .ref (.REF_ARRAY_ADDR b)) (one_more (v := number (.I32 (i + 1))) (one_more (v := .ref (.REF_ARRAY_ADDR a)) h))))
      have next_i : (i + 1).toNat = i.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      have next_j : count ≠ 0 → (j + 1).toNat = j.toNat + 1 := fun _ => by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      have small_j : (j + 1).toNat ≤ j.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_le _ _
      have h := ih (front := front ++ [u]) (bytes := bytes) (old := old) (back := back) b_size o_size next_n (by simp; omega) (by simp only [List.append_assoc, List.singleton_append]; exact set_there in_a) (by rw [set_else apart]; exact at_b)
        (by simp; omega) (by omega) (by omega) (fun k v is => by
          have inside := (List.getElem?_eq_some_iff.mp is).1
          rw [next_j (by omega), show j.toNat + 1 + k = j.toNat + (k + 1) by omega]; exact are (k + 1) v is) h
      simpa [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds] using h
    · obtain ⟨bytes, u, rfl⟩ : ∃ most last, bytes = most ++ [last] := ⟨_, _, (List.dropLast_concat_getLast (by rintro rfl; cases b_size)).symm⟩
      obtain ⟨old, o, rfl⟩ : ∃ most last, old = most ++ [last] := ⟨_, _, (List.dropLast_concat_getLast (by rintro rfl; cases o_size)).symm⟩
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at b_size o_size
      have last_i : (i + n - 1).toNat = i.toNat + count := by
        rw [UInt32.toNat_sub, UInt32.toNat_add]; omega
      have last_j : (j + n - 1).toNat = j.toNat + count := by
        rw [UInt32.toNat_sub, UInt32.toNat_add]; omega
      have h := byte_signed (b := u) at_b (by rw [last_j, ← b_size]; exact are _ _ (by simp)) h
      have h := letter_ends (front := front ++ old) (back := back) typed (letter_signed u) (by simpa using at_a) (by simp; omega) h
      have h := one_more (v := number (.I32 (n - 1))) (one_more (v := number (.I32 j)) (one_more (v := .ref (.REF_ARRAY_ADDR b)) (one_more (v := number (.I32 i)) (one_more (v := .ref (.REF_ARRAY_ADDR a)) h))))
      have h := ih (front := front) (bytes := bytes) (old := old) (back := u :: back) b_size o_size next_n i_is (by rw [← List.append_assoc]; exact set_there in_a) (by rw [set_else apart]; exact at_b)
        (by simp; omega) (by omega) (by omega) (fun k v is => are k v (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp is).1]; exact is)) h
      simpa [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds] using h
rests_on letters_copied

theorem small_word {w : u64} (low : w.toNat < 2 ^ 62) : Small w.toBitVec.toInt := by
  have : w.toBitVec.toInt = w.toNat := by rw [BitVec.toInt_eq_toNat_of_lt (by have : w.toBitVec.toNat = w.toNat := rfl; omega)]; rfl
  rw [this]; exact ⟨by omega, by omega⟩
/-- A sum or a difference of small words that is small never calls the runtime. -/
theorem low_row {s : store} {m : moduleinst} {locals : Locals} {stack : List val} {row : Row} {operation : ibinop} {u v w : u64} (machine : row.machine = .BINOP (.inn .I64) (.int operation)) (computes : binopTyped (.inn .I64) (.int operation) (.I64 u) (.I64 v) = [.I64 w])
    (tests : row.test l r o = operands_test l r ++ (result_test o ++ [or_test])) (one : Small u.toBitVec.toInt) (two : Small v.toBitVec.toInt) (three : Small w.toBitVec.toInt)
    (size : l.toNat < locals.size ∧ r.toNat < locals.size ∧ o.toNat < locals.size) (apart : l ≠ r ∧ l ≠ o ∧ r ≠ o)
    (h : Within d (s, ⟨locals, m⟩) (pushed (int64 v :: int64 u :: stack)) (row_code row l r o slow ++ rest) after outcome) :
    Within d (s, ⟨((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))).set! o.toNat (some (int64 w)), m⟩) (pushed (int64 w :: stack)) rest after outcome := by
  obtain ⟨lsize, rsize, osize⟩ := size
  obtain ⟨lr, lo, ro⟩ := apart
  have lsize' : l.toNat < (locals.set! r.toNat (some (int64 v))).size := by rw [size_set]; exact lsize
  have osize' : o.toNat < ((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))).size := by rw [size_set, size_set]; exact osize
  have at_l : At ((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))) l (int64 u) := at_same lsize'
  have at_r : At ((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))) r (int64 v) := at_other (Ne.symm lr) (at_same rsize)
  have at_l' := at_other (other := some (int64 w)) lo at_l
  have at_r' := at_other (other := some (int64 w)) ro at_r
  have at_o := at_same (value := int64 w) osize'
  have quiet : WasmIntOps.ior (N := 32) (operands_word u v) (result_word w) = 0 := (either_fails _ _).mpr ⟨operands_pass.mpr ⟨one, two⟩, result_passes.mpr three⟩
  have runs : straight locals (int64 v :: int64 u :: stack) ([.LOCAL_SET r, .LOCAL_SET l, .LOCAL_GET l, .LOCAL_GET r, row.machine, .LOCAL_SET o] ++ row.test l r o) =
      some (((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))).set! o.toNat (some (int64 w)), number (.I32 0) :: stack) := by
    simp only [List.cons_append, List.nil_append]
    rw [straight_set rsize, straight_set lsize', straight_get at_l, straight_get at_r, machine, straight]
    simp only [computes]
    rw [straight_set osize', tests, straight_operands at_l' at_r', straight_result at_o, ← quiet]; rfl
  rw [row_code, List.append_assoc] at h
  obtain ⟨_, _, _, body, leaves, h⟩ := choice_ends (straight_ends runs h)
  have body := straight_ends (code := [.LOCAL_GET o]) (rest := []) (stack := []) (stack' := [int64 w]) (by rw [straight_get at_o]; rfl) (by simpa using body)
  obtain ⟨rfl, rfl⟩ := ends_done body
  cases leaves
  exact one_more (v := int64 w) h

/-- The program's function that copies bytes from one text to another: from where to where in the first, at which place in the other. A text whose bytes
    another one shares would first get its own. -/
def copying_code (made : Listing) (slow owned : funcidx) : List instr :=
  [.LOCAL_GET 3, .LOCAL_GET 4, narrow, .LOCAL_GET 0, .LOCAL_GET 1, narrow, .LOCAL_GET 2, .LOCAL_GET 1] ++ (row_code .difference 5 6 7 slow ++
    ([narrow, .LOCAL_SET 12, .LOCAL_SET 11, .LOCAL_SET 10, .LOCAL_SET 9, .LOCAL_SET 8, .LOCAL_GET 8, .STRUCT_GET none made.place 3] ++ .IF (._RESULT none) [.LOCAL_GET 8, .CALL owned] [] ::
      ([.LOCAL_GET 8, .STRUCT_GET none made.place 0, .LOCAL_GET 8, .STRUCT_GET none made.place 1, .LOCAL_GET 9, .BINOP (.inn .I32) (.int .ADD), .LOCAL_GET 10, .STRUCT_GET none made.place 0, .LOCAL_GET 10, .STRUCT_GET none made.place 1,
        .LOCAL_GET 11, .BINOP (.inn .I32) (.int .ADD), .LOCAL_GET 12] ++ [.ARRAY_COPY made.items made.items])))

/-- The words of a text's struct. -/
abbrev spelled (array : arrayaddr) (start size more : u32) : Array fieldval := #[.val (.ref (.REF_ARRAY_ADDR array)), .val (number (.I32 start)), .val (number (.I32 size)), .val (number (.I32 more))]

theorem copying_ends {made : Listing} {s : store} {m : moduleinst} {bytes old front back : List byte} {source : arrayinst} {from_ to_ at_ : u64} (typed : Bytes m made.items type) (apart : target ≠ array)
    (one : s.STRUCTS[text]? = some ⟨kind, #[.val (.ref (.REF_ARRAY_ADDR array)), .val (number (.I32 start)), size, more]⟩) (two : s.STRUCTS[new]? = some ⟨kind', spelled target 0 size' 0⟩)
    (at_target : s.ARRAYS[target]? = some ⟨type, lettered (front ++ (old ++ back))⟩) (at_source : s.ARRAYS[array]? = some source) (few : (front ++ (old ++ back)).length < 2 ^ 32)
    (order : from_.toNat ≤ to_.toNat) (count : bytes.length = to_.toNat - from_.toNat) (count' : old.length = to_.toNat - from_.toNat) (place : at_.toNat = front.length) (low : to_.toNat < 2 ^ 32) (inside : start.toNat + to_.toNat ≤ 2 ^ 32)
    (some_ : from_.toNat < to_.toNat) (are : ∀ k b, bytes[k]? = some b → source.FIELDS[start.toNat + from_.toNat + k]? = some (letter_field b))
    (h : Within d (s, ⟨#[some (.ref (.REF_STRUCT_ADDR text)), some (int64 from_), some (int64 to_), some (.ref (.REF_STRUCT_ADDR new)), some (int64 at_), a, b, c, e, f, g, i, j], m⟩) [] (copying_code made slow owned) after outcome) :
    ∃ locals, after = ({ s with ARRAYS := s.ARRAYS.set! target ⟨type, lettered (front ++ (bytes ++ back))⟩ }, ⟨locals, m⟩) ∧ outcome = .values [] := by
  obtain ⟨word, computes, less⟩ : ∃ word, binopTyped (.inn .I64) (.int .SUB) (.I64 to_) (.I64 from_) = [.I64 word] ∧ word.toNat = to_.toNat - from_.toNat :=
    ⟨to_ - from_, rfl, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr order)⟩
  have h := looks_ends (code := [.LOCAL_GET 3, .LOCAL_GET 4, narrow, .LOCAL_GET 0, .LOCAL_GET 1, narrow, .LOCAL_GET 2, .LOCAL_GET 1]) (stack := []) (locals' := #[some (.ref (.REF_STRUCT_ADDR text)), some (int64 from_), some (int64 to_), some (.ref (.REF_STRUCT_ADDR new)), some (int64 at_), a, b, c, e, f, g, i, j])
    (stack' := [int64 from_, int64 to_, number (.I32 from_.toUInt32), .ref (.REF_STRUCT_ADDR text), number (.I32 at_.toUInt32), .ref (.REF_STRUCT_ADDR new)]) (by looking []) h
  have h := low_row rfl computes rfl (small_word (by omega)) (small_word (by omega)) (small_word (by omega)) (by simp) (by decide) h
  have h := looks_ends (code := [narrow, .LOCAL_SET 12, .LOCAL_SET 11, .LOCAL_SET 10, .LOCAL_SET 9, .LOCAL_SET 8, .LOCAL_GET 8, .STRUCT_GET none made.place 3]) (stack' := [number (.I32 0)])
    (locals' := #[some (.ref (.REF_STRUCT_ADDR text)), some (int64 from_), some (int64 to_), some (.ref (.REF_STRUCT_ADDR new)), some (int64 at_), some (int64 to_), some (int64 from_), some (int64 word),
      some (.ref (.REF_STRUCT_ADDR new)), some (number (.I32 at_.toUInt32)), some (.ref (.REF_STRUCT_ADDR text)), some (number (.I32 from_.toUInt32)), some (number (.I32 word.toUInt32))]) (by looking [two]) h
  obtain ⟨_, _, _, skipped, leaves, h⟩ := choice_ends (stack := []) h
  obtain ⟨rfl, rfl⟩ := ends_done (by simpa using skipped)
  cases leaves
  have h := looks_ends (stack := []) (stack' := [number (.I32 word.toUInt32), number (.I32 (start + from_.toUInt32)), .ref (.REF_ARRAY_ADDR array), number (.I32 (0 + at_.toUInt32)), .ref (.REF_ARRAY_ADDR target)])
    (locals' := #[some (.ref (.REF_STRUCT_ADDR text)), some (int64 from_), some (int64 to_), some (.ref (.REF_STRUCT_ADDR new)), some (int64 at_), some (int64 to_), some (int64 from_), some (int64 word),
      some (.ref (.REF_STRUCT_ADDR new)), some (number (.I32 at_.toUInt32)), some (.ref (.REF_STRUCT_ADDR text)), some (number (.I32 from_.toUInt32)), some (number (.I32 word.toUInt32))])
    (code := [.LOCAL_GET 8, .STRUCT_GET none made.place 0, .LOCAL_GET 8, .STRUCT_GET none made.place 1, .LOCAL_GET 9, .BINOP (.inn .I32) (.int .ADD), .LOCAL_GET 10, .STRUCT_GET none made.place 0, .LOCAL_GET 10, .STRUCT_GET none made.place 1,
        .LOCAL_GET 11, .BINOP (.inn .I32) (.int .ADD), .LOCAL_GET 12]) (by looking [one, two]) h
  have cut (w : u64) (low : w.toNat < 2 ^ 32) : w.toUInt32.toNat = w.toNat := by rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt low
  have at_from : (start + from_.toUInt32).toNat = start.toNat + from_.toNat := by rw [UInt32.toNat_add, cut _ (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have sized : word.toUInt32.toNat = to_.toNat - from_.toNat := by rw [cut _ (by omega), less]
  have h := letters_copied (bytes := bytes) (rest := []) (stack := []) typed apart _ count count' sized (by rw [UInt32.zero_add, cut _ (by simp at few; omega)]; exact place) at_target at_source few (by omega)
    (by
      obtain ⟨last, is⟩ : ∃ last, bytes[bytes.length - 1]? = some last := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have := (Array.getElem?_eq_some_iff.mp (are _ _ is)).1
      omega) (fun k b is => by rw [at_from]; exact are k b is) h
  obtain ⟨rfl, rfl⟩ := ends_done h
  exact ⟨_, rfl, rfl⟩
rests_on copying_ends
end Language.Wasm
