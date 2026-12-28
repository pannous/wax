/- A text written in the program, made where it is read: its bytes come from a data segment into an array of their own, and a struct
   says which array, from where on and how many. -/
import records
import helpers
namespace Language.Wasm
open _root_.Wasm Language.Words
theorem _root_.Language.Kernel.byte_size (x : String) : x.toUTF8.toList.length = x.toUTF8.size := by rw [_root_.Wasm.ByteArray.toList_eq_data_toList]; exact Array.length_toList
theorem joined_bytes (a b : String) : (a ++ b).toUTF8.toList = a.toUTF8.toList ++ b.toUTF8.toList := by
  rw [_root_.Wasm.ByteArray.toList_eq_data_toList, _root_.Wasm.ByteArray.toList_eq_data_toList, _root_.Wasm.ByteArray.toList_eq_data_toList]
  simp [String.toUTF8]
variable [Hosted]
set_option linter.unusedSectionVars false

variable {functions : Array funcinst} {heap : Heap functions}

theorem bytes_read : ∀ {bytes : List byte} {words : List Nat}, (List.range bytes.length).mapM (fun k => inv_zbytes_ (.packtype .I8) ((bytes.drop k).take 1)) = some words → words = bytes.map (·.toNat) := by
  intro bytes words h
  have each : ∀ k ∈ List.range bytes.length, inv_zbytes_ (.packtype .I8) ((bytes.drop k).take 1) = some ((bytes[k]?.map (·.toNat)).getD 0) := by
    intro k member
    have inside := List.mem_range.mp member
    have one : (bytes.drop k).take 1 = [bytes[k]] := by rw [List.drop_eq_getElem_cons inside]; rfl
    rw [one, List.getElem?_eq_getElem inside]
    simp [inv_zbytes_, zsize, psize, inv_ibytes_]
  have all : (List.range bytes.length).mapM (fun k => inv_zbytes_ (.packtype .I8) ((bytes.drop k).take 1)) = some ((List.range bytes.length).map fun k => (bytes[k]?.map (·.toNat)).getD 0) := by
    generalize List.range bytes.length = places at each
    induction places with
    | nil => rfl
    | cons k places ih => simp [each k (by simp), ih fun k member => each k (by simp [member])]
  cases all.symm.trans h
  refine List.ext_getElem? fun k => ?_
  by_cases inside : k < bytes.length <;> simp [inside]

theorem letter (b : byte) : packfield_ (.packtype .I8) (number (.I32 (UInt32.ofNat b.toNat))) = some (.pack (.PACK .I8 (UInt64.ofNat b.toNat))) := by
  have small := b.toNat_lt
  have : b.toNat % 4294967296 % 256 = b.toNat := by omega
  simp [packfield_, wrap__, psize]

theorem letters_packed : ∀ {bytes : List byte} {packed}, (bytes.map fun b => number (.I32 (UInt32.ofNat b.toNat))).mapM (fun value => packfield_ (.packtype .I8) value) = some packed → packed.toArray = lettered bytes := by
  intro bytes
  induction bytes with
  | nil => intro _ h; cases h; rfl
  | cons b bytes ih =>
    intro packed h
    simp only [List.map_cons, List.mapM_cons, letter, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨more, rest, rfl⟩ := h
    have := ih rest
    exact congrArg (fun more => List.toArray (_ :: more)) (congrArg Array.toList this)

/-- An array of the bytes on the stack, as numbers. -/
theorem letters_fixed {s : store} {m : moduleinst} {stack : List val} {bytes : List byte} (typed : Bytes m x type) (count : n.toNat = bytes.length)
    (h : Within d (s, ⟨locals, m⟩) (pushed ((bytes.map fun b => number (.I32 (UInt32.ofNat b.toNat))).reverse ++ stack)) (.ARRAY_NEW_FIXED x n :: rest) after outcome) :
    Within d ({ s with ARRAYS := s.ARRAYS ++ #[⟨type, lettered bytes⟩] }, ⟨locals, m⟩) (pushed (.ref (.REF_ARRAY_ADDR s.ARRAYS.size) :: stack)) rest after outcome := by
  obtain ⟨in_module, item, expands, packs⟩ := typed
  obtain ⟨under, taken, next, given, shape, ⟨news, type', item', packed, type_is, expands', _, pack, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  cases type_is.symm.trans in_module
  cases expands.symm.trans expands'
  rw [pushed_append] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape (by simp [pushed, vals_to_instrs]; omega)
  have same := (List.map_inj_right fun _ _ => one_value).mp same
  rw [List.reverse_reverse] at same
  subst same
  rw [packs] at pack
  rw [letters_packed pack] at h
  exact one_more (v := .ref (.REF_ARRAY_ADDR _)) h
/-- The bytes of a data segment, all of them, are an array's. -/
theorem letters_ends {s : store} {m : moduleinst} {stack : List val} {bytes : List byte} (typed : Bytes m x type) (at_data : m.DATAS[y.toNat]? = some place) (there : s.DATAS[place]? = some ⟨data⟩)
    (is : data.toList = bytes) (count : n.toNat = bytes.length)
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 n) :: number (.I32 0) :: stack)) (.ARRAY_NEW_DATA x y :: rest) after outcome) :
    Within d ({ s with ARRAYS := s.ARRAYS ++ #[⟨type, lettered bytes⟩] }, ⟨locals, m⟩) (pushed (.ref (.REF_ARRAY_ADDR s.ARRAYS.size) :: stack)) rest after outcome := by
  obtain ⟨in_module, item, expands, packs⟩ := typed
  obtain ⟨under, taken, next, given, shape, ⟨i, n', type', item', data', width, rfl, rfl, type_is, expands', data_is, sized, rule⟩, h⟩ := follows.ends rfl rfl h
  cases type_is.symm.trans in_module
  cases expands.symm.trans expands'
  simp only [data_z, at_data, Option.bind_eq_bind, Option.bind_some, there, Option.some.injEq] at data_is
  cases data_is
  rw [packs] at sized rule
  cases sized
  rw [show number (.I32 n) :: number (.I32 0) :: stack = [number (.I32 n), number (.I32 0)] ++ stack from rfl, pushed_append] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  simp only [pushed, vals_to_instrs, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons, List.map_nil, List.cons.injEq, and_true] at same
  obtain ⟨one, two⟩ := same
  cases one; cases two
  have size : data.size = bytes.length := by rw [← is, _root_.Wasm.ByteArray.toList_eq_data_toList]; rfl
  rcases rule with ⟨no, _⟩ | ⟨_, no⟩ | ⟨kind, words, is_kind, read, rfl⟩
  · simp [psize, size, count] at no
  · cases no
  cases is_kind
  simp only [psize, show (0 : UInt32).toNat = 0 from rfl, Nat.zero_add, Nat.reduceDiv, Nat.mul_one, count, is] at read
  cases bytes_read read
  have values : (bytes.map (·.toNat)).map (fun word => instr.CONST (numval.ofBits .I32 (UInt64.ofNat (cunpacknum_ (.packtype .I8) word)))) = pushed (bytes.map fun b => number (.I32 (UInt32.ofNat b.toNat))).reverse := by
    simp only [pushed, vals_to_instrs, List.reverse_reverse, List.map_map]
    refine List.map_congr_left fun b _ => ?_
    have small := b.toNat_lt
    have same : iextend_ (size_ (lunpack (.packtype .I8))) (psize .I8) .U b.toNat = b.toNat := by simp [iextend_, psize]
    simp [numval.ofBits, cunpacknum_, extend__, val_to_instr, number, same]
  rw [values, List.append_assoc] at h
  have h := values_within pushed_values h
  rw [← pushed_append] at h
  exact letters_fixed ⟨in_module, item, expands, packs⟩ count h
theorem written_ends {s : Memory} {m : moduleinst} {stack : List val} {bytes : List byte} (arrays : Bytes m made.items items) (structs : Spelled m made.place place) (at_data : m.DATAS[y.toNat]? = some segment)
    (there : s.DATAS[segment]? = some ⟨data⟩) (is : data.toList = bytes) (count : size.toNat = bytes.length)
    (h : Within d (s, ⟨locals, m⟩) (pushed stack) (text_code made y size ++ rest) after outcome) :
    Within d (s.written items place size bytes, ⟨locals, m⟩) (pushed (.ref (.REF_STRUCT_ADDR s.STRUCTS.size) :: stack)) rest after outcome := by
  have h := straight_ends (code := [.CONST (.I32 0), .CONST (.I32 size)]) (locals := locals) (stack := stack) (rest := .ARRAY_NEW_DATA made.items y :: .CONST (.I32 0) :: .CONST (.I32 size) :: .CONST (.I32 0) :: .STRUCT_NEW made.place :: rest) rfl h
  have h := letters_ends (stack := stack) arrays at_data there is count h
  have h := straight_ends (code := [.CONST (.I32 0), .CONST (.I32 size), .CONST (.I32 0)]) (locals := locals) (stack := .ref (.REF_ARRAY_ADDR s.ARRAYS.size) :: stack) (rest := .STRUCT_NEW made.place :: rest) rfl h
  obtain ⟨in_module, fields, expands, four, plain⟩ := structs
  exact struct_ends (vs := [number (.I32 0), number (.I32 size), number (.I32 0), .ref (.REF_ARRAY_ADDR s.ARRAYS.size)]) in_module expands plain (by simp [four]) h
/-- A text made in the store changes nothing that is there. -/
theorem written_quiet {s : Memory} (ready : heap.ready s) (spelled : heap.spelling = some made) (items_is : heap.types made.items = some items) (place_is : heap.types made.place = some place) (size_is : size.toNat = t.toUTF8.size) :
    heap.Quiet s (s.written items place size t.toUTF8.toList) ∧ heap.text (s.written items place size t.toUTF8.toList) (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)) t := by
  obtain ⟨ready', holds, texts, is⟩ := heap.text_made spelled items_is place_is ready size_is
  exact ⟨{
    still := fun _ is => is.as rfl rfl
    later := ⟨ready', holds, texts, fun _ _ there _ => (kept_grown there).trans there, fun _ _ there => there⟩
    objects := rfl
    arrays := rfl
    kept := fun entry member => let ⟨_, _, _, there, _⟩ := heap.placed ready entry member; kept_grown there
    items := fun array member => let ⟨_, there⟩ := heap.arrays_there ready array member; Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp there).1
    globals := fun _ _ _ _ => rfl }, is⟩
/-- Nor does a part taken of a text. -/
theorem viewed_quiet {s : Memory} (ready : heap.ready s) (spelled : heap.spelling = some made) (typed : heap.types made.place = some type) (is : heap.text s (.ref (.REF_STRUCT_ADDR address)) t)
    (there : s.STRUCTS[address]? = some ⟨type, text_fields array start size shares⟩) (cut : t = front ++ part ++ rest) (skips : skipped.toNat = front.toUTF8.size) (counts : count.toNat = part.toUTF8.size) :
    heap.Quiet s (s.viewed address type array start size shares skipped count) ∧ heap.text (s.viewed address type array start size shares skipped count) (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)) part := by
  obtain ⟨ready', holds, texts, is'⟩ := heap.text_viewed spelled typed ready is there cut skips counts
  generalize is_after : s.viewed address type array start size shares skipped count = after at ready' holds texts is' ⊢
  have old {place : structaddr} {kept : structinst} (other : address ≠ place) (there : s.STRUCTS[place]? = some kept) : after.STRUCTS[place]? = some kept := by
    subst is_after
    have still : (s.STRUCTS.set! address ⟨type, text_fields array start size (shares + 1)⟩)[place]? = some kept := by rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne other]; exact there
    exact (Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp still).1).trans still
  exact ⟨{
    still := fun _ is => by subst is_after; exact is.as rfl rfl
    later := ⟨ready', holds, texts, fun place kept at_ ⟨other, member, same⟩ => old (by rintro rfl; cases there.symm.trans at_; exact heap.text_free spelled typed member same) at_, fun _ _ there => by subst is_after; exact there⟩
    objects := by subst is_after; rfl
    arrays := by subst is_after; rfl
    kept := fun entry member => let ⟨_, _, _, at_, _⟩ := heap.placed ready entry member; (old (heap.text_apart ready is entry member).symm at_).trans at_.symm
    items := fun _ _ => by subst is_after; rfl
    globals := fun _ _ _ _ => by subst is_after; rfl }, is'⟩
/-- A byte of an array, as a number, its first bit read as a sign or not. -/
theorem byte_signed {s : store} {m : moduleinst} {stack : List val} {held : arrayinst} {sign : sx} (there : s.ARRAYS[address]? = some held) (is : held.FIELDS[i.toNat]? = some (.pack (.PACK .I8 (UInt64.ofNat b.toNat))))
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 i) :: .ref (.REF_ARRAY_ADDR address) :: stack)) (.ARRAY_GET (some sign) x :: rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed (number (.I32 (UInt32.ofNat (extend__ 8 32 sign (b : byte).toNat))) :: stack)) rest after outcome := by
  obtain ⟨under, taken, next, given, shape, ⟨i', rfl, ⟨rfl, _⟩ | ⟨address', kept, rfl, there', ⟨past, rfl⟩ | ⟨type, field, value, is', gives, rfl⟩⟩⟩, h⟩ := follows.ends rfl rfl h
  · rw [pushed_cons, pushed_cons] at shape
    cases (last_two shape).2.1
  · rw [pushed_cons, pushed_cons] at shape
    obtain ⟨rfl, one, two⟩ := last_two shape
    cases one; cases two
    cases there.symm.trans there'
    have := (Array.getElem?_eq_some_iff.mp is).1
    omega
  · rw [pushed_cons, pushed_cons] at shape
    obtain ⟨rfl, one, two⟩ := last_two shape
    cases one; cases two
    cases there.symm.trans there'
    cases is.symm.trans is'
    have small := b.toNat_lt
    have : b.toNat % 18446744073709551616 = b.toNat := by omega
    cases type with
    | valtype => simp [unpackfield_] at gives
    | packtype kind =>
      simp only [unpackfield_] at gives
      split at gives <;> cases gives
      next same =>
      subst same
      simp only [psize, UInt64.toNat_ofNat', Nat.reducePow, this] at h
      exact one_more (v := number (.I32 _)) h
theorem byte_ends {s : store} {m : moduleinst} {stack : List val} {held : arrayinst} (there : s.ARRAYS[address]? = some held) (is : held.FIELDS[i.toNat]? = some (.pack (.PACK .I8 (UInt64.ofNat b.toNat))))
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 i) :: .ref (.REF_ARRAY_ADDR address) :: stack)) (.ARRAY_GET (some .U) x :: rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed (number (.I32 (UInt32.ofNat (b : byte).toNat)) :: stack)) rest after outcome := by
  have low := b.toNat_lt
  have same : extend__ 8 32 .U b.toNat = b.toNat := Nat.mod_eq_of_lt low
  have h := byte_signed there is h
  rwa [same] at h
end Language.Wasm
