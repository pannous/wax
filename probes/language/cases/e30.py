import re
def sub(p,a,b,n=1):
    s=open(p).read(); assert s.count(a)>=1,(p,a[:60]); open(p,'w').write(s.replace(a,b,n))
# meaning
sub('forms.lean','''  | "i32.eqz", [.truth a] => .value (.truth (!a))
''','''  | "i32.eqz", [.truth a] => .value (.truth (!a))
  | "array.len", [.text a] => .value (.int a.toUTF8.size)
  | "array.get_u", [.text a, .int place] => if place < 0 then .stuck pastText else (a.toUTF8.toList[place.toNat]?.map fun byte => .value (.int byte.toNat)).getD (.stuck pastText)
''')
sub('forms.lean','''/-- What the operations the slice uses compute;''','''/-- Reading a byte at a place outside of its text means nothing: no code asks whether the place is one of the text's. -/
def pastText : String := "a byte past a text's end"
/-- What the operations the slice uses compute;''')
sub('forms.lean','''  | "list_add", .object address :: _ | "list_set", .object address :: _ => (state.items address).any (leastUnsaidLength ≤ ·.length)
''','''  | "list_add", .object address :: _ | "list_set", .object address :: _ => (state.items address).any (leastUnsaidLength ≤ ·.length)
  | "array.get_u", [.text a, .int place] => place < 0 ∨ a.toUTF8.size ≤ place.toNat
''')
sub('forms.lean','''/-- Whether an operation needs more room than a machine is said to have. -/''','''/-- Whether an operation needs more room than a machine is said to have, or reads where nothing is said to stand. -/''')
# the assumption on texts
sub('calls.lean','''  /-- What the program does with its own disturbs nothing else. -/''','''  /-- A text is such a struct, its bytes in the array from its start on. -/
  text_there : spelling = some made → ready s → text s v t → ∃ address type array start size more held, v = .ref (.REF_STRUCT_ADDR address) ∧
    s.STRUCTS[address]? = some ⟨type, #[.val (.ref (.REF_ARRAY_ADDR array)), .val (number (.I32 start)), .val (number (.I32 size)), more]⟩ ∧ size.toNat = t.toUTF8.size ∧ start.toNat + size.toNat ≤ 2 ^ 32 ∧
    s.ARRAYS[array]? = some held ∧ ∀ (i : Nat) (b : byte), t.toUTF8.toList[i]? = some b → held.FIELDS[start.toNat + i]? = some (.pack (.PACK .I8 (UInt64.ofNat b.toNat)))
  /-- What the program does with its own disturbs nothing else. -/''')
# narrow beside widen
s=open('helpers.lean').read()
i=s.index('abbrev narrow'); j=s.index('theorem below_unsigned '); part=s[i:j]
open('helpers.lean','w').write(s[:i]+s[j:])
sub('arrays.lean','theorem kind32 ',part+'theorem kind32 ')
# code
sub('compiled.lean','''/-- The locals of the variables a function's value keeps''','''/-- A text's byte at a place, both held in locals of their own while it is read. -/
def letter_code (made : Listing) (t i : localidx) : List instr :=
  [narrow, .LOCAL_SET i, .LOCAL_SET t, .LOCAL_GET t, .STRUCT_GET none made.place 0, .LOCAL_GET t, .STRUCT_GET none made.place 1, .LOCAL_GET i, .BINOP (.inn .I32) (.int .ADD), .ARRAY_GET (some .U) made.items, widen]

/-- The locals of the variables a function's value keeps''')
sub('compiled.lean','''  /-- a value that may be missing: missing''','''  /-- how many bytes a text has, and one of them -/
  | letters : Compiled m size gives false labels slots [subject] [.text] code after → m.spelling = some made →
      Compiled m size gives last labels slots [.prim "array.len" [subject]] [.small 32] (code ++ [.STRUCT_GET none made.place 2, widen]) after
  | letter : Compiled m size gives false labels slots forms [.text, .int] code after → m.spelling = some made → after.unused t → after.unused i → t.toNat < size ∧ i.toNat < size → t ≠ i →
      Compiled m size gives last labels slots [.prim "array.get_u" forms] [.small 8] (code ++ letter_code made t i) after
  /-- a value that may be missing: missing''')
# checker
sub('checks.lean','''    | [.prim "list_count" [subject]], code => match self''','''    | [.prim "array.len" [subject]], code => match self false labels slots [subject] code, m.spelling with
      | some ([.text], after, .STRUCT_GET none place 2 :: .CVTOP (.inn .I64) (.inn .I32) (.EXTEND .U) :: rest), some made => if place = made.place then some ([.small 32], after, rest) else none
      | _, _ => none
    | [.prim "array.get_u" forms], code => match self false labels slots forms code, m.spelling with
      | some ([.text, held], after, a :: .LOCAL_SET i :: .LOCAL_SET t :: rest), some made =>
        if held.plain = .int ∧ after.unused t ∧ after.unused i ∧ (t.toNat < size ∧ i.toNat < size) ∧ t ≠ i then
          (after_code (letter_code made t i) (a :: .LOCAL_SET i :: .LOCAL_SET t :: rest)).map fun rest => ([.small 8], after, rest)
        else none
      | _, _ => none
    | [.prim "list_count" [subject]], code => match self''')
s=open('checks.lean').read()
a='''    · split at h <;> cases h
      next inner =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_, _], by rw [List.append_assoc]; rfl, .counted first_is⟩
'''
assert a in s
s=s.replace(a,'''    · split at h <;> try cases h
      next inner known =>
      split at h <;> cases h
      next is =>
      subst is
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_, _], by rw [List.append_assoc]; rfl, .letters first_is known⟩
    · split at h <;> try cases h
      next held _ _ _ _ _ _ inner known =>
      split at h <;> try cases h
      next is =>
      obtain ⟨plain, t_unused, i_unused, sizes, apart⟩ := is
      rw [Option.map_eq_some_iff] at h
      obtain ⟨rest, tail, same⟩ := h
      cases same
      obtain ⟨first, rfl, first_is⟩ := ih inner
      rw [after_code_is tail]
      exact ⟨first ++ letter_code _ _ _, by simp, .letter (by simpa [plain, Ty.plain] using Compiled.fitted Ty.plain Ty.fits_plain first_is) known t_unused i_unused sizes apart⟩
'''+a)
open('checks.lean','w').write(s)
# run
sub('texts.lean','''end Language.Wasm''','''/-- A byte of an array, as a number. -/
theorem byte_ends {s : store} {m : moduleinst} {stack : List val} {held : arrayinst} (there : s.ARRAYS[address]? = some held) (is : held.FIELDS[i.toNat]? = some (.pack (.PACK .I8 (UInt64.ofNat b.toNat))))
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 i) :: .ref (.REF_ARRAY_ADDR address) :: stack)) (.ARRAY_GET (some .U) x :: rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed (number (.I32 (UInt32.ofNat (b : byte).toNat)) :: stack)) rest after outcome := by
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
    have : b.toNat % 18446744073709551616 % 256 = b.toNat := by omega
    cases type with
    | valtype => simp [unpackfield_] at gives
    | packtype kind =>
      simp only [unpackfield_] at gives
      split at gives <;> cases gives
      next same =>
      subst same
      simp only [extend__, iextend_, psize, UInt64.toNat_ofNat', Nat.reducePow, this] at h
      exact one_more (v := number (.I32 _)) h
end Language.Wasm''')
sub('sound.lean','''  | @listed item made _ _ _ code _ _ n known some_item size _ ih =>''','''  | letters _ spelled ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    cases value with | text is =>
    rw [carries.serves.spelling] at spelled
    obtain ⟨address, type, array, start, size, more, held, rfl, at_struct, size_is, bound, _, _⟩ := heap.text_there spelled later1.1 is
    have wide : size.toUInt64.toBitVec.toInt = (size.toNat : Int) := by
      have := size.toNat_lt
      show (BitVec.toInt _) = _
      rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp
    have h := looks_ends (s := s1.tostore) (locals := locals1) (locals' := locals1) (stack' := int64 size.toUInt64 :: stack) (by simp [looks, at_struct, widens, kind32, wide_word]) h
    have few : Small (size.toUInt64.toBitVec.toInt) := by rw [wide]; have := size.toNat_lt; unfold Small; omega
    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
    · exact .unsaid give1 much
    exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans rfl) (by simp)) .nil, (Stands.small ((heap.small later1.1 few).mpr (wide.trans (by rw [size_is]))) (by have := size.toNat_lt; omega)).all, later1, good1, h⟩
  | @letter _ _ _ _ made _ t i _ spelled t_unused i_unused sizes apart ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value more =>
    cases more with | cons place none =>
    cases none
    cases value with | text is =>
    cases place with | int holds =>
    rename_i text word at_
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    have inside : 0 ≤ at_ ∧ at_.toNat < text.toUTF8.size := by simpa [State.outgrown] using fits
    rw [carries.serves.spelling] at spelled
    obtain ⟨address, type, array, start, size, more, held, rfl, at_struct, size_is, bound, at_array, bytes⟩ := heap.text_there spelled later1.1 is
    have places := good1.size_is.symm ▸ sizes
    have length : text.toUTF8.toList.length = text.toUTF8.size := by rw [_root_.Wasm.ByteArray.toList_eq_data_toList]; rfl
    obtain ⟨b, at_byte⟩ : ∃ b, text.toUTF8.toList[at_.toNat]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have few := size.toNat_lt
    obtain ⟨within, is_word⟩ := place_word (count := size.toNat) later1.1 holds few
    have word_is := is_word (within.mpr (by omega))
    have cut : word.toUInt32.toNat = at_.toNat := by
      have := within.mpr (by omega)
      rw [UInt64.toNat_toUInt32, word_is]; omega
    have sum : (start + word.toUInt32).toNat = start.toNat + at_.toNat := by rw [UInt32.toNat_add, cut]; omega
    have h := looks_ends (s := s1.tostore) (locals := locals1) (locals' := (locals1.set! i.toNat (some (number (.I32 word.toUInt32)))).set! t.toNat (some (.ref (.REF_STRUCT_ADDR address))))
      (stack' := number (.I32 (start + word.toUInt32)) :: .ref (.REF_ARRAY_ADDR array) :: stack) (code := (letter_code made t i).take 9) (rest := .ARRAY_GET (some .U) made.items :: widen :: rest) (by
        have other : t.toNat ≠ i.toNat := fun same => apart (UInt32.toNat_inj.mp same)
        simp [letter_code, looks, straight, narrows, kind64, narrow_word, at_struct, places.1, places.2, other, Ne.symm other, added32]) (by simpa [letter_code] using h)
    have h := byte_ends at_array (b := b) (by rw [sum]; exact bytes _ _ at_byte) h
    have h := looks_ends (code := [widen]) (s := s1.tostore) (locals' := _) (stack' := int64 (UInt32.ofNat b.toNat).toUInt64 :: stack) (by simp [looks, widens, kind32, wide_word]; rfl) h
    have less := b.toNat_lt
    have wide : (UInt32.ofNat b.toNat).toUInt64.toBitVec.toInt = (b.toNat : Int) := by
      show (BitVec.toInt _) = _
      rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega
    have few : Small ((UInt32.ofNat b.toNat).toUInt64.toBitVec.toInt) := by rw [wide]; unfold Small; omega
    exact .inl ⟨_, s1, _, _, [_], .cons (.prim give1 (same.trans (by simp [State.operate, Language.Forms.operation, Int.not_lt.mpr inside.1, at_byte])) (by simp)) .nil,
      (Stands.small ((heap.small later1.1 few).mpr wide) (by omega)).all, later1, (good1.scratch i_unused).scratch t_unused, h⟩
  | @listed item made _ _ _ code _ _ n known some_item size _ ih =>''')
