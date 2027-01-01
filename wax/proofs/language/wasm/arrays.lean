/- Code that reads structs and arrays, and the steps that make and write arrays: what each leaves on the stack and in the
   store. -/
import straight
import words
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false

abbrev widen : instr := .CVTOP (.inn .I64) (.inn .I32) (.EXTEND .U)
theorem widens (c : u32) : cvtop_dispatch (.inn .I32) (.inn .I64) (.EXTEND .U) (numval.I32 c).toBits = [c.toUInt64] := by
  simp only [cvtop_dispatch, extend__, iextend_, numval.toBits, to_i32, List.cons.injEq, and_true]
  rw [← UInt64.toNat_inj]; simp [size_]
abbrev widen_signed : instr := .CVTOP (.inn .I64) (.inn .I32) (.EXTEND .S)
/-- A word's lower 32 bits, read with their sign. -/
def signed_wide (c : u32) : u64 := UInt64.ofBitVec (BitVec.ofInt 64 c.toBitVec.toInt)
theorem widens_signed (c : u32) : cvtop_dispatch (.inn .I32) (.inn .I64) (.EXTEND .S) (numval.I32 c).toBits = [signed_wide c] := by
  have few := c.toNat_lt
  have same : c.toBitVec.toNat = c.toNat := rfl
  simp only [cvtop_dispatch, extend__, iextend_, numval.toBits, to_i32, List.cons.injEq, and_true]
  have right : (signed_wide c).toNat = ((if 2 * c.toNat < 2 ^ 32 then (c.toNat : Int) else c.toNat - 2 ^ 32) % 2 ^ 64).toNat := by
    show (BitVec.ofInt 64 _).toNat = _
    rw [BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond, same]; norm_cast
  rw [← UInt64.toNat_inj, right]
  simp only [size_, inv_signed_, signed_, UInt64.toNat_ofNat', UInt32.toNat_ofNat']
  split <;> split <;> split <;> omega
abbrev narrow : instr := .CVTOP (.inn .I32) (.inn .I64) .WRAP
theorem narrows (w : u64) : cvtop_dispatch (.inn .I64) (.inn .I32) .WRAP (numval.I64 w).toBits = [w.toUInt32.toUInt64] := by
  simp only [cvtop_dispatch, wrap__, numval.toBits, List.cons.injEq, and_true]
  rw [← UInt64.toNat_inj]; simp [size_]; omega
theorem kind32 (c : u32) : (numval.I32 c).ntype = .inn .I32 := rfl
theorem wide_word (w : u64) : numval.ofBits (.inn .I64) w = .I64 w := rfl
/-- Runs code that also reads structs and arrays and changes a number's width; `none` where it could trap. -/
def looks (s : store) (locals : Locals) (stack : List val) : List instr → Option (Locals × List val)
  | [] => some (locals, stack)
  | .STRUCT_GET none _ place :: rest => match stack with
    | .ref (.REF_STRUCT_ADDR address) :: stack => match (s.STRUCTS[address]?).bind (·.FIELDS[place.toNat]?) with
      | some (.val v) => looks s locals (v :: stack) rest
      | _ => none
    | _ => none
  | .ARRAY_GET none _ :: rest => match stack with
    | .num (.CONST (.I32 i)) :: .ref (.REF_ARRAY_ADDR address) :: stack => match (s.ARRAYS[address]?).bind (·.FIELDS[i.toNat]?) with
      | some (.val v) => looks s locals (v :: stack) rest
      | _ => none
    | _ => none
  | .ARRAY_LEN :: rest => match stack with
    | .ref (.REF_ARRAY_ADDR address) :: stack => match s.ARRAYS[address]? with
      | some kept => looks s locals (number (.I32 (UInt32.ofNat kept.FIELDS.size)) :: stack) rest
      | none => none
    | _ => none
  | .CVTOP to source operation :: rest => match stack with
    | .num (.CONST a) :: stack => if a.ntype = source then match cvtop_dispatch source to operation a.toBits with
        | [r] => looks s locals (number (numval.ofBits to r) :: stack) rest
        | _ => none
      else none
    | _ => none
  | first :: rest => match straight locals stack [first] with
    | some (locals, stack) => looks s locals stack rest
    | none => none

theorem unpacked (gives : unpackfield_ type none (.val v) = some value) : value = v := by
  cases type <;> simp [unpackfield_] at gives; exact gives.symm
theorem one_more (h : Within d z (pushed stack) (val_to_instr v :: rest) after outcome) : Within d z (pushed (v :: stack)) rest after outcome := by
  rw [pushed_cons]; exact values_within (given := [val_to_instr v]) (values_cons (val_to_instr_is_val _) values_nil) h

theorem null_ends {z : state} (h : Within d z stack (.REF_NULL type :: rest) after outcome) : Within d z (stack ++ [.REF_NULL_ADDR]) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  rw [List.append_nil] at shape
  subst shape
  exact values_within (given := [.REF_NULL_ADDR]) (values_cons (by simp [instr_is_val]) values_nil) h

theorem looks_ends {s : store} {m : moduleinst} : ∀ {code : List instr} {locals : Locals} {stack : List val}, looks s locals stack code = some (locals', stack') →
    Within d (s, ⟨locals, m⟩) (pushed stack) (code ++ rest) after outcome → Within d (s, ⟨locals', m⟩) (pushed stack') rest after outcome := by
  intro code
  induction code with
  | nil => intro _ _ runs h; simp only [looks, Option.some.injEq, Prod.mk.injEq] at runs; obtain ⟨rfl, rfl⟩ := runs; exact h
  | cons first code ih =>
    intro locals stack runs h
    unfold looks at runs
    split at runs
    · simp_all
    · next same =>
      cases same
      split at runs <;> try cases runs
      split at runs <;> try cases runs
      next stack _ _ found =>
      obtain ⟨under, held, between, given, shape, ⟨rfl, ⟨rfl, _⟩ | ⟨address', kept, as, field, value, rfl, there, is, gives, rfl⟩⟩, h⟩ := follows.ends rfl rfl h
      · rw [pushed_cons] at shape; cases (List.append_inj' shape rfl).2
      rw [pushed_cons] at shape
      obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
      cases same
      simp only [structinst_z] at there
      simp only [there, Option.bind_some, is, Option.some.injEq] at found
      subst found; cases unpacked gives
      exact ih runs (one_more h)
    · next same =>
      cases same
      split at runs <;> try cases runs
      split at runs <;> try cases runs
      next i _ stack _ _ found =>
      obtain ⟨under, held, between, given, shape, ⟨i', rfl, ⟨rfl, _⟩ | ⟨address', kept, rfl, there, more⟩⟩, h⟩ := follows.ends rfl rfl h
      · rw [pushed_cons, pushed_cons] at shape; cases (last_two shape).2.1
      rw [pushed_cons, pushed_cons] at shape
      obtain ⟨rfl, one, two⟩ := last_two shape
      cases one; cases two
      simp only [arrayinst_z] at there
      rcases more with ⟨short, _⟩ | ⟨as, field, value, is, gives, rfl⟩
      · simp only [there, Option.bind_some, Array.getElem?_eq_none short] at found; cases found
      simp only [there, Option.bind_some, is, Option.some.injEq] at found
      subst found; cases unpacked gives
      exact ih runs (one_more h)
    · next same =>
      cases same
      split at runs <;> try cases runs
      split at runs <;> try cases runs
      next stack _ kept found =>
      obtain ⟨under, held, between, given, shape, ⟨rfl, ⟨rfl, _⟩ | ⟨address', kept', rfl, there, rfl⟩⟩, h⟩ := follows.ends rfl rfl h
      · rw [pushed_cons] at shape; cases (List.append_inj' shape rfl).2
      rw [pushed_cons] at shape
      obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
      cases same
      simp only [arrayinst_z] at there
      cases found.symm.trans there
      exact ih runs (one_more h)
    · next same =>
      cases same
      split at runs <;> try cases runs
      next a stack =>
      split at runs <;> try cases runs
      split at runs <;> try cases runs
      next only =>
      obtain ⟨under, held, between, given, shape, ⟨a', rfl, _, rfl, more⟩, h⟩ := follows.ends rfl rfl h
      rw [pushed_cons] at shape
      obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
      cases same
      rw [only] at more
      simp only [List.mem_singleton, exists_eq_left, List.cons_ne_nil, false_and, or_false] at more
      subst more
      exact ih runs (one_more h)
    · next same =>
      cases same
      split at runs <;> try cases runs
      next one =>
      exact ih runs (straight_ends one h)

/-! ### Arrays made and written -/

/-- A type whose items stand in an array as they are, with the value a new place holds. -/
def Holds (m : moduleinst) (x : typeidx) (type : deftype) (blank : val) : Prop :=
  m.TYPES[x.toNat]? = some type ∧ ∃ item held, expanddt type = some (.ARRAY item) ∧ item.zt = .valtype held ∧ default_val held = some blank

theorem packed_all : ∀ {values : List val} {packed}, values.mapM (fun value => packfield_ (.valtype held) value) = some packed → packed = values.map .val := by
  intro values
  induction values with
  | nil => intro _ h; cases h; rfl
  | cons value values ih =>
    intro packed h
    simp only [List.mapM_cons, packfield_, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨more, rest, rfl⟩ := h
    rw [ih rest]; rfl

/-- An array of the values on the stack. -/
theorem fixed_ends {s : store} {m : moduleinst} {stack vs : List val} (holds : Holds m x type blank) (count : vs.length = n.toNat)
    (h : Within d (s, ⟨locals, m⟩) (pushed (vs ++ stack)) (.ARRAY_NEW_FIXED x n :: rest) after outcome) :
    Within d ({ s with ARRAYS := s.ARRAYS ++ #[⟨type, (vs.reverse.map .val).toArray⟩] }, ⟨locals, m⟩) (pushed (.ref (.REF_ARRAY_ADDR s.ARRAYS.size) :: stack)) rest after outcome := by
  obtain ⟨there, item, held, expands, plain, _⟩ := holds
  obtain ⟨under, taken, next, given, shape, ⟨values, type', item', packed, type_is, expands', size, pack, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  cases type_is.symm.trans there
  cases expands.symm.trans expands'
  rw [pushed_append] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape (by simp [pushed, vals_to_instrs, size, count])
  obtain rfl : vs.reverse = values := (List.map_inj_right fun _ _ => one_value).mp same
  rw [plain] at pack
  cases packed_all pack
  exact one_more (v := .ref (.REF_ARRAY_ADDR _)) h

/-- An array of so many places, each as new. -/
theorem fresh_ends {s : store} {m : moduleinst} {stack : List val} (holds : Holds m x type blank)
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 n) :: stack)) (.ARRAY_NEW_DEFAULT x :: rest) after outcome) :
    Within d ({ s with ARRAYS := s.ARRAYS ++ #[⟨type, (List.replicate n.toNat (.val blank)).toArray⟩] }, ⟨locals, m⟩) (pushed (.ref (.REF_ARRAY_ADDR s.ARRAYS.size) :: stack)) rest after outcome := by
  have ⟨there, item, held, expands, plain, new⟩ := holds
  obtain ⟨under, taken, next, given, shape, ⟨n', type', item', value, rfl, rfl, type_is, expands', is, rfl⟩, h⟩ := follows.ends rfl rfl h
  cases type_is.symm.trans there
  cases expands.symm.trans expands'
  rw [plain] at is
  cases new.symm.trans is
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  have vs : List.replicate n.toNat (val_to_instr blank) = pushed (List.replicate n.toNat blank) := by simp [pushed, vals_to_instrs]
  rw [vs, List.append_assoc] at h
  have h := values_within pushed_values h
  rw [← pushed_append] at h
  simpa using fixed_ends holds (by simp) h

/-- An item written in its place. -/
theorem item_ends {s : store} {m : moduleinst} {stack : List val} {kept : arrayinst} (holds : Holds m x type blank) (there : s.ARRAYS[address]? = some kept) (inside : i.toNat < kept.FIELDS.size)
    (h : Within d (s, ⟨locals, m⟩) (pushed (v :: number (.I32 i) :: .ref (.REF_ARRAY_ADDR address) :: stack)) (.ARRAY_SET x :: rest) after outcome) :
    Within d ({ s with ARRAYS := s.ARRAYS.set! address ⟨kept.TYPE, kept.FIELDS.set! i.toNat (.val v)⟩ }, ⟨locals, m⟩) (pushed stack) rest after outcome := by
  obtain ⟨at_type, item, held, expands, plain, _⟩ := holds
  obtain ⟨under, taken, next, given, shape, ⟨i', value, rule⟩, h⟩ := follows.ends rfl rfl h
  rw [show v :: number (.I32 i) :: .ref (.REF_ARRAY_ADDR address) :: stack = [v, number (.I32 i), .ref (.REF_ARRAY_ADDR address)] ++ stack from rfl, pushed_append] at shape
  rcases rule with ⟨rfl, _⟩ | ⟨address', kept', rfl, there', rule⟩
  · have := (List.append_inj' shape rfl).2; simp [pushed, vals_to_instrs, val_to_instr, ref_to_instr] at this
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  simp only [pushed, vals_to_instrs, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons, List.map_nil, List.cons_append, List.cons.injEq, and_true] at same
  obtain ⟨one, two, three⟩ := same
  cases one; cases two; cases one_value three
  simp only [arrayinst_z] at there'
  cases there.symm.trans there'
  rcases rule with ⟨short, _⟩ | ⟨type', item', packed, type_is, expands', _, pack, wrote, rfl⟩
  · omega
  cases type_is.symm.trans at_type
  cases expands.symm.trans expands'
  rw [plain] at pack; cases pack
  simp only [with_array, there, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at wrote
  subst wrote
  exact h

/-- One step of a copy that runs from the first item on: nothing for no items, else one is moved and the others are copied. -/
theorem copy_steps {s : store} {m : moduleinst} {stack : List val} {source target : arrayinst} (holds : Holds m x type blank) (at_a : s.ARRAYS[a]? = some target) (at_b : s.ARRAYS[b]? = some source)
    (order : i.toNat ≤ j.toNat) (room : i.toNat + n.toNat ≤ target.FIELDS.size) (room' : j.toNat + n.toNat ≤ source.FIELDS.size)
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 n) :: number (.I32 j) :: .ref (.REF_ARRAY_ADDR b) :: number (.I32 i) :: .ref (.REF_ARRAY_ADDR a) :: stack)) (.ARRAY_COPY x x :: rest) after outcome) :
    if n = 0 then Within d (s, ⟨locals, m⟩) (pushed stack) rest after outcome
    else Within d (s, ⟨locals, m⟩) (pushed (number (.I32 j) :: .ref (.REF_ARRAY_ADDR b) :: number (.I32 i) :: .ref (.REF_ARRAY_ADDR a) :: stack)) (.ARRAY_GET none x :: .ARRAY_SET x ::
      ([.REF_ARRAY_ADDR a, .CONST (.I32 (i + 1)), .REF_ARRAY_ADDR b, .CONST (.I32 (j + 1)), .CONST (.I32 (n - 1))] ++ .ARRAY_COPY x x :: rest)) after outcome := by
  obtain ⟨at_type, item, held, expands, plain, _⟩ := holds
  obtain ⟨under, taken, next, given, shape, ⟨one, other, i', j', n', rfl, rfl, rule⟩, h⟩ := follows.ends rfl rfl h
  rw [show ∀ a b c d e : val, a :: b :: c :: d :: e :: stack = [a, b, c, d, e] ++ stack from fun _ _ _ _ _ => rfl, pushed_append] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  simp only [pushed, vals_to_instrs, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons, List.map_nil, List.cons_append, List.cons.injEq, and_true] at same
  obtain ⟨rfl, one, rfl, two, three⟩ := same
  cases one; cases two; cases three
  rcases rule with ⟨_, bad | bad | ⟨address, kept, same, there, short⟩ | ⟨address, kept, same, there, short⟩⟩ | ⟨a', b', one, two, more⟩
  · cases bad
  · cases bad
  · cases same; cases at_a.symm.trans there; omega
  · cases same; cases at_b.symm.trans there; omega
  · cases one; cases two
    rcases more with ⟨rfl, rfl⟩ | ⟨some_, type', item', type_is, expands', ⟨_, rfl⟩ | ⟨wrong, _⟩⟩
    · simpa using h
    · cases type_is.symm.trans at_type
      cases expands.symm.trans expands'
      rw [if_neg some_, plain] at *
      exact one_more (v := number (.I32 j)) (one_more (v := .ref (.REF_ARRAY_ADDR b)) (one_more (v := number (.I32 i)) (one_more (v := .ref (.REF_ARRAY_ADDR a)) h)))
    · omega

/-- Items copied from one array to another, from the first on. -/
theorem copy_ends {m : moduleinst} {stack : List val} {source : arrayinst} (holds : Holds m x type blank) (apart : a ≠ b) (size : source.FIELDS.size < 2 ^ 32) (all : ∀ field ∈ source.FIELDS, ∃ v, field = .val v) :
    ∀ (count : Nat) {s : store} {target : arrayinst} {i j n : u32}, n.toNat = count → s.ARRAYS[a]? = some target → s.ARRAYS[b]? = some source → target.FIELDS.size < 2 ^ 32 →
      i.toNat ≤ j.toNat → i.toNat + n.toNat ≤ target.FIELDS.size → j.toNat + n.toNat ≤ source.FIELDS.size →
      Within d (s, ⟨locals, m⟩) (pushed (number (.I32 n) :: number (.I32 j) :: .ref (.REF_ARRAY_ADDR b) :: number (.I32 i) :: .ref (.REF_ARRAY_ADDR a) :: stack)) (.ARRAY_COPY x x :: rest) after outcome →
      ∃ fields : Array fieldval, fields.size = target.FIELDS.size ∧ (∀ k, fields[k]? = if i.toNat ≤ k ∧ k < i.toNat + count then source.FIELDS[j.toNat + (k - i.toNat)]? else target.FIELDS[k]?) ∧
        Within d ({ s with ARRAYS := s.ARRAYS.set! a ⟨target.TYPE, fields⟩ }, ⟨locals, m⟩) (pushed stack) rest after outcome := by
  intro count
  induction count with
  | zero =>
    intro s target i j n is at_a at_b _ order room room' h
    have h := copy_steps holds at_a at_b order room room' h
    rw [if_pos (UInt32.toNat_inj.mp is)] at h
    refine ⟨target.FIELDS, rfl, fun k => by rw [if_neg (by omega)], ?_⟩
    have same : s.ARRAYS.set! a ⟨target.TYPE, target.FIELDS⟩ = s.ARRAYS := by
      rw [Array.set!_eq_setIfInBounds]
      refine Array.ext_getElem? fun k => ?_
      rw [Array.getElem?_setIfInBounds]
      split
      · next here => subst here; rw [at_a]; simp [(Array.getElem?_eq_some_iff.mp at_a).1]
      · rfl
    rw [same]; exact h
  | succ count ih =>
    intro s target i j n is at_a at_b few order room room' h
    have h := copy_steps holds at_a at_b order room room' h
    rw [if_neg (by rintro rfl; simp at is)] at h
    have inside : j.toNat < source.FIELDS.size := by omega
    obtain ⟨v, is_v⟩ := all _ (Array.getElem_mem inside)
    have item := Array.getElem?_eq_getElem inside
    rw [is_v] at item
    have h := looks_ends (code := [.ARRAY_GET none x]) (locals' := locals) (stack' := v :: number (.I32 i) :: .ref (.REF_ARRAY_ADDR a) :: stack) (by simp [looks, at_b, item]) h
    have h := item_ends holds at_a (by omega) h
    have h := one_more (v := number (.I32 (n - 1))) (one_more (v := number (.I32 (j + 1))) (one_more (v := .ref (.REF_ARRAY_ADDR b)) (one_more (v := number (.I32 (i + 1))) (one_more (v := .ref (.REF_ARRAY_ADDR a)) h))))
    have in_a := (Array.getElem?_eq_some_iff.mp at_a).1
    have next_i : (i + 1).toNat = i.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by have : (1 : UInt32).toNat = 1 := rfl; omega)
    have next_j : (j + 1).toNat = j.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by have : (1 : UInt32).toNat = 1 := rfl; omega)
    have next_n : (n - 1).toNat = count := by rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; have : (1 : UInt32).toNat = 1 := rfl; omega)]; have : (1 : UInt32).toNat = 1 := rfl; omega
    obtain ⟨fields, same_size, are, h⟩ := ih (target := ⟨target.TYPE, target.FIELDS.set! i.toNat (.val v)⟩) next_n
      (by simp only [Array.set!_eq_setIfInBounds]; exact Array.getElem?_setIfInBounds_self_of_lt in_a) (by simp only [Array.set!_eq_setIfInBounds]; rw [Array.getElem?_setIfInBounds_ne apart]; exact at_b)
      (by simpa using few) (by omega) (by simp; omega) (by omega) h
    refine ⟨fields, by simpa using same_size, fun k => ?_, by simpa [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds] using h⟩
    rw [are, next_i, next_j]
    by_cases here : k = i.toNat
    · subst here
      rw [if_neg (by omega), if_pos (by omega)]
      simp only [Array.set!_eq_setIfInBounds, Nat.sub_self, Nat.add_zero, item]
      exact Array.getElem?_setIfInBounds_self_of_lt (by omega)
    · by_cases within : i.toNat + 1 ≤ k ∧ k < i.toNat + 1 + count
      · rw [if_pos within, if_pos (by omega)]; congr 1; omega
      · rw [if_neg within, if_neg (by omega)]
        simp only [Array.set!_eq_setIfInBounds]
        exact Array.getElem?_setIfInBounds_ne (Ne.symm here)
rests_on copy_ends
end Language.Wasm
