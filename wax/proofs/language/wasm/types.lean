/- What a module's types are once it is loaded: each stands on its own, is valid, and has the parts its module writes, with the
   types themselves where the module names them. -/
import WasmPi.Execution.Modules
import WasmPi.Validation.Closure.SubstPreservation
import standing
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false

/-! ### The types a type names -/

def heap_put (f : typeuse → typeuse) : heaptype → heaptype | .typeuse tu => .typeuse (f tu) | .abs a => .abs a
def ref_put (f : typeuse → typeuse) : reftype → reftype | .REF n h => .REF n (heap_put f h)
def val_put (f : typeuse → typeuse) : valtype → valtype | .numtype n => .numtype n | .vectype v => .vectype v | .reftype r => .reftype (ref_put f r) | .BOT => .BOT
def kept_put (f : typeuse → typeuse) : storagetype → storagetype | .valtype v => .valtype (val_put f v) | .packtype p => .packtype p
def field_put (f : typeuse → typeuse) : fieldtype → fieldtype | .mk m z => .mk m (kept_put f z)
def comp_put (f : typeuse → typeuse) : comptype → comptype | .STRUCT fields => .STRUCT (fields.map (field_put f)) | .ARRAY field => .ARRAY (field_put f field) | .FUNC a b => .FUNC (a.map (val_put f)) (b.map (val_put f))
def sub_put (f : typeuse → typeuse) : subtype → subtype | .SUB final supers ct => .SUB final (supers.map f) (comp_put f ct)

def heap_names : heaptype → List typeuse | .typeuse tu => [tu] | .abs _ => []
def val_names : valtype → List typeuse | .reftype (.REF _ h) => heap_names h | _ => []
def field_names : fieldtype → List typeuse | .mk _ (.valtype v) => val_names v | .mk _ (.packtype _) => []
def comp_names : comptype → List typeuse | .STRUCT fields => fields.flatMap field_names | .ARRAY field => field_names field | .FUNC a b => a.flatMap val_names ++ b.flatMap val_names
def sub_names : subtype → List typeuse | .SUB _ supers ct => supers ++ comp_names ct

section
variable {f g : typeuse → typeuse}
theorem val_put_put (v : valtype) : val_put g (val_put f v) = val_put (g ∘ f) v := by
  rcases v with n | v | ⟨n, h⟩ | _ <;> try rfl
  cases h <;> rfl
theorem field_put_put (field : fieldtype) : field_put g (field_put f field) = field_put (g ∘ f) field := by
  rcases field with ⟨m, v | p⟩
  · simp only [field_put, kept_put, val_put_put]
  · rfl
theorem comp_put_put (ct : comptype) : comp_put g (comp_put f ct) = comp_put (g ∘ f) ct := by
  cases ct <;> simp [comp_put, field_put_put, val_put_put, Function.comp_def]
theorem sub_put_put (st : subtype) : sub_put g (sub_put f st) = sub_put (g ∘ f) st := by
  cases st; simp [sub_put, comp_put_put]
theorem val_put_same {v : valtype} (same : ∀ tu ∈ val_names v, f tu = g tu) : val_put f v = val_put g v := by
  rcases v with n | v | ⟨n, h⟩ | _ <;> try rfl
  cases h with
  | abs => rfl
  | typeuse tu => simp only [val_put, ref_put, heap_put, same tu (by simp [val_names, heap_names])]
theorem field_put_same {field : fieldtype} (same : ∀ tu ∈ field_names field, f tu = g tu) : field_put f field = field_put g field := by
  rcases field with ⟨m, v | p⟩
  · simp only [field_put, kept_put, val_put_same same]
  · rfl
theorem comp_put_same {ct : comptype} (same : ∀ tu ∈ comp_names ct, f tu = g tu) : comp_put f ct = comp_put g ct := by
  cases ct with
  | STRUCT fields => simp only [comp_put]; rw [List.map_congr_left fun field member => field_put_same fun tu inside => same tu (List.mem_flatMap.mpr ⟨field, member, inside⟩)]
  | ARRAY field => simp only [comp_put]; rw [field_put_same same]
  | FUNC a b =>
    simp only [comp_put]
    rw [List.map_congr_left (l := a) fun v member => val_put_same fun tu inside => same tu (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, member, inside⟩)),
      List.map_congr_left (l := b) fun v member => val_put_same fun tu inside => same tu (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, member, inside⟩))]
theorem sub_put_same {st : subtype} (same : ∀ tu ∈ sub_names st, f tu = g tu) : sub_put f st = sub_put g st := by
  cases st
  simp only [sub_put, comp_put_same fun tu inside => same tu (List.mem_append_right _ inside), List.map_congr_left fun tu inside => same tu (List.mem_append_left _ inside)]
end

theorem val_subst (v : valtype) : subst_valtype v tvs tus = val_put (subst_typeuse · tvs tus) v := by
  rcases v with n | v | ⟨n, h⟩ | _ <;> try (simp [subst_valtype, val_put, subst_numtype, subst_vectype]; done)
  cases h <;> simp [subst_valtype, val_put, ref_put, heap_put, subst_reftype, subst_heaptype]
theorem field_subst (field : fieldtype) : subst_fieldtype field tvs tus = field_put (subst_typeuse · tvs tus) field := by
  rcases field with ⟨m, v | p⟩ <;> simp [subst_fieldtype, subst_storagetype, field_put, kept_put, val_subst, subst_packtype]
theorem comp_subst (ct : comptype) : subst_comptype ct tvs tus = comp_put (subst_typeuse · tvs tus) ct := by
  cases ct <;> simp [subst_comptype, comp_put, field_subst, val_subst]
/-- A substitution puts something for each type that is named. -/
theorem sub_subst (st : subtype) : subst_subtype st tvs tus = sub_put (subst_typeuse · tvs tus) st := by
  cases st; simp [subst_subtype, sub_put, comp_subst]

/-! ### A group of types closed over those before it -/

/-- What stands for a type a module names, in a group that comes after these. -/
def settled (earlier : List deftype) : typeuse → typeuse
  | ._IDX y => match earlier[y.toNat]? with | some type => .deftype type | none => .REC (y.toNat - earlier.length)
  | tu => tu
def group (earlier : List deftype) (sts : List subtype) : List deftype := (List.range sts.length).map fun i => ._DEF (.REC (sts.map (sub_put (settled earlier)))) i
/-- Each type named is one of the first so many of the module. -/
def Within_first (count : Nat) (tus : List typeuse) : Prop := ∀ tu ∈ tus, ∃ y : typeidx, tu = ._IDX y ∧ y.toNat < count

theorem rolled {x : typeidx} {y : typeidx} {n : Nat} (small : x.toNat + n < 2 ^ 32) (inside : y.toNat < x.toNat + n) :
    subst_typeuse (._IDX y) ((List.range n).map fun i => typevar._IDX (x + i.toUInt32)) ((List.range n).map fun i => typeuse.REC i) = if y.toNat < x.toNat then ._IDX y else .REC (y.toNat - x.toNat) := by
  have sum {i : Nat} (few : i < n) : (x + i.toUInt32).toNat = x.toNat + i := by
    rw [UInt32.toNat_add, Nat_toUInt32_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [subst_typeuse, typeuse.toTypevar?]
  split
  · next less =>
    refine subst_typevar_no_match _ _ _ fun tv member => ?_
    obtain ⟨i, few, rfl⟩ := List.mem_map.mp member
    simp only [beq_iff_eq, typevar._IDX.injEq]
    rintro rfl
    rw [sum (List.mem_range.mp few)] at less; omega
  · next more =>
    have few : y.toNat - x.toNat < n := by omega
    refine subst_typevar_first_match (i := y.toNat - x.toNat) ?_ ?_ ?_
    · simp only [List.getElem?_map, List.getElem?_range few, Option.map_some, Option.some.injEq, typevar._IDX.injEq]
      exact UInt32.toNat_inj.mp (by rw [sum few]; omega)
    · simp [List.getElem?_range few]
    · intro j less is
      simp only [List.getElem?_map, List.getElem?_range (Nat.lt_trans less few), Option.map_some, Option.some.injEq, typevar._IDX.injEq] at is
      have := sum (Nat.lt_trans less few)
      rw [is] at this; omega
theorem all_substituted : ∀ {types : List deftype} {tus : List typeuse}, subst_all_deftypes types tus = types.map (subst_all_deftype · tus) := by
  intro types tus
  induction types with
  | nil => rfl
  | cons _ _ ih => simp only [subst_all_deftypes, ih, List.map_cons]
/-- Rolling a group up and putting the types before it in gives the closed group. -/
theorem group_is {earlier : List deftype} {sts : List subtype} (small : earlier.length + sts.length < 2 ^ 32) (inside : ∀ st ∈ sts, Within_first (earlier.length + sts.length) (sub_names st)) :
    subst_all_deftypes (rolldt (UInt32.ofNat earlier.length) (.REC sts)) (earlier.map .deftype) = group earlier sts := by
  have here : (UInt32.ofNat earlier.length).toNat = earlier.length := by simp; omega
  rw [all_substituted]
  simp only [rolldt, rollrt, List.map_map, group, List.length_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_def, subst_all_deftype, subst_deftype, subst_rectype]
  rw [minus_recs_idxVars _ _ rfl]
  simp only [Option.getD_some, List.map_map, Function.comp_def, sub_subst, sub_put_put, List.length_map]
  congr 2
  refine List.map_congr_left fun st member => sub_put_same fun tu named => ?_
  obtain ⟨y, rfl, less⟩ := inside st member tu named
  rw [rolled (by omega) (by omega), here]
  simp only [settled]
  split
  · next early =>
    simp only [subst_typeuse, typeuse.toTypevar?]
    rw [subst_typevar_idxVars_hit y _ _ early (by simp)]
    simp [early]
  · next late =>
    simp only [subst_typeuse, typeuse.toTypevar?]
    rw [subst_typevar_idxVars_rec]
    simp [Nat.le_of_not_lt late]

/-! ### The types of a loaded module -/

/-- The type itself for the place a module names it by. -/
def known_type (all : List deftype) : typeuse → typeuse
  | ._IDX y => match all[y.toNat]? with | some type => .deftype type | none => ._IDX y
  | tu => tu
/-- These are the types a module writes so. -/
structure Loaded (sources : List subtype) (all : List deftype) : Prop where
  size : all.length = sources.length
  inside : ∀ st ∈ sources, Within_first sources.length (sub_names st)
  each : ∀ (x : Nat) (st : subtype), sources[x]? = some st → ∃ type, all[x]? = some type ∧ Deftype_ok {} type ∧ unrolldt type = some (sub_put (known_type all) st)

/-- A type may stand under another: it says so of itself, comes before it, and is a struct whose fields the other begins with. -/
def extends_ (sources : List subtype) (place : Nat) (ct : comptype) : typeuse → Bool
  | ._IDX y => decide (y.toNat < place) && match sources[y.toNat]?, ct with
    | some (.SUB none _ (.STRUCT fewer)), .STRUCT fields => decide (fields.take fewer.length = fewer)
    | _, _ => false
  | _ => false
def names_first (count : Nat) (tus : List typeuse) : Bool := tus.all fun | ._IDX y => decide (y.toNat < count) | _ => false
/-- The type at a place is written rightly. -/
def well_written (sources : List subtype) (count place : Nat) : subtype → Bool
  | .SUB final supers ct => names_first count (sub_names (.SUB final supers ct)) && decide (supers.length ≤ 1) && supers.all (extends_ sources place ct)

theorem names_first_is (check : names_first count tus = true) : Within_first count tus := fun tu member => by
  have := List.all_eq_true.mp check tu member
  split at this
  · next y => exact ⟨y, rfl, of_decide_eq_true this⟩
  · cases this

theorem val_ok {C : context} {f : typeuse → typeuse} {v : valtype} (each : ∀ tu ∈ val_names v, Typeuse_ok C (f tu)) : Valtype_ok C (val_put f v) := by
  rcases v with n | v | ⟨n, h⟩ | _
  · exact .num .mk
  · exact .vec .mk
  · cases h with
    | abs => exact .ref (.mk .abs)
    | typeuse tu => exact .ref (.mk (.typeuse (each tu (by simp [val_names, heap_names]))))
  · exact .bot
theorem field_ok {C : context} {f : typeuse → typeuse} {field : fieldtype} (each : ∀ tu ∈ field_names field, Typeuse_ok C (f tu)) : Fieldtype_ok C (field_put f field) := by
  rcases field with ⟨m, v | p⟩
  · exact .mk (.val (val_ok each))
  · exact .mk (.pack .mk)
theorem comp_ok {C : context} {f : typeuse → typeuse} {ct : comptype} (each : ∀ tu ∈ comp_names ct, Typeuse_ok C (f tu)) : Comptype_ok C (comp_put f ct) := by
  cases ct with
  | STRUCT fields =>
    refine .struct fun field member => ?_
    obtain ⟨source, inside, rfl⟩ := List.mem_map.mp member
    exact field_ok fun tu named => each tu (List.mem_flatMap.mpr ⟨source, inside, named⟩)
  | ARRAY field => exact .array (field_ok each)
  | FUNC a b =>
    refine .func (.mk fun v member => ?_) (.mk fun v member => ?_) <;> obtain ⟨source, inside, rfl⟩ := List.mem_map.mp member
    · exact val_ok fun tu named => each tu (List.mem_append_left _ (List.mem_flatMap.mpr ⟨source, inside, named⟩))
    · exact val_ok fun tu named => each tu (List.mem_append_right _ (List.mem_flatMap.mpr ⟨source, inside, named⟩))
theorem field_under_itself (C : context) (field : fieldtype) : Fieldtype_sub C field field := by
  have kept (z : storagetype) : Storagetype_sub C z z := by
    rcases z with (n | v | ⟨n, h⟩ | _) | p
    · exact .val (.num .refl)
    · exact .val (.vec .refl)
    · exact .val (.ref (by cases n <;> first | exact .nonnull .refl | exact .null .refl | (constructor; exact .refl)))
    · exact .val .bot
    · exact .pack .refl
  rcases field with ⟨_ | ⟨⟩, z⟩
  · exact .const (kept z)
  · exact .var (kept z) (kept z)
/-- A valid type is valid whatever group it is named in. -/
theorem valid_anywhere {recs : List subtype} (valid : Deftype_ok {} type) : Deftype_ok { RECS := recs } type := by
  cases valid with | mk a b c => exact .mk a b c
theorem group_ok2 {C : context} : ∀ {sts : List subtype} {i : Nat}, (∀ (j : Nat) st, sts[j]? = some st → Subtype_ok2 C st (i + j)) → Rectype_ok2 C (.REC sts) i := by
  intro sts
  induction sts with
  | nil => intro i _; exact .empty
  | cons st sts ih => intro i each; exact .cons (each 0 st rfl) (ih fun j st at_ => by have := each (j + 1) st (by simpa using at_); rwa [show i + 1 + j = i + (j + 1) by omega])

theorem Loaded.more {earlier : List deftype} {sources sts : List subtype} (loaded : Loaded sources earlier)
    (written : ∀ (j : Nat) st, sts[j]? = some st → well_written (sources ++ sts) (sources.length + sts.length) (sources.length + j) st = true) : Loaded (sources ++ sts) (earlier ++ group earlier sts) := by
  have size := loaded.size
  have names (j : Nat) (st : subtype) (at_ : sts[j]? = some st) : Within_first (sources.length + sts.length) (sub_names st) := by
    have := written j st at_
    cases st
    simp only [well_written, Bool.and_eq_true] at this
    exact names_first_is this.1.1
  have whole : (group earlier sts).length = sts.length := by simp [group]
  let closed := sts.map (sub_put (settled earlier))
  /- a name in the group stands for a type that is right there -/
  have fine {C : context} (is : C = { RECS := closed }) (y : typeidx) (inside : y.toNat < sources.length + sts.length) : Typeuse_ok C (settled earlier (._IDX y)) := by
    subst is
    simp only [settled]
    split
    · next type known =>
      obtain ⟨st, at_⟩ : ∃ st, sources[y.toNat]? = some st := ⟨_, List.getElem?_eq_getElem (by rw [← size]; exact (List.getElem?_eq_some_iff.mp known).1)⟩
      obtain ⟨_, is, valid, _⟩ := loaded.each _ _ at_
      cases known.symm.trans is
      exact .deftype (valid_anywhere valid)
    · next none =>
      have := List.getElem?_eq_none_iff.mp none
      exact .rec_ (st := closed[y.toNat - earlier.length]'(by simp [closed]; omega)) (List.getElem?_eq_getElem _)
  /- each name before the group is the same type in it and past it -/
  have early {y : typeidx} (less : y.toNat < earlier.length) : settled earlier (._IDX y) = known_type earlier (._IDX y) ∧ known_type (earlier ++ group earlier sts) (._IDX y) = known_type earlier (._IDX y) := by
    simp only [settled, known_type, List.getElem?_append_left less, List.getElem?_eq_getElem less, and_self]
  have valid (i : Nat) (few : i < sts.length) : Deftype_ok {} (._DEF (.REC closed) i) := by
    refine .mk (group_ok2 fun j st at_ => ?_) rfl (by simpa [closed] using few)
    obtain ⟨source, at_source, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans at_)
    have right := written j source at_source
    have named := names j source at_source
    obtain ⟨final, supers, ct⟩ := source
    simp only [well_written, Bool.and_eq_true, decide_eq_true_eq] at right
    obtain ⟨⟨_, one⟩, supers_right⟩ := right
    have place (tu) (member : tu ∈ supers) : ∃ y : typeidx, tu = ._IDX y ∧ y.toNat < sources.length + j ∧ ∃ others fewer fields, (sources ++ sts)[y.toNat]? = some (.SUB none others (.STRUCT fewer)) ∧ ct = .STRUCT fields ∧ fields.take fewer.length = fewer := by
      have := List.all_eq_true.mp supers_right tu member
      unfold extends_ at this
      split at this
      · next y =>
        rw [Bool.and_eq_true] at this
        obtain ⟨less, this⟩ := this
        split at this
        · exact ⟨y, rfl, of_decide_eq_true less, _, _, _, by assumption, rfl, of_decide_eq_true this⟩
        · cases this
      · cases this
    refine .mk ?_ (by simpa using one) ?_ (comp_ok fun tu member => ?_)
    · intro tu member
      obtain ⟨named_tu, inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨y, rfl, less, _⟩ := place _ inside
      simp only [settled]
      split
      · rfl
      · simp only [_root_.Wasm.before, decide_eq_true_eq]
        have := List.getElem?_eq_none_iff.mp ‹_›
        omega
    · intro tu member
      obtain ⟨named_tu, inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨y, rfl, less, others, fewer, fields, at_super, rfl, begins⟩ := place _ inside
      have few' := (List.getElem?_eq_some_iff.mp at_source).1
      refine .mk (supers' := others.map (settled earlier)) (ct' := comp_put (settled earlier) (.STRUCT fewer)) (fine rfl y (by omega)) ?_ (.struct ?_ ?_)
      · by_cases is : y.toNat < earlier.length
        · rw [List.getElem?_append_left (by omega)] at at_super
          obtain ⟨type, known, _, unrolls⟩ := loaded.each _ _ at_super
          simp only [settled, known, unrollht, unrolls, Option.some.injEq]
          exact (sub_put_same fun tu named => by
            obtain ⟨z, rfl, less⟩ := loaded.inside _ (List.mem_of_getElem? at_super) tu named
            exact (early (by omega)).1.symm)
        · rw [List.getElem?_append_right (by omega)] at at_super
          simp only [settled, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt is), unrollht]
          show closed[y.toNat - earlier.length]? = _
          simp only [closed, List.getElem?_map, size, at_super, Option.map_some, sub_put]
      · intro i one two at_one at_two
        have : i < fewer.length := by simpa using (List.getElem?_eq_some_iff.mp at_two).1
        rw [← begins, List.map_take, List.getElem?_take_of_lt this, at_one] at at_two
        cases at_two; exact field_under_itself _ _
      · rw [List.length_map, List.length_map, ← begins]; simp; omega
    · obtain ⟨y, rfl, less⟩ := named tu (List.mem_append_right _ member)
      exact fine rfl y less
  refine ⟨by simp [size, whole], ?_, ?_⟩
  · intro st member tu named
    rw [List.length_append]
    rcases List.mem_append.mp member with member | member
    · obtain ⟨y, is, less⟩ := loaded.inside st member tu named; exact ⟨y, is, by omega⟩
    · obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp member; exact names j st at_ tu named
  · intro x st at_
    by_cases is : x < sources.length
    · rw [List.getElem?_append_left is] at at_
      obtain ⟨type, known, right, unrolls⟩ := loaded.each x st at_
      refine ⟨type, by rw [List.getElem?_append_left (by omega)]; exact known, right, unrolls.trans (congrArg some (sub_put_same fun tu named => ?_))⟩
      obtain ⟨y, rfl, less⟩ := loaded.inside st (List.mem_of_getElem? at_) tu named
      exact (early (by omega)).2.symm
    · rw [List.getElem?_append_right (Nat.le_of_not_lt is)] at at_
      have few := (List.getElem?_eq_some_iff.mp at_).1
      refine ⟨._DEF (.REC closed) (x - sources.length), ?_, valid _ few, ?_⟩
      · rw [List.getElem?_append_right (by omega), size]; simp [group, List.getElem?_range few, closed]
      · have at_closed : closed[x - sources.length]? = some (sub_put (settled earlier) st) := by simp [closed, at_]
        simp only [unrolldt, unrollrt, List.getElem?_map, at_closed, Option.map_some, sub_subst, sub_put_put, Option.some.injEq]
        refine sub_put_same fun tu named => ?_
        obtain ⟨y, rfl, less⟩ := names _ _ at_ tu named
        simp only [Function.comp_def]
        by_cases first : y.toNat < earlier.length
        · rw [(early first).1, (early first).2]
          simp only [known_type, List.getElem?_eq_getElem first]
          exact subst_typeuse_recTus_deftype _ closed
        · have late : y.toNat - earlier.length < sts.length := by omega
          simp only [settled, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt first), known_type, List.getElem?_append_right (Nat.le_of_not_lt first), group, List.getElem?_map, List.getElem?_range late, Option.map_some]
          exact subst_typeuse_recTus_REC closed _ (by simpa [closed] using late)

theorem Loaded.expands {sources : List subtype} {all : List deftype} {x : Nat} {type : deftype} {final : Option Final} {supers : List typeuse} {ct : comptype} (loaded : Loaded sources all) (written : sources[x]? = some (.SUB final supers ct)) (known : all[x]? = some type) : expanddt type = some (comp_put (known_type all) ct) := by
  obtain ⟨_, is, _, unrolls⟩ := loaded.each _ _ written
  cases known.symm.trans is
  simp [expanddt, unrolls, sub_put, subtype.ct]
def members : type_ → List subtype | ⟨.REC sts⟩ => sts
/-- The types a module writes, one after the other. -/
def written_types (types : List type_) : List subtype := types.flatMap members
/-- These types, which stand from a place on among all that are written, are written rightly: each group names types up to its end. -/
def right_from (sources : List subtype) (place : Nat) : List type_ → Bool
  | [] => decide (place < 2 ^ 32)
  | t :: rest => (members t).zipIdx.all (fun (st, j) => well_written sources (place + (members t).length) (place + j) st) && right_from sources (place + (members t).length) rest
/-- All of a module's types are written rightly. -/
def types_right (types : List type_) : Bool := right_from (written_types types) 0 types

theorem right_few : ∀ {types : List type_} {place : Nat}, right_from sources place types = true → place < 2 ^ 32 := by
  intro types
  induction types with
  | nil => intro place check; exact of_decide_eq_true check
  | cons t rest ih =>
    intro place check
    simp only [right_from, Bool.and_eq_true] at check
    have := ih check.2; omega
/-- What comes after a type says nothing of it. -/
theorem written_among (check : well_written (sources ++ later) count place st = true) (before : place ≤ sources.length) : well_written sources count place st = true := by
  obtain ⟨final, supers, ct⟩ := st
  simp only [well_written, Bool.and_eq_true] at check ⊢
  refine ⟨check.1, List.all_eq_true.mpr fun tu member => ?_⟩
  have := List.all_eq_true.mp check.2 tu member
  unfold extends_ at this ⊢
  split at this
  · next y =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    rw [List.getElem?_append_left (by omega)] at this
    exact this
  · cases this
/-- The types a module is loaded with are the ones it writes. -/
theorem types_loaded {types : List type_} (check : types_right types = true) : Loaded (written_types types) (alloctypes types) := by
  suffices all : ∀ {types : List type_} {sources : List subtype} {earlier : List deftype}, right_from (sources ++ written_types types) sources.length types = true → Loaded sources earlier → Loaded (sources ++ written_types types) (alloctypes.go earlier types) by
    have := all (sources := []) check (earlier := []) ⟨rfl, by simp, by simp⟩
    cases types <;> simpa [alloctypes, written_types, alloctypes.go] using this
  intro types
  induction types with
  | nil => intro sources earlier _ loaded; simpa [written_types, alloctypes.go] using loaded
  | cons t rest ih =>
    intro sources earlier check loaded
    simp only [right_from, Bool.and_eq_true] at check
    obtain ⟨⟨sts⟩⟩ := t
    have whole : sources ++ written_types (⟨.REC sts⟩ :: rest) = (sources ++ sts) ++ written_types rest := by simp [written_types, members]
    rw [whole] at check ⊢
    have more := loaded.more (sts := sts) fun j st at_ => written_among (List.all_eq_true.mp check.1 (st, j) (List.mem_zipIdx_iff_getElem?.mpr at_)) (by
      have := (List.getElem?_eq_some_iff.mp at_).1; simp; omega)
    have few := right_few check.2
    have := ih (by simpa [members] using check.2) more
    simp only [alloctypes.go]
    rw [group_is (by rw [loaded.size]; simpa [members] using few) fun st member => by
      have := more.inside st (List.mem_append_right _ member); rwa [List.length_append, ← loaded.size] at this]
    exact this
rests_on types_loaded
end Language.Wasm
