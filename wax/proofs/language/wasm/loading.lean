/- What stands in a loaded module's store and what its types are, told from what the module writes: no type is unrolled and no memory is filled for it. -/
import halves
import leaving
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false

variable {s : store} {module : module_} {eas : List externaddr} {left : Leavings}
theorem types_left (types : types_right module.types = true) : ((unseen_of s module eas).module s module eas).TYPES = (alloctypes module.types).toArray :=
  congrArg List.toArray (types_all types)

/-! ### Types that differ as they are written -/

/-- The same of the type written at a place. -/
def written_mark (sources : Nat → Option subtype) (spots : Nat → Option (Nat × Nat)) : Nat → Nat → List Nat
  | 0, _ => []
  | depth + 1, x => match sources x, spots x with
    | some written, some (count, place) => count :: place :: sub_mark (fun | ._IDX y => written_mark sources spots depth y.toNat | _ => []) written
    | _, _ => []
def written_spots (types : List type_) : List (Nat × Nat) := types.flatMap fun type => (List.range (members type).length).map ((members type).length, ·)
theorem spots_loaded (types : List type_) : (alloctypes types).map spot = written_spots types := by
  have all : ∀ {types : List type_} {earlier : List deftype}, (alloctypes.go earlier types).map spot = earlier.map spot ++ written_spots types := by
    intro types
    induction types with
    | nil => intro earlier; simp [alloctypes.go, written_spots]
    | cons type rest ih =>
      intro earlier
      obtain ⟨⟨sts⟩⟩ := type
      simp only [alloctypes.go, ih, all_substituted, List.map_append, List.append_assoc]
      simp [written_spots, members, rolldt, rollrt, spot, subst_all_deftype, subst_deftype, subst_rectype, Function.comp_def]
  cases types with
  | nil => rfl
  | cons type rest => exact all (earlier := [])

theorem field_mark_put {of of' : typeuse → List Nat} {put : typeuse → typeuse} {field : fieldtype} (same : ∀ type ∈ field_names field, of (put type) = of' type) : field_mark of (field_put put field) = field_mark of' field := by
  obtain ⟨writes, kept⟩ := field
  cases kept with
  | packtype => rfl
  | valtype v =>
    cases v with
    | reftype r => obtain ⟨null, held⟩ := r; cases held with
      | abs => rfl
      | typeuse type => simp only [field_put, kept_put, val_put, ref_put, heap_put, field_mark, same type (by simp [field_names, val_names, heap_names])]
    | numtype n => rcases n with ⟨_ | _⟩ | _ <;> rfl
    | vectype => rfl
    | BOT => rfl
theorem sub_mark_put {of of' : typeuse → List Nat} {put : typeuse → typeuse} {written : subtype} (same : ∀ type ∈ sub_names written, of (put type) = of' type) : sub_mark of (sub_put put written) = sub_mark of' written := by
  obtain ⟨final, supers, ct⟩ := written
  cases ct with
  | STRUCT fields =>
    simp only [sub_put, comp_put, sub_mark, List.length_map, List.flatMap_map]
    simp only [List.flatMap_def]
    refine congrArg _ (congrArg _ ?_)
    exact congrArg List.flatten (List.map_congr_left fun field member => field_mark_put fun type inside => same type (List.mem_append_right _ (List.mem_flatMap.mpr ⟨field, member, inside⟩)))
  | _ => rfl
theorem marks_written {sources : List subtype} {all : List deftype} {spots : List (Nat × Nat)} (loaded : Loaded sources all) (spots_are : all.map spot = spots) :
    ∀ (depth : Nat) {x : Nat} {type : deftype}, all[x]? = some type → written_mark (sources[·]?) (spots[·]?) depth x = mark depth type
  | 0, _, _, _ => rfl
  | depth + 1, x, type, known => by
    have few := (List.getElem?_eq_some_iff.mp known).1
    have at_source := List.getElem?_eq_getElem (loaded.size ▸ few)
    obtain ⟨_, is, _, unrolls⟩ := loaded.each _ _ at_source
    cases known.symm.trans is
    have at_spot : spots[x]? = some (spot type) := by rw [← spots_are, List.getElem?_map, known]; rfl
    simp only [written_mark, mark, at_source, at_spot, unrolls]
    refine congrArg _ (congrArg _ (sub_mark_put fun tu named => ?_).symm)
    obtain ⟨y, rfl, less⟩ := loaded.inside _ (List.mem_of_getElem? at_source) tu named
    have there := List.getElem?_eq_getElem (l := all) (loaded.size ▸ less)
    simp only [known_type, there]
    exact (marks_written loaded spots_are depth there).symm

/-- A mark in a few bits: types that differ in it differ. -/
def outline (mark : List Nat) : Nat := mark.foldl (fun all one => (all * 31 + one) % 65536) 0
/-- The types of a half's objects and texts are written otherwise than the types whose structs nobody writes. -/
noncomputable def separated_written (types : List type_) (places : Places) : Bool :=
  let mark := fun place : typeidx => written_mark (placed (written_types types)) (placed (written_spots types)) 2 place.toNat
  let frozen := frozenOf places.cases places.closing places.closures places.boxes
  let outlines := marked (frozen.map fun other => outline (mark other))
  (places.classes.items.map (·.2.place) ++ places.lists.map (·.2.place) ++ places.spelling.toList.map (·.place)).all fun place =>
    !outlines.testBit (outline (mark place)) || frozen.all fun other => mark place != mark other
theorem separated_types {written : List type_} {places : Places} (types : types_right written = true) (check : separated_written written places = true) : separated (alloctypes written).toArray places = true := by
  refine List.all_eq_true.mpr fun place inside => List.all_eq_true.mpr fun other member => ?_
  have differ := List.all_eq_true.mp check place inside
  have marks {x : Nat} {type : deftype} := marks_written (types_loaded types) (spots_loaded written) 2 (x := x) (type := type)
  simp only [List.getElem?_toArray]
  split
  · next one two at_one at_two =>
    simp only [placed, Index.at_is, Bool.or_eq_true, Bool.not_eq_true', marked_is, decide_eq_false_iff_not, List.all_eq_true] at differ
    rw [← marks at_one, ← marks at_two]
    rcases differ with differ | differ
    · exact bne_iff_ne.mpr fun same => differ (List.mem_map.mpr ⟨other, member, by rw [same]⟩)
    · exact differ other member
  · rfl
theorem separated_left {places : Places} (types : types_right module.types = true) (check : separated_written module.types places = true) : separated ((unseen_of s module eas).module s module eas).TYPES places = true := by
  rw [types_left types]; exact separated_types types check
rests_on separated_left

/-! ### What its host gave it, its first tag and its memory -/

/-- The functions that were there stand where they stood. -/
theorem host_left {one : funcinst} {address : Nat} (there : s.FUNCS[address]? = some one) : ((unseen_of s module eas).store s module left).FUNCS[address]? = some one := by
  obtain ⟨few, is⟩ := Array.getElem?_eq_some_iff.mp there
  simp only [Unseen.store, unseen_of]
  rw [Array.getElem?_append_left few]; exact there
/-- The module's first tag throws what its type takes. -/
theorem tag_left {q : typeidx} (types : types_right module.types = true) (none_ : s.TAGS = #[]) (ours : tagsxa eas = []) (first : module.tags.head? = some ⟨._IDX q⟩) (inside : q.toNat < (written_types module.types).length) :
    (tag_z ((unseen_of s module eas).store s module left, ⟨#[], (unseen_of s module eas).module s module eas⟩) 0).bind (as_deftype ·.TYPE) = ((unseen_of s module eas).module s module eas).TYPES[q.toNat]? := by
  rw [types_left types, List.getElem?_toArray]
  obtain ⟨more, is⟩ := List.head?_eq_some_iff.mp first
  have few : q.toNat < (alloctypes module.types).length := (types_loaded types).size ▸ inside
  simp only [tag_z, Unseen.store, Unseen.module, Unseen.bare, unseen_of, none_, ours, is]
  simp [places_after, List.range_succ_eq_map, subst_all_tagtype, subst_tagtype, subst_typeuse, typeuse.toTypevar?, named_by, List.getElem?_eq_getElem few, as_deftype]
  rw [subst_typevar_idxVars_hit q _ _ (by simpa using few) (by simp)]
  simp [List.getElem?_eq_getElem few]
rests_on tag_left
/-- The module's memory is there, as large as it is written. -/
theorem memory_left (none_ : s.MEMS = #[]) (ours : memsxa eas = [])
    (check : (module.mems.head?.any fun mem => decide (mem.memtype_.at_ = .I32) && decide (mem.memtype_.lim.min.toNat ≤ 65536)) = true) :
    memory_there ((unseen_of s module eas).store s module left) ((unseen_of s module eas).module s module eas) = true := by
  obtain ⟨mem, first, little⟩ : ∃ mem, module.mems.head? = some mem ∧ (decide (mem.memtype_.at_ = .I32) && decide (mem.memtype_.lim.min.toNat ≤ 65536)) = true := by
    cases first : module.mems.head? with
    | none => rw [first] at check; cases check
    | some mem => rw [first] at check; exact ⟨mem, rfl, check⟩
  obtain ⟨more, is⟩ := List.head?_eq_some_iff.mp first
  have size (n : Nat) : (mkZeroBytes n).size = n := by have := congrArg List.length (zeros n); simpa using this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at little
  have pages : mem.memtype_.lim.min.toNat * 64 * Ki = mem.memtype_.lim.min.toNat * Language.Host.page := by rw [Nat.mul_assoc]; rfl
  have positive : 0 < Language.Host.page := by decide
  simp [memory_there, Unseen.store, Unseen.module, Unseen.bare, unseen_of, none_, ours, is, places_after, List.range_succ_eq_map, memory_made, size, pages, little.1, Nat.mul_div_cancel _ positive, little.2]
rests_on memory_left
end Language.Wasm
