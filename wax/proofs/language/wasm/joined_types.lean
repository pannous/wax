/- Types that two modules write alike are one type once both are loaded: a group is what its types name, so where a second module writes a group with other
   numbers, and those stand for the same types, wasm holds the two groups to be one. -/
import loading
import renumbered
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false

theorem types_go (types : List type_) : ∀ earlier : List deftype, ∃ more, alloctypes.go earlier types = earlier ++ more := by
  induction types with
  | nil => intro earlier; exact ⟨[], by simp [alloctypes.go]⟩
  | cons t rest ih =>
    intro earlier
    simp only [alloctypes.go]
    obtain ⟨more, is⟩ := ih (earlier ++ subst_all_deftypes (rolldt (UInt32.ofNat earlier.length) t.rectype_) (earlier.map .deftype))
    exact ⟨_, is.trans (List.append_assoc ..)⟩

/-- A type stands at this place of a group of so many: all of them do, and the type is the group closed over what stands before it. -/
structure InGroup (sources : List subtype) (spots : List (Nat × Nat)) (all : List deftype) (x count place : Nat) : Prop where
  inside : place < count
  after : place ≤ x
  others : ∀ j < count, spots[x - place + j]? = some (count, j)
  is : all[x]? = some (._DEF (.REC (((sources.drop (x - place)).take count).map (sub_put (settled (all.take (x - place)))))) place)
theorem groups_from : ∀ {types : List type_} {sources : List subtype} {earlier : List deftype}, right_from (sources ++ written_types types) sources.length types = true → Loaded sources earlier → ∀ {x count place : Nat}, (written_spots types)[x]? = some (count, place) →
    place < count ∧ place ≤ x ∧ (∀ j < count, (written_spots types)[x - place + j]? = some (count, j)) ∧
      (alloctypes.go earlier types)[earlier.length + x]? = some (._DEF (.REC ((((written_types types).drop (x - place)).take count).map (sub_put (settled ((alloctypes.go earlier types).take (earlier.length + (x - place))))))) place) := by
  intro types
  induction types with
  | nil => intro _ _ _ _ _ _ _ is; simp [written_spots] at is
  | cons t rest ih =>
    intro sources earlier check loaded x count place is
    simp only [right_from, Bool.and_eq_true] at check
    obtain ⟨⟨sts⟩⟩ := t
    have whole : sources ++ written_types (⟨.REC sts⟩ :: rest) = (sources ++ sts) ++ written_types rest := by simp [written_types, members]
    rw [whole] at check
    have more := loaded.more (sts := sts) fun j st at_ => written_among (List.all_eq_true.mp check.1 (st, j) (List.mem_zipIdx_iff_getElem?.mpr at_)) (by
      have := (List.getElem?_eq_some_iff.mp at_).1; simp; omega)
    have few := right_few check.2
    have spots : written_spots (⟨.REC sts⟩ :: rest) = (List.range sts.length).map (sts.length, ·) ++ written_spots rest := by simp [written_spots, members]
    have types_are : written_types (⟨.REC sts⟩ :: rest) = sts ++ written_types rest := by simp [written_types, members]
    have gone : alloctypes.go earlier (⟨.REC sts⟩ :: rest) = alloctypes.go (earlier ++ group earlier sts) rest := by
      simp only [alloctypes.go]
      rw [group_is (by rw [loaded.size]; simpa [members] using few) fun st member => by
        have := more.inside st (List.mem_append_right _ member); rwa [List.length_append, ← loaded.size] at this]
    have long : (group earlier sts).length = sts.length := by simp [group]
    rw [spots] at is ⊢
    rw [gone, types_are]
    by_cases first : x < sts.length
    · rw [List.getElem?_append_left (by simpa using first), List.getElem?_map, List.getElem?_range first] at is
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at is
      obtain ⟨rfl, rfl⟩ := is
      obtain ⟨later, goes⟩ := types_go rest (earlier ++ group earlier sts)
      refine ⟨first, Nat.le_refl _, fun j less => ?_, ?_⟩
      · rw [Nat.sub_self, Nat.zero_add, List.getElem?_append_left (by simpa using less)]; simp [List.getElem?_range less]
      · rw [goes, Nat.sub_self, Nat.add_zero, List.append_assoc, List.take_left, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [long]; exact first), List.drop_zero, List.take_left]
        simp [group, List.getElem?_range first]
    · have past := Nat.le_of_not_lt first
      rw [List.getElem?_append_right (by simpa using past)] at is
      simp only [List.length_map, List.length_range] at is
      obtain ⟨inside, after, others, is⟩ := ih (by simpa [members] using check.2) more is
      have shift : x - place = sts.length + (x - sts.length - place) := by omega
      refine ⟨inside, by omega, fun j less => ?_, ?_⟩
      · rw [List.getElem?_append_right (by simp; omega)]
        simpa [show x - place + j - sts.length = x - sts.length - place + j by omega] using others j less
      · rw [List.length_append, long, show earlier.length + sts.length + (x - sts.length) = earlier.length + x by omega, show earlier.length + sts.length + (x - sts.length - place) = earlier.length + (x - place) by omega] at is
        rw [is, shift, ← List.drop_drop, List.drop_left]
theorem group_at {types : List type_} (check : types_right types = true) {x count place : Nat} (is : (written_spots types)[x]? = some (count, place)) : InGroup (written_types types) (written_spots types) (alloctypes types) x count place := by
  have goes : alloctypes types = alloctypes.go [] types := by cases types <;> simp [alloctypes, alloctypes.go]
  obtain ⟨inside, after, others, is⟩ := groups_from (sources := []) (earlier := []) check ⟨rfl, by simp, by simp⟩ is
  simp only [List.length_nil, Nat.zero_add, ← goes] at is
  exact ⟨inside, after, others, is⟩

/-- The group of a type is at another place of a second module as it is at this one of the first, and what the type names is in it or before it in both. -/
def grouped_alike (place : typeidx → typeidx) (sources : Nat → Option subtype) (spots spots' : Nat → Option (Nat × Nat)) (x : Nat) : Bool := match spots x, sources x with
  | some (count, i), some written =>
    let start := (place (UInt32.ofNat (x - i))).toNat
    decide ((place (UInt32.ofNat x)).toNat = start + i) && decide (spots' (start + i) = some (count, i)) &&
      (sub_names written).all fun
        | ._IDX y => if x - i ≤ y.toNat then decide ((place y).toNat = start + (y.toNat - (x - i))) else decide ((place y).toNat < start)
        | _ => false
  | _, _ => false
/-- The types a second module has at the places given, and those of the first with the numbers it has there. -/
def written_there (place : typeidx → typeidx) (sources' : Nat → Option subtype) (count : Nat) : List (Option subtype) := (List.range count).map fun x => sources' (place (UInt32.ofNat x)).toNat
def written_anew (place : typeidx → typeidx) (sources : Nat → Option subtype) (count : Nat) : List (Option subtype) := (List.range count).map fun x => (sources x).map (sub_put (Renumbering.use { type := place }))
/-- Where the second module writes all types of the first so, those of both are the same once they are loaded. -/
theorem types_alike {types types' : List type_} {place : typeidx → typeidx} (check : types_right types = true) (check' : types_right types' = true)
    (alike : (List.range (written_types types).length).all (grouped_alike place ((written_types types)[·]?) ((written_spots types)[·]?) ((written_spots types')[·]?)) = true)
    (same : written_there place ((written_types types')[·]?) (written_types types).length = written_anew place ((written_types types)[·]?) (written_types types).length) :
    ∀ x : typeidx, x.toNat < (written_types types).length → (alloctypes types')[(place x).toNat]? = (alloctypes types)[x.toNat]? := by
  have loaded := types_loaded check
  suffices all : ∀ (n : Nat), n < (written_types types).length → (alloctypes types')[(place (UInt32.ofNat n)).toNat]? = (alloctypes types)[n]? from fun x few => by simpa using all x.toNat few
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro few
    have each {k : Nat} (less : k < (written_types types).length) := List.all_eq_true.mp alike k (List.mem_range.mpr less)
    have written_at {k : Nat} (less : k < (written_types types).length) := List.map_inj_left.mp same k (List.mem_range.mpr less)
    have here := each few
    unfold grouped_alike at here
    split at here
    case h_2 => cases here
    next count i written spot source =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at here
    obtain ⟨⟨stands, spot'⟩, _⟩ := here
    have one := group_at check spot
    have other := group_at check' spot'
    rw [stands, other.is, one.is]
    generalize begins : (place (UInt32.ofNat (n - i))).toNat = start at *
    simp only [Nat.add_sub_cancel]
    congr 3
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_map]
    by_cases less : j < count
    · rw [List.getElem?_take_of_lt less, List.getElem?_take_of_lt less, List.getElem?_drop, List.getElem?_drop]
      have spot_j := one.others j less
      have there : n - i + j < (written_types types).length := by
        have size : (written_spots types).length = (written_types types).length := by rw [← spots_loaded, List.length_map, loaded.size]
        rw [← size]; exact (List.getElem?_eq_some_iff.mp spot_j).1
      have right := each there
      unfold grouped_alike at right
      dsimp only at right
      rw [spot_j] at right
      split at right
      case h_2 => cases right
      next count' j' written' alike_ source' =>
      cases alike_
      simp only [Nat.add_sub_cancel, begins, Bool.and_eq_true, decide_eq_true_eq] at right
      obtain ⟨⟨at_, _⟩, names⟩ := right
      have written_there := written_at there
      dsimp only at written_there
      rw [at_, source', Option.map_some] at written_there
      rw [written_there, source']
      simp only [Option.map_some, Option.some.injEq, sub_put_put]
      refine sub_put_same fun tu named => ?_
      have := List.all_eq_true.mp names tu named
      split at this
      case h_2 => cases this
      next y =>
      have size : start ≤ (alloctypes types').length := by have := (List.getElem?_eq_some_iff.mp other.is).1; omega
      simp only [Function.comp_def, Renumbering.use, settled]
      split at this
      · next late =>
        have at_ := of_decide_eq_true this
        rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
        have size' : n - i ≤ (alloctypes types).length := by have := (List.getElem?_eq_some_iff.mp one.is).1; omega
        simp only [List.length_take, Nat.min_eq_left size, Nat.min_eq_left size', at_, Nat.add_sub_cancel_left]
      · next early =>
        have before := of_decide_eq_true this
        have early := Nat.lt_of_not_le early
        have same := ih y.toNat (by omega) (by omega)
        rw [UInt32.ofNat_toNat] at same
        rw [List.getElem?_take_of_lt before, List.getElem?_take_of_lt early, same, List.getElem?_eq_getElem (by rw [loaded.size]; omega)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]; rfl
end Language.Wasm
