/- Two linked instances as the one instance they are joined to: where each number of theirs has its place in it, their functions stand there as the
   functions of one module, and all that is told of a loaded module is told of it. -/
import started
import leaving
import joined_runs
import joined_types
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false

/-- A number no list has an item at. -/
def NOWHERE : UInt32 := 4294967295
/-- What a number of one sort becomes: one of the imported has the place it is given, and the instance's own stand in a row from another place on. -/
def new_number (given : Nat → Option UInt32) (imported own there : Nat) (x : UInt32) : UInt32 :=
  if x.toNat < imported then (given x.toNat).getD NOWHERE else if x.toNat < imported + own then UInt32.ofNat (there + (x.toNat - imported)) else NOWHERE
theorem new_number_leads {β : Type} {all home : Array β} {given : Nat → Option UInt32} {imported own there : Nat} (size : all.size = imported + own) (few : home.size ≤ NOWHERE.toNat)
    (brought : ∀ x < imported, ∃ y, given x = some y ∧ home[y.toNat]? = all[x]?) (stands : ∀ i < own, home[there + i]? = all[imported + i]?) (x : UInt32) :
    home[(new_number given imported own there x).toNat]? = all[x.toNat]? := by
  unfold new_number
  split
  · next inside => obtain ⟨y, is, same⟩ := brought _ inside; rw [is]; exact same
  · next outside =>
    split
    · next inside =>
      have same := stands (x.toNat - imported) (by omega)
      rw [show imported + (x.toNat - imported) = x.toNat by omega] at same
      have there_ : there + (x.toNat - imported) < home.size := (Array.getElem?_eq_some_iff.mp (same.trans (Array.getElem?_eq_getElem (by omega)))).1
      have little : NOWHERE.toNat < 2 ^ 32 := by decide
      have below := Nat.lt_trans (Nat.lt_of_lt_of_le there_ few) little
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt below]; exact same
    · rw [Array.getElem?_eq_none_iff.mpr few, Array.getElem?_eq_none_iff.mpr (by omega)]
/-- An instance's own stand in a row, wherever it begins. -/
theorem row_stands {taken front back : List Nat} {from_ own n there : Nat} (count : n = taken.length) (stands : there = front.length) (i : Nat) (inside : i < own) : (front ++ places_after from_ own ++ back).toArray[there + i]? = (taken ++ places_after from_ own).toArray[n + i]? := by
  subst count stands
  simp only [List.getElem?_toArray]
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa [places_after] using inside)]
/-- What an instance names of one sort: what it was given, and its own in a row. Where the joined instance has its own in a row as well, with others before and behind them, the new numbers stand for the same. -/
theorem row_leads {taken front back : List Nat} {given : Nat → Option UInt32} {from_ own there : Nat} (stands : there = front.length) (few : (front ++ places_after from_ own ++ back).length ≤ NOWHERE.toNat)
    (brought : ((List.range taken.length).all fun x => match given x with | some y => decide ((front ++ places_after from_ own ++ back)[y.toNat]? = taken[x]?) | none => false) = true) (x : UInt32) :
    (front ++ places_after from_ own ++ back).toArray[(new_number given taken.length own there x).toNat]? = (taken ++ places_after from_ own).toArray[x.toNat]? := by
  subst stands
  refine new_number_leads (by simp [places_after]) (by simpa using few) (fun x inside => ?_) (row_stands rfl rfl) x
  have := List.all_eq_true.mp brought x (List.mem_range.mpr inside)
  split at this
  · next y is => exact ⟨y, is, by simpa [List.getElem?_append_left inside] using this⟩
  · cases this
open Classical in
/-- Two instances are read in the one they are joined to, any other where it is. -/
noncomputable def two_ways (one other home : moduleinst) (r₁ r₂ : Renumbering) (m : moduleinst) : Way := if m = one then ⟨r₁, home⟩ else if m = other then ⟨r₂, home⟩ else ⟨{}, m⟩
theorem two_ways_first {one other home : moduleinst} {r₁ r₂ : Renumbering} : two_ways one other home r₁ r₂ one = ⟨r₁, home⟩ := ite_eq_left rfl
theorem two_ways_second {one other home : moduleinst} {r₁ r₂ : Renumbering} (apart : other ≠ one) : two_ways one other home r₁ r₂ other = ⟨r₂, home⟩ := (ite_eq_right apart).trans (ite_eq_left rfl)
theorem two_ways_else {one other home m : moduleinst} {r₁ r₂ : Renumbering} (first : m ≠ one) (second : m ≠ other) : two_ways one other home r₁ r₂ m = ⟨{}, m⟩ := (ite_eq_right first).trans (ite_eq_right second)
theorem two_ways_lead {one other home : moduleinst} {r₁ r₂ : Renumbering} (first : Way.Leads ⟨r₁, home⟩ one) (second : Way.Leads ⟨r₂, home⟩ other) (m : moduleinst) : (two_ways one other home r₁ r₂ m).Leads m := by
  unfold two_ways
  split
  · next is => exact is ▸ first
  · split
    · next is => exact is ▸ second
    · exact Way.stays m
/-- A function with an instance's new numbers, as it stands where that instance is moved to. -/
def renumbered (ways : moduleinst → Way) (r : Renumbering) (f : func) : func := ⟨r.type f.typeidx_, f.locals.map fun one => ⟨r.value one.t⟩, Renumbering.code ways r f.body⟩

variable {s s' : store} {m one other home : moduleinst} {module library program joined : module_} {imported : Nat} {ways : moduleinst → Way} {r₁ r₂ : Renumbering}
/-- An instance stands in each later store that keeps the functions. -/
theorem Installation.later (is : Installation s m module imported) (kept : ∀ {address : Nat} {f : funcinst}, s.FUNCS[address]? = some f → s'.FUNCS[address]? = some f) : Installation s' m module imported where
  typed := is.typed
  function low at_ := by obtain ⟨address, type, there, stands, typed⟩ := is.function low at_; exact ⟨address, type, there, kept stands, typed⟩
/-- One function of an instance, where the instance is moved to. -/
theorem Installation.moved_to {f : func} {place x : Nat} (is : Installation s m module imported) (way : ways m = ⟨r, home⟩) (leads : (ways m).Leads m) (low : imported ≤ x) (at_ : module.funcs[x - imported]? = some f) (same : home.FUNCS[place]? = m.FUNCS[x]?) :
    ∃ address type, home.FUNCS[place]? = some address ∧ (movedStore ways s).FUNCS[address]? = some ⟨type, home, .wasm (renumbered ways r f)⟩ ∧ home.TYPES[(renumbered ways r f).typeidx_.toNat]? = some type := by
  obtain ⟨address, type, there, stands, typed⟩ := is.function low at_
  refine ⟨address, type, same.trans there, ?_, ?_⟩
  · simp only [movedStore, Array.getElem?_map, stands, Option.map_some, moved, way]; rfl
  · have := leads.types f.typeidx_
    rw [way] at this; exact this.trans typed
/-- A program and the library it is linked with stand in the instance they are joined to as one module. -/
theorem linked_installs {n₁ n₂ : Nat} (library_is : Installation s one library n₁) (program_is : Installation s other program n₂) (way₁ : ways one = ⟨r₁, home⟩) (way₂ : ways other = ⟨r₂, home⟩) (leads₁ : (ways one).Leads one) (leads₂ : (ways other).Leads other)
    (typed : Loaded (written_types joined.types) home.TYPES.toList) (functions : joined.funcs = library.funcs.map (renumbered ways r₁) ++ program.funcs.map (renumbered ways r₂))
    (first : ∀ i < library.funcs.length, home.FUNCS[imported + i]? = one.FUNCS[n₁ + i]?) (second : ∀ i < program.funcs.length, home.FUNCS[imported + library.funcs.length + i]? = other.FUNCS[n₂ + i]?) :
    Installation (movedStore ways s) home joined imported where
  typed := typed
  function {x f} low at_ := by
    rw [functions] at at_
    rw [List.getElem?_append] at at_
    split at at_
    · next inside =>
      have is := at_
      rw [List.getElem?_map] at is
      obtain ⟨g, there, rfl⟩ := Option.map_eq_some_iff.mp is
      simp only [List.length_map] at inside
      have same := first _ inside
      rw [show imported + (x - imported) = x by omega] at same
      exact library_is.moved_to way₁ leads₁ (x := n₁ + (x - imported)) (by omega) (by rw [Nat.add_sub_cancel_left]; exact there) same
    · next outside =>
      have is := at_
      rw [List.getElem?_map] at is
      obtain ⟨g, there, rfl⟩ := Option.map_eq_some_iff.mp is
      simp only [List.length_map] at outside there
      have few := (List.getElem?_eq_some_iff.mp there).1
      have same := second _ few
      rw [show imported + library.funcs.length + (x - imported - library.funcs.length) = x by omega] at same
      exact program_is.moved_to way₂ leads₂ (x := n₂ + (x - imported - library.funcs.length)) (by omega) (by rw [Nat.add_sub_cancel_left]; exact there) same
rests_on linked_installs
/-- A module whose code names each function it hands on to adds only such functions. -/
theorem direct_left {s other : store} {module : module_} {eas : List externaddr} {left : Leavings} (before : Direct s) (check : module.funcs.all (direct ·.body) = true) : Direct ((unseen_of s module eas).store other module left) := by
  intro a f body found code
  simp only [Unseen.store, unseen_of, Array.getElem?_append] at found
  split at found
  · exact before a f body found code
  · simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_zip_eq_some, Option.map_eq_some_iff] at found
    obtain ⟨⟨type, own⟩, ⟨_, one, is, rfl⟩, rfl⟩ := found
    cases code
    exact List.all_eq_true.mp check _ (List.mem_of_getElem? is)
theorem direct_hosted {given : List funcinst} (host : ∀ f ∈ given, f.CODE = .host ()) : Direct (hosted given) := fun _ f _ found code => by
  have is := host f (List.mem_of_getElem? ((List.getElem?_toArray ..).symm.trans found))
  rw [is] at code; cases code
rests_on direct_left
rests_on direct_hosted
end Language.Wasm
