/- Two linked instances as the one instance they are joined to: where each number of theirs has its place in it, their functions stand there as the
   functions of one module, and all that is told of a loaded module is told of it. -/
import started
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
end Language.Wasm
