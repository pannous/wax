/- The names a written block gives its cases, wherever its record stands. -/
import block_names
namespace Language.Kernel
open Language.Forms
variable {objects others : List Object} {called : String → Prop}

/-- Every item listed is so. -/
def Lists (objects : List Object) (says : Value → Prop) (value : Value) : Prop := ∃ list all, value = .object list ∧ objects[list]? = some (.list all) ∧ ∀ item ∈ all, says item
/-- The case's name is so. -/
def CaseCalled (called : String → Prop) (objects : List Object) (case : Value) : Prop := ∃ address name y, case = .object address ∧ objects[address]? = some (.record "WrittenCase" [("name", .text name), ("type", y)]) ∧ called name
def TypeCalled (called : String → Prop) (objects : List Object) (type : Value) : Prop := ∃ address label x cases, type = .object address ∧ objects[address]? = some (.record "BlockType" [("name", label), ("type", x), ("cases", cases)]) ∧ Lists objects (CaseCalled called objects) cases
/-- Every case written with the block has a name that is so. -/
def BlockCalled (called : String → Prop) (objects : List Object) (written : Value) : Prop := ∃ address levels parameters types, written = .object address ∧ objects[address]? = some (.record "InductiveBlock" [("levels", levels), ("parameters", parameters), ("types", types)]) ∧ Lists objects (TypeCalled called objects) types

/-- What is so of every case's name may be said with less. -/
theorem BlockCalled.fits {called' : String → Prop} {written : Value} (h : BlockCalled called objects written) (more : ∀ name, called name → called' name) : BlockCalled called' objects written :=
  let ⟨address, l, p, types, is, there, list, all, a, b, each⟩ := h
  ⟨address, l, p, types, is, there, list, all, a, b, fun type among => let ⟨address, label, x, cases, is, there, list, all, a, b, each⟩ := each type among
    ⟨address, label, x, cases, is, there, list, all, a, b, fun case among => let ⟨address, name, y, is, there, told⟩ := each case among; ⟨address, name, y, is, there, more name told⟩⟩⟩
theorem Lists.seen {says says' : Value → Prop} {value : Value} (sees : Sees objects others) (h : Lists objects says value) (each : ∀ item, says item → says' item) : Lists others says' value :=
  let ⟨list, all, is, there, told⟩ := h; ⟨list, all, is, sees there (by nofun), fun item among => each item (told item among)⟩
theorem CaseCalled.seen {value : Value} (sees : Sees objects others) (h : CaseCalled called objects value) : CaseCalled called others value :=
  let ⟨address, name, y, is, there, told⟩ := h; ⟨address, name, y, is, sees there (by nofun), told⟩
theorem TypeCalled.seen {value : Value} (sees : Sees objects others) (h : TypeCalled called objects value) : TypeCalled called others value :=
  let ⟨address, label, x, cases, is, there, told⟩ := h; ⟨address, label, x, cases, is, sees there (by nofun), told.seen sees fun _ => CaseCalled.seen sees⟩
theorem BlockCalled.seen {value : Value} (sees : Sees objects others) (h : BlockCalled called objects value) : BlockCalled called others value :=
  let ⟨address, l, p, types, is, there, told⟩ := h; ⟨address, l, p, types, is, sees there (by nofun), told.seen sees fun _ => TypeCalled.seen sees⟩

/-- What is so of the names of all cases is so of each. -/
theorem BlockCalled.each {written : Value} {name : String} (h : BlockCalled called objects written) (is : BlockCase objects written name) : called name := by
  obtain ⟨_, _, _, _, rfl, a, _, _, rfl, b, _, among, _, _, _, _, _, _, _, rfl, c, d, among', e⟩ := is
  obtain ⟨_, _, _, _, ⟨⟩, a', _, _, is, b', all⟩ := h
  cases a.symm.trans a'; cases is; cases b.symm.trans b'
  obtain ⟨_, _, _, _, ⟨⟩, c', _, _, is, d', all⟩ := all _ among
  cases c.symm.trans c'; cases is; cases d.symm.trans d'
  obtain ⟨_, _, _, ⟨⟩, e', told⟩ := all _ among'
  cases e.symm.trans e'; exact told
rests_on BlockCalled.each
end Language.Kernel
