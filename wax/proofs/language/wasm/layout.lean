/- A store that two halves of a program share: the program that is run, and the runtime that keeps its big ints and is wax of the same
   module. Each has objects, arrays and globals of its own, and what one half does leaves the other's as they are. -/
import texts
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false

/-- The type here is one whose structs are written: an object's or a text's. -/
def Changing (classes : List (String × Class)) (lists : List (Ty × Listing)) (spelling : Option Listing) (place : typeidx) : Prop :=
  (∃ object, holder classes lists object = some place) ∨ ∃ made, spelling = some made ∧ made.place = place
/-- What a module's types are for: the structs of its cases, classes, lists, texts, functions as values and boxes; `Heap` says each. -/
structure Layout where
  spelling : Option Listing
  cases : List (String × Shape)
  classes : List (String × Class)
  lists : List (Ty × Listing)
  types : typeidx → Option deftype
  closing : Option typeidx
  base : u32
  boxes : List (Ty × typeidx)
  memory : memaddr
  start : Array datainst
  /-- The tag its raises throw by. -/
  tag : tagaddr
  /-- The types whose structs nobody writes: those of cases, functions as values and boxes. -/
  frozen : List typeidx
  separate {place other : typeidx} {type : deftype} : Changing classes lists spelling place → types place = some type → other ∈ frozen → types other ≠ some type

/-- A text: its struct, of the type the module's texts have, and the array of its bytes, neither an object's. -/
def Layout.spells (layout : Layout) (s : Memory) (v : val) (t : String) : Prop := ∃ address type array start size more held, v = .ref (.REF_STRUCT_ADDR address) ∧
  s.STRUCTS[address]? = some ⟨type, text_fields array start size more⟩ ∧ size.toNat = t.toUTF8.size ∧ start.toNat + size.toNat ≤ 2 ^ 32 ∧
  s.ARRAYS[array]? = some held ∧ (∀ (i : Nat) (b : byte), t.toUTF8.toList[i]? = some b → held.FIELDS[start.toNat + i]? = some (.pack (.PACK .I8 (UInt64.ofNat b.toNat)))) ∧
  (∀ entry ∈ s.placed ++ s.others, entry.1 ≠ address) ∧ (∀ other ∈ s.arrays ++ s.otherArrays, other ≠ array) ∧
  ∀ made, layout.spelling = some made → layout.types made.place = some type

/-- What is one half's own: its globals, and which functions it has as values. -/
structure Layout.Side (layout : Layout) where
  closures : List (String × Closure)
  known : ∀ place ∈ frozenOf layout.cases layout.closing closures layout.boxes, place ∈ layout.frozen
  constants : List Constant
  shared : List (String × Shared)
  constant_two : ∀ c ∈ constants, c.held ≠ c.filled
  constants_two : ∀ c ∈ constants, ∀ c' ∈ constants, c = c' ∨ (c.held ≠ c'.held ∧ c.held ≠ c'.filled ∧ c.filled ≠ c'.held ∧ c.filled ≠ c'.filled)
  shared_apart : ∀ entry ∈ shared, ∀ other ∈ shared, entry.1 ≠ other.1 → ∀ address ∈ entry.2.places, address ∉ other.2.places
  shared_two : ∀ entry ∈ shared, entry.2.filled ≠ some entry.2.held
  constants_apart : ∀ entry ∈ shared, ∀ address ∈ entry.2.places, ∀ c ∈ constants, address ≠ c.held ∧ address ≠ c.filled
/-- This global is one of them. -/
def Layout.Side.has {layout : Layout} (side : layout.Side) (address : globaladdr) : Prop := (∃ c ∈ side.constants, address = c.held ∨ address = c.filled) ∨ ∃ entry ∈ side.shared, address ∈ entry.2.places

/-- One half's constants are there where they are said to be. -/
def Layout.Side.Kept {layout : Layout} (mine : layout.Side) (holds : Memory → u64 → Int → Prop) (s : Memory) : Prop :=
  ∀ c ∈ mine.constants, ∃ one two yes, s.GLOBALS[c.held]? = some one ∧ s.GLOBALS[c.filled]? = some two ∧ two.VALUE = number (.I32 yes) ∧ (yes ≠ 0 → Fills holds layout.spells s one.VALUE c.value)

namespace Layout
variable (layout : Layout)
def holder : Ty → Option typeidx := Language.Wasm.holder layout.classes layout.lists
/-- An object of the program or a text has structs of this type. -/
def Written (type : deftype) : Prop := ∃ place, Changing layout.classes layout.lists layout.spelling place ∧ layout.types place = some type

/-- A step of one half's own. -/
abbrev Steps (mine : layout.Side) (holds : Memory → u64 → Int → Prop) (s s' : Memory) : Prop := Own (frozenOf layout.cases layout.closing mine.closures layout.boxes) layout.holder layout.types mine.constants mine.shared holds layout.spells s s'

/-- What the one half did only added to its own objects and left everything of the other's as it was. -/
structure Spares (mine : layout.Side) (s s' : Memory) : Prop where
  tables : s'.TABLES = s.TABLES
  data : ∃ more, s'.DATAS = s.DATAS ++ more
  tags : s'.TAGS = s.TAGS
  placed : s.placed <+: s'.placed
  others : s'.others = s.others
  otherArrays : s'.otherArrays = s.otherArrays
  ints : s'.ints = s.ints
  objects : ∀ entry ∈ s.others, s'.STRUCTS[entry.1]? = s.STRUCTS[entry.1]?
  items : ∀ array ∈ s.otherArrays, s'.ARRAYS[array]? = s.ARRAYS[array]?
  globals : ∀ address, ¬ mine.has address → s'.GLOBALS[address]? = s.GLOBALS[address]?
  frozen : ∀ (address : structaddr) (kept : structinst), s.STRUCTS[address]? = some kept → ¬ layout.Written kept.TYPE → s'.STRUCTS[address]? = some kept
  texts : ∀ v t, layout.spells s v t → layout.spells s' v t

/-- What stays from the module's start on, whichever half runs: the tables, the data segments, the tags, the globals of neither half, each text, each struct nobody
    writes, and the place of each object and of each int kept. -/
structure Since (mine other : layout.Side) (first s : Memory) : Prop where
  tables : s.TABLES = first.TABLES
  data : ∃ more, s.DATAS = first.DATAS ++ more
  tags : s.TAGS = first.TAGS
  globals : ∀ address, ¬ mine.has address → ¬ other.has address → s.GLOBALS[address]? = first.GLOBALS[address]?
  texts : ∀ v t, layout.spells first v t → layout.spells s v t
  frozen : ∀ (address : structaddr) (kept : structinst), first.STRUCTS[address]? = some kept → ¬ layout.Written kept.TYPE → s.STRUCTS[address]? = some kept
  placed : first.placed <+: s.placed
  others : first.others <+: s.others
  ints : first.ints <+: s.ints

/-- A store in order: each object is a struct of its type and each list's array is there, all of them apart, and since the start nothing of
    the module's own has changed. -/
structure InOrder (mine other : layout.Side) (functions : Array funcinst) (first s : Memory) : Prop where
  functions : s.FUNCS = functions
  since : layout.Since mine other first s
  there : ∀ address, mine.has address ∨ other.has address → ∃ kept, s.GLOBALS[address]? = some kept
  placed : ∀ entry ∈ s.placed ++ s.others, ∃ place kept, layout.holder entry.2 = some place ∧ s.STRUCTS[entry.1]? = some kept ∧ layout.types place = some kept.TYPE
  apart : ((s.placed ++ s.others).map (·.1)).Nodup
  arrays : ∀ array ∈ s.arrays ++ s.otherArrays, ∃ kept, s.ARRAYS[array]? = some kept
  arrays_apart : ∀ array ∈ s.arrays, array ∉ s.otherArrays

/-- What the program shares with the host. -/
def outside (s : Memory) (world : Language.Host.World) : Prop := Outside layout.memory layout.start s world

variable {layout : Layout} {mine other : layout.Side} {holds : Memory → u64 → Int → Prop} {functions : Array funcinst} {first : Memory} {s s' s'' : Memory}

theorem frozen_kept (is : place ∈ layout.frozen) (typed : layout.types place = some type) : ¬ layout.Written type := fun ⟨_, held, same⟩ => layout.separate held same is typed

theorem Spares.same : layout.Spares mine s s := ⟨rfl, ⟨#[], Array.append_empty.symm⟩, rfl, List.prefix_refl _, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h _ => h, fun _ _ h => h⟩
theorem Spares.trans (one : layout.Spares mine s s') (two : layout.Spares mine s' s'') : layout.Spares mine s s'' where
  tables := two.tables.trans one.tables
  data := let ⟨a, x⟩ := one.data; let ⟨b, y⟩ := two.data; ⟨a ++ b, by rw [y, x, Array.append_assoc]⟩
  tags := two.tags.trans one.tags
  placed := one.placed.trans two.placed
  others := two.others.trans one.others
  otherArrays := two.otherArrays.trans one.otherArrays
  ints := two.ints.trans one.ints
  objects entry member := (two.objects entry (one.others ▸ member)).trans (one.objects entry member)
  items array member := (two.items array (one.otherArrays ▸ member)).trans (one.items array member)
  globals address none := (two.globals address none).trans (one.globals address none)
  frozen address kept there still := two.frozen address kept (one.frozen address kept there still) still
  texts v t is := two.texts v t (one.texts v t is)

theorem spells.turned (h : layout.spells s v t) : layout.spells s.turned v t := by
  obtain ⟨address, type, array, start, size, more, held, a, b, c, d, e, f, g, h, is⟩ := h
  exact ⟨address, type, array, start, size, more, held, a, b, c, d, e, f, fun entry member => g entry (by simpa [Memory.turned, or_comm] using member), fun other member => h other (by simpa [Memory.turned, or_comm] using member), is⟩
theorem Since.step (h : layout.Since mine other first s) (spares : layout.Spares mine s s') : layout.Since mine other first s' where
  tables := spares.tables.trans h.tables
  data := let ⟨a, x⟩ := h.data; let ⟨b, y⟩ := spares.data; ⟨a ++ b, by rw [y, x, Array.append_assoc]⟩
  tags := spares.tags.trans h.tags
  globals address one two := (spares.globals address one).trans (h.globals address one two)
  texts v t is := spares.texts v t (h.texts v t is)
  frozen address kept there still := spares.frozen address kept (h.frozen address kept there still) still
  placed := h.placed.trans spares.placed
  others := spares.others ▸ h.others
  ints := spares.ints ▸ h.ints
theorem Since.turned (h : layout.Since mine other first s) : layout.Since other mine first.turned s.turned where
  tables := h.tables
  data := h.data
  tags := h.tags
  globals address one two := h.globals address two one
  texts v t is := (h.texts v t is.turned).turned
  frozen := h.frozen
  placed := h.others
  others := h.placed
  ints := h.ints
theorem InOrder.turned (h : layout.InOrder mine other functions first s) : layout.InOrder other mine functions first.turned s.turned where
  functions := h.functions
  since := h.since.turned
  there address is := h.there address is.symm
  placed entry member := h.placed entry (by simpa [Memory.turned, or_comm] using member)
  apart := by
    have := h.apart
    simp only [List.map_append, Memory.turned] at this ⊢
    exact (List.perm_append_comm.nodup_iff).mp this
  arrays array member := h.arrays array (by simpa [Memory.turned, or_comm] using member)
  arrays_apart array one two := h.arrays_apart array two one

/-- A new struct and a new array stand after all that is there. -/
theorem grown {α : Type} {held more : Array α} {i : Nat} {kept : α} (there : held[i]? = some kept) : (held ++ more)[i]? = some kept := by
  rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp there).1]; exact there

theorem InOrder.apart_at (h : layout.InOrder mine other functions first s) (one : (address, type) ∈ s.placed) : ∀ entry ∈ s.others, entry.1 ≠ address := fun entry member same => by
  have := h.apart
  rw [List.map_append, List.nodup_append] at this
  exact this.2.2 _ (List.mem_map.mpr ⟨_, one, rfl⟩) _ (List.mem_map.mpr ⟨_, member, rfl⟩) same.symm

/-- What stands for a number or a text goes on to, so a kept constant does. -/
theorem Fills.later {text : Memory → val → String → Prop} (h : Fills holds text s v value) (numbers : ∀ word n, holds s word n → holds s' word n) (texts : ∀ v t, text s v t → text s' v t) : Fills holds text s' v value := by
  cases value <;> simp only [Fills, Worded] at h ⊢ <;> first | exact texts _ _ h | skip
  all_goals obtain ⟨word, is, h⟩ := h; exact ⟨word, is, by first | exact numbers _ _ h | exact h⟩

theorem Side.Kept.later (h : mine.Kept holds s) (same : ∀ address, mine.has address → s'.GLOBALS[address]? = s.GLOBALS[address]?) (numbers : ∀ word n, holds s word n → holds s' word n)
    (texts : ∀ v t, layout.spells s v t → layout.spells s' v t) : mine.Kept holds s' := fun c member =>
  let ⟨one, two, yes, a, b, c', d⟩ := h c member
  ⟨one, two, yes, (same _ (.inl ⟨c, member, .inl rfl⟩)).trans a, (same _ (.inl ⟨c, member, .inr rfl⟩)).trans b, c', fun some => Fills.later (d some) numbers texts⟩

/-- A store that only grew, by structs, arrays and exceptions, and in which only new objects and arrays were taken for one's own. -/
theorem InOrder.grows (h : layout.InOrder mine other functions first s) (structs : Array structinst) (arrays : Array arrayinst) (exns : Array exninst) (objects : List (structaddr × Ty)) (lists : List arrayaddr)
    (new_objects : ∀ entry ∈ objects, s.STRUCTS.size ≤ entry.1 ∧ ∃ place kept, layout.holder entry.2 = some place ∧ (s.STRUCTS ++ structs)[entry.1]? = some kept ∧ layout.types place = some kept.TYPE) (once : (objects.map (·.1)).Nodup)
    (new_lists : ∀ array ∈ lists, s.ARRAYS.size ≤ array ∧ ∃ kept, (s.ARRAYS ++ arrays)[array]? = some kept) :
    let s' : Memory := { s with STRUCTS := s.STRUCTS ++ structs, ARRAYS := s.ARRAYS ++ arrays, EXNS := s.EXNS ++ exns, placed := s.placed ++ objects, arrays := s.arrays ++ lists }
    layout.InOrder mine other functions first s' ∧ layout.Spares mine s s' := by
  have inside : ∀ entry ∈ s.placed ++ s.others, entry.1 < s.STRUCTS.size := fun entry member => let ⟨_, _, _, there, _⟩ := h.placed entry member; (Array.getElem?_eq_some_iff.mp there).1
  have within_ : ∀ array ∈ s.arrays ++ s.otherArrays, array < s.ARRAYS.size := fun array member => let ⟨_, there⟩ := h.arrays array member; (Array.getElem?_eq_some_iff.mp there).1
  intro s'
  suffices spares : layout.Spares mine s s' by
    refine ⟨?_, spares⟩
    refine ⟨h.functions, h.since.step spares, h.there, ?_, ?_, ?_, ?_⟩
    · intro entry member
      simp only [s', List.mem_append] at member
      rcases member with (old | new) | old
      · obtain ⟨place, kept, a, b, c⟩ := h.placed entry (by simp [old]); exact ⟨place, kept, a, grown b, c⟩
      · exact (new_objects entry new).2
      · obtain ⟨place, kept, a, b, c⟩ := h.placed entry (by simp [old]); exact ⟨place, kept, a, grown b, c⟩
    · have old := h.apart
      simp only [s', List.map_append, List.nodup_append, List.mem_append, List.mem_map] at old ⊢
      refine ⟨⟨old.1, once, ?_⟩, old.2.1, ?_⟩
      · rintro _ ⟨one, member, rfl⟩ _ ⟨two, new, rfl⟩ same
        have less := inside one (by simp [member]); rw [same] at less; exact Nat.not_le.mpr less (new_objects two new).1
      · rintro _ (one | ⟨one, new, rfl⟩) _ ⟨two, member, rfl⟩ same
        · exact old.2.2 _ one _ ⟨two, member, rfl⟩ same
        · have less := inside two (by simp [member]); rw [← same] at less; exact Nat.not_le.mpr less (new_objects one new).1
    · intro array member
      simp only [s', List.mem_append] at member
      rcases member with (old | new) | old
      · obtain ⟨kept, there⟩ := h.arrays array (by simp [old]); exact ⟨kept, grown there⟩
      · exact (new_lists array new).2
      · obtain ⟨kept, there⟩ := h.arrays array (by simp [old]); exact ⟨kept, grown there⟩
    · intro array member
      rcases List.mem_append.mp (show array ∈ s.arrays ++ lists from member) with old | new
      · exact h.arrays_apart array old
      · intro old
        exact Nat.not_le.mpr (within_ array (List.mem_append_right _ old)) (new_lists array new).1
  · refine ⟨rfl, ⟨#[], Array.append_empty.symm⟩, rfl, List.prefix_append .., rfl, rfl, rfl, ?_, ?_, fun _ _ => rfl, fun _ _ there _ => grown there, ?_⟩
    · intro entry member; exact Array.getElem?_append_left (inside entry (by simp [member]))
    · intro array member; exact Array.getElem?_append_left (within_ array (by simp [member]))
    · rintro v t ⟨address, type, array, start, size, more, held, a, b, c, d, e, f, g, i, is⟩
      refine ⟨address, type, array, start, size, more, held, a, grown b, c, d, grown e, f, ?_, ?_, is⟩
      · intro entry member
        simp only [s', List.mem_append] at member
        rcases member with (old | new) | old
        · exact g entry (by simp [old])
        · intro same; have less := (Array.getElem?_eq_some_iff.mp b).1; rw [← same] at less; exact Nat.not_le.mpr less (new_objects entry new).1
        · exact g entry (by simp [old])
      · intro one member
        simp only [s', List.mem_append] at member
        rcases member with (old | new) | old
        · exact i one (by simp [old])
        · intro same; have less := (Array.getElem?_eq_some_iff.mp e).1; rw [← same] at less; exact Nat.not_le.mpr less (new_lists one new).1
        · exact i one (by simp [old])

/-- A global of one half's own is written. -/
theorem InOrder.put (h : layout.InOrder mine other functions first s) (own : mine.has address) :
    layout.InOrder mine other functions first { s with GLOBALS := s.GLOBALS.set! address new } ∧ layout.Spares mine s { s with GLOBALS := s.GLOBALS.set! address new } := by
  have apart : ∀ place, ¬ mine.has place → (s.GLOBALS.set! address new)[place]? = s.GLOBALS[place]? := fun place none => by
    have : address ≠ place := by rintro rfl; exact none own
    simp [this]
  have spares : layout.Spares mine s { s with GLOBALS := s.GLOBALS.set! address new } := ⟨rfl, ⟨#[], Array.append_empty.symm⟩, rfl, List.prefix_refl _, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, apart, fun _ _ h _ => h, fun _ _ h => h⟩
  refine ⟨⟨h.functions, h.since.step spares, ?_, h.placed, h.apart, h.arrays, h.arrays_apart⟩, spares⟩
  intro place is
  obtain ⟨kept, there⟩ := h.there place is
  have inside := (Array.getElem?_eq_some_iff.mp there).1
  by_cases same : address = place
  · subst same; exact ⟨new, by simp [inside]⟩
  · exact ⟨kept, by simp [same, there]⟩

/-- One half's own step keeps the store in order and leaves the other's things alone. -/
theorem InOrder.own (h : layout.InOrder mine other functions first s) (step : layout.Steps mine holds s s') : layout.InOrder mine other functions first s' ∧ layout.Spares mine s s' := by
  cases step with
  | thrown added => simpa using h.grows #[] #[] added [] [] (by simp) (by simp) (by simp)
  | frozen => rename_i place new _ _; simpa using h.grows #[new] #[] #[] [] [] (by simp) (by simp) (by simp)
  | object held typed =>
    rename_i type place new
    simpa using h.grows #[new] #[] #[] [(s.STRUCTS.size, type)] [] (by simpa using ⟨place, held, typed⟩) (by simp) (by simp)
  | array new => simpa using h.grows #[] #[new] #[] [] [s.ARRAYS.size] (by simp) (by simp) (by simp)
  | field fields own there =>
    rename_i address type kept
    have inside := (Array.getElem?_eq_some_iff.mp there).1
    have written : layout.Written kept.TYPE := by
      obtain ⟨place, kept', a, b, c⟩ := h.placed _ (List.mem_append_left _ own)
      cases there.symm.trans b; exact ⟨_, .inl ⟨_, a⟩, c⟩
    have apart : ∀ place, address ≠ place → (s.STRUCTS.set! address ⟨kept.TYPE, fields⟩)[place]? = s.STRUCTS[place]? := fun place other => by simp [other]
    suffices spares : layout.Spares mine s { s with STRUCTS := s.STRUCTS.set! address ⟨kept.TYPE, fields⟩ } by
      refine ⟨⟨h.functions, h.since.step spares, h.there, ?_, h.apart, h.arrays, h.arrays_apart⟩, spares⟩
      intro entry member
      obtain ⟨place, kept', a, b, c⟩ := h.placed entry member
      by_cases same : address = entry.1
      · subst same; cases there.symm.trans b; exact ⟨place, ⟨kept.TYPE, fields⟩, a, by simp [inside], c⟩
      · exact ⟨place, kept', a, (apart _ same).trans b, c⟩
    refine ⟨rfl, ⟨#[], Array.append_empty.symm⟩, rfl, List.prefix_refl _, rfl, rfl, rfl, fun entry member => apart _ (h.apart_at own entry member).symm, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · intro place kept' is still
      refine (apart _ ?_).trans is
      rintro rfl; cases there.symm.trans is; exact still written
    · rintro v t ⟨address', type, array, start, size, more, held, a, b, c, d, e, f, g, i, is⟩
      exact ⟨address', type, array, start, size, more, held, a, (apart _ (g _ (List.mem_append_left _ own))).trans b, c, d, e, f, g, i, is⟩
  | item items own there =>
    rename_i array kept
    have inside := (Array.getElem?_eq_some_iff.mp there).1
    have apart : ∀ place, array ≠ place → (s.ARRAYS.set! array ⟨kept.TYPE, items⟩)[place]? = s.ARRAYS[place]? := fun place other => by simp [other]
    suffices spares : layout.Spares mine s { s with ARRAYS := s.ARRAYS.set! array ⟨kept.TYPE, items⟩ } by
      refine ⟨⟨h.functions, h.since.step spares, h.there, h.placed, h.apart, ?_, h.arrays_apart⟩, spares⟩
      intro one member
      obtain ⟨kept', a⟩ := h.arrays one member
      by_cases same : array = one
      · subst same; exact ⟨⟨kept.TYPE, items⟩, by simp [inside]⟩
      · exact ⟨kept', (apart _ same).trans a⟩
    refine ⟨rfl, ⟨#[], Array.append_empty.symm⟩, rfl, List.prefix_refl _, rfl, rfl, rfl, fun _ _ => rfl, fun one member => apart _ (by rintro rfl; exact h.arrays_apart _ own member), fun _ _ => rfl, fun _ _ h _ => h, ?_⟩
    · rintro v t ⟨address, type, array', start, size, more, held, a, b, c, d, e, f, g, i, is⟩
      exact ⟨address, type, array', start, size, more, held, a, b, c, d, (apart _ (i _ (List.mem_append_left _ own))).trans e, f, g, i, is⟩
  | keep member _ _ _ =>
    rename_i c v one two _ _ _
    have one := h.put (new := { one with VALUE := v }) (.inl ⟨_, member, .inl rfl⟩)
    have two := one.1.put (new := { two with VALUE := number (.I32 1) }) (.inl ⟨_, member, .inr rfl⟩)
    exact ⟨two.1, one.2.trans two.2⟩
  | global member there => exact h.put (.inr ⟨_, member, there⟩)

/-- And its constants stay kept. -/
theorem Side.Kept.own (h : mine.Kept holds s) (order : layout.InOrder mine other functions first s) (step : layout.Steps mine holds s s') (numbers : ∀ word n, holds s word n → holds s' word n) : mine.Kept holds s' := by
  have texts := (order.own step).2.texts
  cases step <;> try exact h.later (fun _ _ => rfl) numbers texts
  case keep c v one two member fills at_held at_filled =>
    intro c' member'
    rcases mine.constants_two c member c' member' with rfl | apart
    · have a := (Array.getElem?_eq_some_iff.mp at_held).1
      have b := (Array.getElem?_eq_some_iff.mp at_filled).1
      have := mine.constant_two c member
      exact ⟨{ one with VALUE := v }, { two with VALUE := number (.I32 1) }, 1, by simp [Memory.keeping, this.symm, a], by simp [Memory.keeping, b], rfl, fun _ => Fills.later fills numbers texts⟩
    · obtain ⟨one', two', yes, a, b, is, holds'⟩ := h c' member'
      exact ⟨one', two', yes, by simp [Memory.keeping, apart, a], by simp [Memory.keeping, apart, b], is, fun some => Fills.later (holds' some) numbers texts⟩
  case global entry address kept v member own there =>
    intro c member'
    obtain ⟨one, two, yes, a, b, is, holds'⟩ := h c member'
    have apart := mine.constants_apart entry member address own c member'
    exact ⟨one, two, yes, by simp [apart, a], by simp [apart, b], is, fun some => Fills.later (holds' some) numbers texts⟩

/-- What the program does with its memory and its host is neither half's. -/
theorem InOrder.beyond (h : layout.InOrder mine other functions first s) (more : ∃ more, segments = s.DATAS ++ more) :
    layout.InOrder mine other functions first { s with MEMS := memories, DATAS := segments } ∧ layout.Spares mine s { s with MEMS := memories, DATAS := segments } := by
  have spares : layout.Spares mine s { s with MEMS := memories, DATAS := segments } := ⟨rfl, more, rfl, List.prefix_refl _, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h _ => h, fun _ _ h => h⟩
  exact ⟨⟨h.functions, h.since.step spares, h.there, h.placed, h.apart, h.arrays, h.arrays_apart⟩, spares⟩
theorem _root_.Language.Wasm.Own.inside {s s' : Memory} (own : Own nobody owner kinds fixed common stands letters s s') : s'.MEMS = s.MEMS ∧ s'.DATAS = s.DATAS := by cases own <;> exact ⟨rfl, rfl⟩

/-- A text more is one of nobody's. -/
theorem InOrder.written (h : layout.InOrder mine other functions first s) (typed : ∀ made, layout.spelling = some made → layout.types made.place = some place) (size_is : size.toNat = t.toUTF8.size) :
    layout.InOrder mine other functions first (s.written items place size t.toUTF8.toList) ∧ layout.Spares mine s (s.written items place size t.toUTF8.toList) ∧
      layout.spells (s.written items place size t.toUTF8.toList) (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)) t := by
  have grows := h.grows #[⟨place, #[.val (.ref (.REF_ARRAY_ADDR s.ARRAYS.size)), .val (number (.I32 0)), .val (number (.I32 size)), .val (number (.I32 0))]⟩] #[⟨items, lettered t.toUTF8.toList⟩] #[] [] [] (by simp) (by simp) (by simp)
  simp only [Array.append_empty, List.append_nil] at grows
  refine ⟨grows.1, grows.2, s.STRUCTS.size, place, s.ARRAYS.size, 0, size, _, _, rfl, by simp [Memory.written]; rfl, size_is, ?_, by simp [Memory.written]; rfl, ?_, ?_, ?_, typed⟩
  · have := size.toNat_lt; simp; omega
  · intro i b is; have is : t.toByteArray.toList[i]? = some b := is; simp only [lettered, List.getElem?_toArray, List.getElem?_map, show (0 : u32).toNat = 0 from rfl, Nat.zero_add, is, Option.map_some]
  · intro entry member same
    obtain ⟨_, _, _, there, _⟩ := h.placed entry member
    have less := (Array.getElem?_eq_some_iff.mp there).1; rw [same] at less; exact Nat.lt_irrefl _ less
  · intro array member same
    obtain ⟨_, there⟩ := h.arrays array member
    have less := (Array.getElem?_eq_some_iff.mp there).1; rw [same] at less; exact Nat.lt_irrefl _ less

/-- One more text that shares the bytes of another, a part of it. -/
theorem InOrder.viewed (h : layout.InOrder mine other functions first s) (known : layout.spelling = some made) (typed : layout.types made.place = some type) (is : layout.spells s (.ref (.REF_STRUCT_ADDR address)) t)
    (there : s.STRUCTS[address]? = some ⟨type, text_fields array began size shares⟩) (cut : t = front ++ part ++ rest) (skips : skipped.toNat = front.toUTF8.size) (counts : count.toNat = part.toUTF8.size) :
    layout.InOrder mine other functions first (s.viewed address type array began size shares skipped count) ∧ layout.Spares mine s (s.viewed address type array began size shares skipped count) ∧
      layout.spells (s.viewed address type array began size shares skipped count) (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)) part := by
  have inside := (Array.getElem?_eq_some_iff.mp there).1
  have written : layout.Written type := ⟨_, .inr ⟨_, known, rfl⟩, typed⟩
  obtain ⟨_, _, _, _, _, _, held, same, there', size_is, bound, at_array, bytes, alone, lists_apart, types_is⟩ := is
  cases same
  cases there.symm.trans there'
  have apart : ∀ place, address ≠ place → (s.STRUCTS.set! address ⟨type, text_fields array began size (shares + 1)⟩)[place]? = s.STRUCTS[place]? := fun place other => by simp [other]
  have spares : layout.Spares mine s { s with STRUCTS := s.STRUCTS.set! address ⟨type, text_fields array began size (shares + 1)⟩ } := by
    refine ⟨rfl, ⟨#[], Array.append_empty.symm⟩, rfl, List.prefix_refl _, rfl, rfl, rfl, fun entry member => apart _ (alone entry (List.mem_append_right _ member)).symm, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · intro place kept is still
      refine (apart _ ?_).trans is
      rintro rfl; cases there.symm.trans is; exact still written
    · rintro v t ⟨address', type', array', began', size', more, held', a, b, c, d, e, f, g, i, is⟩
      by_cases same : address = address'
      · subst same; cases there.symm.trans b
        exact ⟨address, _, _, _, _, _, held', a, by show (s.STRUCTS.set! address _)[address]? = _; rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt inside], c, d, e, f, g, i, is⟩
      · exact ⟨address', type', array', began', size', more, held', a, (apart _ same).trans b, c, d, e, f, g, i, is⟩
  have order : layout.InOrder mine other functions first { s with STRUCTS := s.STRUCTS.set! address ⟨type, text_fields array began size (shares + 1)⟩ } :=
    ⟨h.functions, h.since.step spares, h.there, fun entry member => let ⟨place, kept, a, b, c⟩ := h.placed entry member; ⟨place, kept, a, (apart _ (alone entry member).symm).trans b, c⟩, h.apart, h.arrays, h.arrays_apart⟩
  have grows := order.grows #[⟨type, text_fields array (began + skipped) count 1⟩] #[] #[] [] [] (by simp) (by simp) (by simp)
  simp only [Array.append_empty, List.append_nil] at grows
  have total : t.toUTF8.size = front.toUTF8.size + part.toUTF8.size + rest.toUTF8.size := by subst cut; simp [String.toUTF8, String.toByteArray_append, ByteArray.size_append]
  have few := size.toNat_lt
  have low := began.toNat_lt
  refine ⟨grows.1, spares.trans grows.2, s.STRUCTS.size, type, array, began + skipped, count, 1, held, rfl, by show (_ ++ #[_])[_]? = _; rw [Array.getElem?_append_right (by simp)]; simp, counts, ?_, at_array, ?_, ?_, lists_apart, types_is⟩
  · rw [UInt32.toNat_add]; omega
  · intro i b is
    have less : i < part.toUTF8.size := by rw [← Kernel.byte_size]; exact (List.getElem?_eq_some_iff.mp is).1
    have at_ : (began + skipped).toNat + i = began.toNat + (front.toUTF8.size + i) := by rw [UInt32.toNat_add]; omega
    rw [at_]
    refine bytes _ _ ?_
    subst cut
    rw [joined_bytes, joined_bytes, List.append_assoc, List.getElem?_append_right (by rw [Kernel.byte_size]; omega), Kernel.byte_size, Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [Kernel.byte_size]; exact less)]
    exact is
  · intro entry member same
    obtain ⟨_, _, _, there, _⟩ := h.placed entry member
    have less := (Array.getElem?_eq_some_iff.mp there).1; rw [same] at less; exact Nat.lt_irrefl _ less

/-- Which numbers the words of one half stand for, while its store is in order: what each half's own proof says, and that nothing the half does
    makes a word stand for another number. -/
structure Numbers (layout : Layout) (mine other : layout.Side) (functions : Array funcinst) (first : Memory) where
  ready : Memory → Prop
  holds : Memory → u64 → Int → Prop
  small {s : Memory} {word : u64} {n : Int} : ready s → Small word.toBitVec.toInt → (holds s word n ↔ word.toBitVec.toInt = n)
  range {s : Memory} {word : u64} {n : Int} : ready s → holds s word n → -2 ^ 62 ≤ word.toBitVec.toInt
  one_word {s : Memory} {one two : u64} {a b : Int} : ready s → holds s one a → holds s two b → (one = two ↔ a = b)
  spared {s s' : Memory} : ready s → layout.InOrder mine other functions first s' → layout.Spares mine s s' → (∀ world, layout.outside s world → ∃ world', layout.outside s' world') → ready s' ∧ ∀ word n, holds s word n → holds s' word n
  lasting {s : Memory} : layout.Since mine other first s → ∀ word n, holds first word n → holds s word n

/-- The heap of one half. -/
def heap (numbers : layout.Numbers mine other functions first) : Heap functions where
  ready s := layout.InOrder mine other functions first s ∧ mine.Kept numbers.holds s ∧ numbers.ready s
  holds := numbers.holds
  text := layout.spells
  spelling := layout.spelling
  cases := layout.cases
  classes := layout.classes
  lists := layout.lists
  types := layout.types
  constants := mine.constants
  shared := mine.shared
  closures := mine.closures
  closing := layout.closing
  base := layout.base
  boxes := layout.boxes
  memory := layout.memory
  start := layout.start
  tag := layout.tag
  functions_kept ready := ready.1.functions
  small ready := numbers.small ready.2.2
  range ready := numbers.range ready.2.2
  one_word ready := numbers.one_word ready.2.2
  separate held typed member := layout.separate (.inl ⟨_, held⟩) typed (mine.known _ member)
  text_free known typed member := layout.separate (.inr ⟨_, known, rfl⟩) typed (mine.known _ member)
  text_apart _ is entry member := by
    obtain ⟨_, _, _, _, _, _, _, same, _, _, _, _, _, alone, _⟩ := is
    cases same; exact alone entry (List.mem_append_left _ member)
  text_viewed known typed ready is there cut skips counts := by
    obtain ⟨order, spares, is⟩ := ready.1.viewed known typed is there cut skips counts
    obtain ⟨still, numbers'⟩ := numbers.spared ready.2.2 order spares (fun _ is => ⟨_, is.as rfl rfl⟩)
    exact ⟨⟨order, ready.2.1.later (fun _ _ => rfl) numbers' spares.texts, still⟩, numbers', spares.texts, is⟩
  placed ready entry member := ready.1.placed entry (List.mem_append_left _ member)
  placed_apart ready := by have := ready.1.apart; rw [List.map_append, List.nodup_append] at this; exact this.1
  arrays_there ready array member := ready.1.arrays array (List.mem_append_left _ member)
  kept ready c member := ⟨mine.constant_two c member, ready.2.1 c member⟩
  shared_there ready entry member address is := ready.1.there address (.inl (.inr ⟨entry, member, is⟩))
  shared_apart := mine.shared_apart
  shared_two := mine.shared_two
  constants_apart := mine.constants_apart
  text_made known _ typed ready size := by
    obtain ⟨order, spares, is⟩ := ready.1.written (fun made is => Option.some.inj (known.symm.trans is) ▸ typed) size
    obtain ⟨still, numbers'⟩ := numbers.spared ready.2.2 order spares (fun _ is => ⟨_, is.as rfl rfl⟩)
    exact ⟨⟨order, ready.2.1.later (fun _ _ => rfl) numbers' spares.texts, still⟩, numbers', spares.texts, is⟩
  text_held is := by
    obtain ⟨address, _, _, _, _, _, _, rfl, _⟩ := is
    exact ⟨address, rfl⟩
  text_there known _ is := by
    obtain ⟨address, type, array, start, size, more, held, a, b, c, d, e, f, _, _, typed⟩ := is
    exact ⟨address, type, array, start, size, more, held, a, b, typed _ known, c, d, e, f⟩
  own ready step := by
    obtain ⟨order, spares⟩ := ready.1.own step
    obtain ⟨still, numbers'⟩ := numbers.spared ready.2.2 order spares fun _ is => ⟨_, is.as step.inside.1 step.inside.2⟩
    exact ⟨⟨order, ready.2.1.own ready.1 step numbers', still⟩, numbers', spares.texts⟩
  beyond ready _ after more := by
    obtain ⟨order, spares⟩ := ready.1.beyond (memories := _) more
    obtain ⟨still, numbers'⟩ := numbers.spared ready.2.2 order spares fun _ _ => ⟨_, after⟩
    exact ⟨⟨order, ready.2.1.later (fun _ _ => rfl) numbers' spares.texts, still⟩, numbers', spares.texts⟩

/-- What stood at the module's start stands. -/
theorem since_start {numbers : layout.Numbers mine other functions first} (ready : (layout.heap numbers).ready s) : (layout.heap numbers).Later first s :=
  ⟨ready, numbers.lasting ready.1.since, ready.1.since.texts, fun address kept there ⟨_, is, typed⟩ => ready.1.since.frozen address kept there (frozen_kept (Side.known _ _ is) typed),
    fun place entry there => by
      obtain ⟨more, same⟩ := ready.1.since.placed
      rw [← same]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1).trans there⟩

/-- The host's functions stand where the module takes them from. -/
def Outward (functions : Array funcinst) (m : moduleinst) (places : Places) : Prop := ∀ name x, places.outward.lookup name = some x →
  ∃ address callee, m.FUNCS[x.toNat]? = some address ∧ Hosted.function address = some name ∧ functions[address]? = some callee ∧ callee.CODE = .host ()
/-- What the module's start puts at its places, in globals neither half writes. -/
structure Starts (numbers : layout.Numbers mine other functions first) (m : moduleinst) (places : Places) : Prop where
  texts : ∀ t x, (t, x) ∈ places.texts → ∃ address kept, m.GLOBALS[x.toNat]? = some address ∧ (¬ mine.has address ∧ ¬ other.has address) ∧ first.GLOBALS[address]? = some kept ∧ layout.spells first kept.VALUE t
  built : ∀ one x, (one, x) ∈ places.built → ∃ address kept, m.GLOBALS[x.toNat]? = some address ∧ (¬ mine.has address ∧ ¬ other.has address) ∧ first.GLOBALS[address]? = some kept ∧
    ∀ type, one.type layout.cases mine.closures = some type → Stands (layout.heap numbers) first type one.value [kept.VALUE]
  literals : ∀ t x, (t, x) ∈ places.literals → ∃ segment, m.DATAS[x.toNat]? = some segment ∧ first.DATAS[segment]? = some ⟨t.toUTF8⟩
  base : ∀ x far, (x, far) ∈ places.bases → ∃ address kept, m.GLOBALS[x.toNat]? = some address ∧ (¬ mine.has address ∧ ¬ other.has address) ∧ first.GLOBALS[address]? = some kept ∧ kept.VALUE = number (.I32 (layout.base + UInt32.ofNat far))
  tabled : ∀ (place : Nat) (x : funcidx), places.table[place]? = some x → ∃ at_table table address, m.TABLES[0]? = some at_table ∧ first.TABLES[at_table]? = some table ∧
    m.FUNCS[x.toNat]? = some address ∧ table.REFS[(layout.base + UInt32.ofNat place).toNat]? = some (.REF_FUNC_ADDR address)
  memory : m.MEMS[0]? = some layout.memory
  outward : Outward functions m places
/-- It is there from then on. -/
theorem Starts.finds {numbers : layout.Numbers mine other functions first} (starts : layout.Starts numbers m places) : (layout.heap numbers).Finds m places where
  texts t x known s ready :=
    let ⟨address, kept, a, own, b, c⟩ := starts.texts t x known
    ⟨address, kept, a, (ready.1.since.globals address own.1 own.2).trans b, ready.1.since.texts _ _ c⟩
  built one x known s ready :=
    let ⟨address, kept, a, own, b, c⟩ := starts.built one x known
    ⟨address, kept, a, (ready.1.since.globals address own.1 own.2).trans b, fun made is => (c made is).later (since_start ready)⟩
  literals t x known s ready :=
    let ⟨segment, a, b⟩ := starts.literals t x known
    ⟨segment, a, by obtain ⟨more, is⟩ := ready.1.since.data; rw [is]; exact grown b⟩
  base x far known s ready :=
    let ⟨address, kept, a, own, b, c⟩ := starts.base x far known
    ⟨address, kept, a, (ready.1.since.globals address own.1 own.2).trans b, c⟩
  tabled place x known s ready :=
    let ⟨at_table, table, address, a, b, c, d⟩ := starts.tabled place x known
    ⟨at_table, table, address, a, by rw [ready.1.since.tables]; exact b, c, d⟩
  memory := starts.memory
  outward := starts.outward

/-! ### Two heaps of one half whose words stand for the same numbers -/

section
variable {one two : layout.Numbers mine other functions first} (same : one.holds = two.holds)
include same
theorem stands_alike (h : Stands (layout.heap one) s type value vs) : Stands (layout.heap two) s type value vs := by
  induction h with
  | int holds => exact .int (congrFun (congrFun (congrFun same _) _) _ ▸ holds : two.holds ..)
  | small holds few => exact .small (congrFun (congrFun (congrFun same _) _) _ ▸ holds : two.holds ..) few
  | bare is large => exact .bare is large
  | narrow is => exact .narrow (show Worded two.holds _ _ _ by rw [← same]; exact is)
  | truth => exact .truth
  | nothing => exact .nothing
  | text is => exact .text is
  | any_none => exact .any_none
  | any_int _ ih => exact .any_int ih
  | any_there other there => exact .any_there other there
  | case known typed there parts size _ ih => exact .case known typed there parts size ih
  | record there => exact .record there
  | list there => exact .list there
  | seen there as_ => exact .seen there as_
  | free known none => exact .free known none
  | inner known kept typed there names size _ ih => exact .inner known kept typed there names size ih
  | closure known slot closing typed there _ ih => exact .closure known slot closing typed there ih
  | absent => exact .absent
  | present refers _ ih => exact .present refers ih
  | boxed known typed there plain _ ih => exact .boxed known typed there plain ih
theorem held_alike (h : Held (layout.heap one) objects globals world s) : Held (layout.heap two) objects globals world s where
  outside := h.outside
  size := h.size
  shaped place object entry is there := by
    cases h.shaped place object entry is there with
    | record known typed held size holds => exact .record known typed held size fun i name type a b => let ⟨value, v, c, d, e⟩ := holds i name type a b; ⟨value, v, c, d, stands_alike same e⟩
    | list spans own held few plain count room shares start holds => exact .list spans own held few plain count room shares start fun i value is => let ⟨v, a, b⟩ := holds i value is; ⟨v, a, stands_alike same b⟩
  apart := h.apart
  shared key shared known := { held := fun given is => let ⟨kept, a, b⟩ := (h.shared key shared known).held given is; ⟨kept, a, stands_alike same b⟩, filled := (h.shared key shared known).filled }
end

/-- What was done by the one half, read as what a heap calls calm to the other: nothing of it changed. -/
theorem calm_turned {numbers : layout.Numbers other mine functions first} (apart : ∀ address, mine.has address → ¬ other.has address) (spares : layout.Spares mine s s')
    (ready : (layout.heap numbers).ready s'.turned) (holds : ∀ word n, numbers.holds s.turned word n → numbers.holds s'.turned word n) : (layout.heap numbers).Calm s.turned s'.turned where
  later := ⟨ready, holds, fun v t is => (spares.texts v t is.turned).turned,
    fun address kept there ⟨place, is, typed⟩ => spares.frozen address kept there (frozen_kept (Side.known _ _ is) typed),
    fun place entry there => by simpa [Memory.turned, spares.others] using there⟩
  objects := spares.others
  arrays := spares.otherArrays
  kept := spares.objects
  items := spares.items
  globals entry member address there := spares.globals address fun own => apart address own (.inr ⟨entry, member, there⟩)
end Layout
end Language.Wasm
