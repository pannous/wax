/- The heap of a real module: its layout is the module's types, and what is each half's own are the globals at its places. -/
import equating
import texts
import joining
import handing
import spelling_numbers
import checks
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false

/-- Code that makes this text and raises it. -/
theorem refuses_text {heap : Heap functions} {m : moduleinst} (raises : heap.Raises m place) (shaped : heap.Shaped m places) (finds : heap.Finds m places) (known : heap.spelling = some made)
    (literal : (t, x) ∈ places.literals.items) (size : n.toNat = t.toUTF8.size) : heap.Refuses m (text_code made x n ++ [.CALL place, .UNREACHABLE]) t := by
  intro d s locals after outcome ready h
  obtain ⟨items, struct, items_is, struct_is, arrays, structs, _⟩ := shaped.spelled made known
  obtain ⟨segment, at_data, there⟩ := finds.literals t x literal s ready
  obtain ⟨quiet, is⟩ := written_quiet (t := t) ready known items_is struct_is size
  have h := written_ends (stack := []) arrays structs at_data there rfl (by rw [size, _root_.Wasm.ByteArray.toList_eq_data_toList]; rfl) h
  obtain ⟨address, at_address, does⟩ := raises
  obtain ⟨_, h⟩ := call_reference at_address h
  obtain ⟨s', exception, later, raised, rfl, rfl⟩ := does (under := []) quiet.later.1 is h
  exact ⟨s', exception, quiet.trans later, raised, rfl, rfl⟩

theorem lookup_mapped {f : α → β} : ∀ {list : List (String × α)} {key : String}, (list.map fun entry => (entry.1, f entry.2)).lookup key = (list.lookup key).map f := by
  intro list key
  induction list with
  | nil => rfl
  | cons first list ih =>
    obtain ⟨k, one⟩ := first
    simp only [List.map_cons, List.lookup_cons]
    split
    · rfl
    · exact ih

/-- Items whose things are all apart from each other are one or share nothing. -/
theorem apart_of {f : α → List β} : ∀ {list : List α}, (list.flatMap f).Nodup → ∀ a ∈ list, ∀ b ∈ list, a = b ∨ ∀ x ∈ f a, x ∉ f b := by
  intro list
  induction list with
  | nil => simp
  | cons first list ih =>
    intro nodup a one b two
    simp only [List.flatMap_cons, List.nodup_append, List.mem_flatMap] at nodup
    obtain ⟨_, rest, apart⟩ := nodup
    rcases List.mem_cons.mp one with rfl | inside <;> rcases List.mem_cons.mp two with rfl | inside'
    · exact .inl rfl
    · exact .inr fun x here there => apart x here x ⟨b, inside', there⟩ rfl
    · exact .inr fun x here there => apart x there x ⟨a, inside, here⟩ rfl
    · exact ih rest a inside b inside'
theorem nodup_in {f : α → List β} {list : List α} (nodup : (list.flatMap f).Nodup) (a) (member : a ∈ list) : (f a).Nodup := by
  induction list with
  | nil => cases member
  | cons first list ih =>
    simp only [List.flatMap_cons, List.nodup_append] at nodup
    rcases List.mem_cons.mp member with rfl | member
    · exact nodup.1
    · exact ih nodup.2.1 member

/-- The globals a half's places name: of each constant and each variable. -/
def Places.globals (places : Places) : List globalidx := places.kept.flatMap (fun one => [one.held, one.filled]) ++ places.shared.items.flatMap fun (_, one) => one.held :: one.filled.toList

namespace Layout
/-- The address of a module's global. -/
def address (m : moduleinst) (x : globalidx) : globaladdr := (m.GLOBALS[x.toNat]?).getD 0
/-- The variable a place of the module holds. -/
def shared_at (m : moduleinst) (one : Sharing) : Shared := ⟨address m one.held, one.filled.map (address m), one.type⟩
/-- The tag a module throws by: its first. -/
def first_tag (m : moduleinst) : tagaddr := (m.TAGS[0]?).getD 0
/-- What a module's types are for. -/
def of (m : moduleinst) (places : Places) (base : u32) (start : Array datainst)
    (separate : ∀ {place other : typeidx} {type : deftype}, Changing places.classes places.lists places.spelling place → m.TYPES[place.toNat]? = some type →
      other ∈ frozenOf places.cases places.closing places.closures places.boxes → m.TYPES[other.toNat]? ≠ some type) : Layout where
  spelling := places.spelling
  cases := places.cases
  classes := places.classes
  lists := places.lists
  types x := m.TYPES[x.toNat]?
  closing := places.closing
  base := base
  boxes := places.boxes
  memory := (m.MEMS[0]?).getD 0
  start := start
  tag := first_tag m
  frozen := frozenOf places.cases places.closing places.closures places.boxes
  separate := separate

/-- What is a half's own in a module whose globals are apart. -/
def Side.of (layout : Layout) (m : moduleinst) (half : Places) (known : ∀ place ∈ frozenOf layout.cases layout.closing half.closures layout.boxes, place ∈ layout.frozen)
    (apart : (half.globals.map (address m)).Nodup) : layout.Side :=
  have apart : ((half.kept.flatMap fun one => [address m one.held, address m one.filled]) ++ half.shared.items.flatMap fun one => address m one.2.held :: (one.2.filled.map (address m)).toList).Nodup := by
    simpa [Places.globals, List.map_append, List.map_flatMap, Option.toList_map] using apart
  have parts := List.nodup_append.mp apart
  { closures := half.closures
    known := known
    constants := half.kept.map fun one => ⟨address m one.held, address m one.filled, one.value⟩
    shared := half.shared.items.map fun entry => (entry.1, shared_at m entry.2)
    constant_two := by
      intro c member
      obtain ⟨one, inside, rfl⟩ := List.mem_map.mp member
      simpa using nodup_in parts.1 one inside
    constants_two := by
      intro c member c' member'
      obtain ⟨one, inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨two, inside', rfl⟩ := List.mem_map.mp member'
      rcases apart_of parts.1 one inside two inside' with rfl | apart
      · exact .inl rfl
      · refine .inr ?_
        have a := apart _ (by simp : address m one.held ∈ _)
        have b := apart _ (by simp : address m one.filled ∈ _)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at a b
        exact ⟨a.1, a.2, b.1, b.2⟩
    shared_apart := by
      intro entry member other member' keys x here there
      obtain ⟨one, inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨two, inside', rfl⟩ := List.mem_map.mp member'
      rcases apart_of parts.2.1 one inside two inside' with rfl | apart
      · exact keys rfl
      · exact apart x here there
    shared_two := by
      intro entry member same
      obtain ⟨one, inside, rfl⟩ := List.mem_map.mp member
      have := nodup_in parts.2.1 one inside
      simp only [shared_at] at same
      simp [same] at this
    constants_apart := by
      intro entry member x here c member'
      obtain ⟨one, inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨two, inside', rfl⟩ := List.mem_map.mp member'
      have := parts.2.2
      have here' := List.mem_flatMap (f := fun one : String × Sharing => address m one.2.held :: (one.2.filled.map (address m)).toList).mpr ⟨one, inside, here⟩
      exact ⟨fun same => this _ (List.mem_flatMap.mpr ⟨two, inside', by simp⟩) _ here' same.symm, fun same => this _ (List.mem_flatMap.mpr ⟨two, inside', by simp⟩) _ here' same.symm⟩ }

/-- Its places are the ones its heap has. -/
theorem named (layout : Layout) {m : moduleinst} {half : Places} {known apart} {other : layout.Side} {functions : Array funcinst} {first : Memory} (numbers : layout.Numbers (Side.of layout m half known apart) other functions first)
    (there : ∀ x ∈ half.globals, x.toNat < m.GLOBALS.size) (same : half.spelling = layout.spelling ∧ half.cases = layout.cases ∧ half.classes = layout.classes ∧ half.lists = layout.lists ∧ half.closing = layout.closing ∧ half.boxes = layout.boxes) :
    (layout.heap numbers).Named m half := by
  have at_ {x : globalidx} (member : x ∈ half.globals) : m.GLOBALS[x.toNat]? = some (address m x) := by simp [address, there x member]
  have shared {key sharing} (is : half.shared.lookup key = some sharing) : (Side.of layout m half known apart).shared.lookup key = some (shared_at m sharing) := by
    show (half.shared.items.map _).lookup key = _
    rw [lookup_mapped, ← half.shared.lookup_is, is]; rfl
  have inside {key sharing} (is : half.shared.lookup key = some sharing) : ∀ x ∈ sharing.held :: sharing.filled.toList, x ∈ half.globals := fun x here =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨(key, sharing), Table.mem is, here⟩)
  exact {
    kept := fun keep member => ⟨_, List.mem_map.mpr ⟨keep, member, rfl⟩, rfl, at_ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨keep, member, by simp⟩)), at_ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨keep, member, by simp⟩))⟩
    shared := fun key sharing is => ⟨_, shared is, rfl, at_ (inside is _ (by simp)), fun x filled => ⟨address m x, by simp [shared_at, filled], at_ (inside is x (by simp [filled]))⟩⟩
    unfilled := fun key sharing one is there none => by cases (shared is).symm.trans there; simp [shared_at, none]
    spelling := same.1
    cases := same.2.1
    classes := same.2.2.1
    lists := same.2.2.2.1
    closures := rfl
    closing := same.2.2.2.2.1
    boxes := same.2.2.2.2.2 }

/-- A global of one half's own is at one of its places. -/
theorem Side.of_has {layout : Layout} {m : moduleinst} {half : Places} {known apart} (is : (Side.of layout m half known apart).has a) : a ∈ half.globals.map (address m) := by
  simp only [Places.globals, List.map_append, List.mem_append, List.map_flatMap, List.mem_flatMap]
  rcases is with ⟨c, member, is⟩ | ⟨entry, member, is⟩
  · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp member
    exact .inl ⟨one, inside, by simpa using is⟩
  · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp member
    exact .inr ⟨one, inside, by simpa [shared_at, Shared.places, Option.toList_map] using is⟩
rests_on named

/-- The function at this place throws the text it is given, as the value raised and as its text. -/
def Raising (functions : Array funcinst) (m : moduleinst) (first : store) (x : funcidx) : Prop := ∃ address callee one gives place thrown tag type a b,
  m.FUNCS[x.toNat]? = some address ∧ functions[address]? = some callee ∧ callee.MODULE = m ∧ expanddt callee.TYPE = some (.FUNC [one] gives) ∧
    callee.CODE = .wasm ⟨place, [], [.LOCAL_GET 0, .LOCAL_GET 0, .THROW thrown]⟩ ∧ tag_z (first, ⟨#[], m⟩) thrown = some tag ∧ as_deftype tag.TYPE = some type ∧ expanddt type = some (.FUNC [a, b] []) ∧ m.TAGS[thrown.toNat]? = some (first_tag m)
/-- Where the module catches a raise it catches what is thrown so, in a block that leaves the value raised and its text. -/
def Catching (m : moduleinst) (places : Places) : Prop := ∀ x place, places.catching = some (x, place) →
  m.TAGS[x.toNat]? = some (first_tag m) ∧ ∃ type a b, m.TYPES[place.toNat]? = some type ∧ expanddt type = some (.FUNC [] [a, b])
/-- Where a list has not the item asked for, the module makes the text that says so and raises it. -/
def Refusing (places : Places) : Prop := ∀ t code, (t, code) ∈ places.refusals → ∃ made x n place,
  places.spelling = some made ∧ (t, x) ∈ places.literals.items ∧ n.toNat = t.toUTF8.size ∧ place ∈ places.raise ∧ code = text_code made x n ++ [.CALL place, .UNREACHABLE]

/-- Whether each of its texts is made and raised so. -/
def refusing (places : Places) : Bool := places.refusals.all fun (t, code) => match places.spelling with
  | some made => decide (t.toUTF8.size < 2 ^ 32) && (places.literals.under t).any fun x => places.raise.any fun place =>
      (after_code (text_code made x (UInt32.ofNat t.toUTF8.size) ++ [.CALL place, .UNREACHABLE]) code).any (·.isEmpty)
  | none => false
theorem refusing_from (check : refusing places = true) : Refusing places := by
  intro t code known
  have is := List.all_eq_true.mp check _ known
  dsimp only at is
  split at is <;> try cases is
  next made spelled =>
  obtain ⟨few, is⟩ := Bool.and_eq_true_iff.mp is
  obtain ⟨x, literal, is⟩ := List.any_eq_true.mp is
  obtain ⟨place, raises, is⟩ := List.any_eq_true.mp is
  obtain ⟨rest, is, none_⟩ : ∃ rest, after_code (text_code made x (UInt32.ofNat t.toUTF8.size) ++ [.CALL place, .UNREACHABLE]) code = some rest ∧ rest.isEmpty = true := by
    cases read : after_code (text_code made x (UInt32.ofNat t.toUTF8.size) ++ [.CALL place, .UNREACHABLE]) code with
    | some rest => rw [read] at is; exact ⟨rest, rfl, is⟩
    | none => rw [read] at is; cases is
  cases List.isEmpty_iff.mp none_
  exact ⟨made, x, UInt32.ofNat t.toUTF8.size, place, spelled, Table.mem_under literal, by have := of_decide_eq_true few; rw [UInt32.toNat_ofNat']; omega, raises, by simpa using after_code_is is⟩

variable {layout : Layout} {mine other : layout.Side} {functions : Array funcinst} {first : Memory} {m : moduleinst} {places : Places}
theorem Raising.raises (raising : Raising functions m first x) (is_tag : layout.tag = first_tag m) (numbers : layout.Numbers mine other functions first) : (layout.heap numbers).Raises m x := by
  obtain ⟨address, callee, one, gives, place, thrown, tag, type, a, b, at_address, found, home, typed, code, tagged, is_type, expands, by_first⟩ := raising
  refine raises_text at_address found typed code (by rw [home, by_first]; exact congrArg some is_tag.symm) fun s locals ready => ⟨tag, type, a, b, ?_, is_type, expands⟩
  rw [home, ← tagged]
  simp only [tag_z, show (s : store).TAGS = first.TAGS from ready.1.since.tags]

/-- The function that joins texts is written so, or hands on to one that is. -/
def Joined (functions : Array funcinst) (m : moduleinst) (places : Places) : Prop := ∀ place ∈ places.join, ∃ made x, places.spelling = some made ∧ Relayed functions m 2 place x ∧ Joining functions m made x

/-- What the module's start leaves for one half, and what its types are. -/
structure Half (numbers : layout.Numbers mine other functions first) (m : moduleinst) (places : Places) : Prop where
  named : (layout.heap numbers).Named m places
  shaped : (layout.heap numbers).Shaped m places
  starts : layout.Starts numbers m places
  tag : layout.tag = first_tag m
  raising : ∀ place ∈ places.raise, Raising functions m first place
  catching : Catching m places
  refusing : Refusing places
  joining : Joined functions m places
  telling : ∀ place ∈ places.tells, ∃ x, Relayed functions m 1 place x ∧ Telling functions m places x
theorem Half.joins {numbers : layout.Numbers mine other functions first} (half : layout.Half numbers m places) (place : funcidx) (is : place ∈ places.join) : (layout.heap numbers).Joins m place :=
  let ⟨_, _, spelled, relayed, joining⟩ := half.joining place is; relayed.joins (Layout.joins half.shaped (half.named.spelling.symm.trans spelled) joining)
theorem Half.serves {numbers : layout.Numbers mine other functions first} (half : layout.Half numbers m places)
    (slow : ∀ ints, room = .machine ints → ∀ row : Row, row.bitwise = false → ∀ x ∈ places.slow row, (layout.heap numbers).Slow ints m row x)
    (digits : ∀ place ∈ places.digits, ∃ ints, room = .machine ints ∧ (layout.heap numbers).Counts m place ints ∧ ∀ n ∈ places.large, n ∈ ints ∧ Spellable n.natAbs)
    (equal : ∀ place ∈ places.equal, (layout.heap numbers).Equates m place) : (layout.heap numbers).Serves m places room where
  toFinds := half.starts.finds
  toNamed := half.named
  toShaped := half.shaped
  slow := slow
  raise place is := (half.raising place is).raises half.tag numbers
  catching x place is := by have := half.catching x place is; rwa [← half.tag] at this
  digits := digits
  equal := equal
  join := half.joins
  tells place is := let ⟨_, relayed, telling⟩ := half.telling place is; relayed.tells (telling.tells half.named.spelling.symm half.shaped half.starts.finds half.joins)
  refuses t code is := by
    obtain ⟨made, x, n, place, spelled, literal, size, raise, rfl⟩ := half.refusing t code is
    exact refuses_text ((half.raising place raise).raises half.tag numbers) half.shaped half.starts.finds (half.named.spelling.symm.trans spelled) literal size
/-- What the start leaves does not ask how the numbers are read further on. -/
theorem Half.alike {one two : layout.Numbers mine other functions first} (same : one.holds = two.holds) (half : layout.Half one m places) : layout.Half two m places where
  named := ⟨half.named.kept, half.named.shared, half.named.spelling, half.named.unfilled, half.named.cases, half.named.classes, half.named.lists, half.named.closures, half.named.closing, half.named.boxes⟩
  shaped := ⟨half.shaped.spelled, half.shaped.typed, half.shaped.listed, half.shaped.closed, half.shaped.keeps, half.shaped.kinds, half.shaped.boxed⟩
  starts := { half.starts with built := fun one x known =>
    let ⟨address, kept, a, b, c, d⟩ := half.starts.built one x known
    ⟨address, kept, a, b, c, fun type is => stands_alike same (d type is)⟩ }
  tag := half.tag
  raising := half.raising
  catching := half.catching
  refusing := half.refusing
  joining := half.joining
  telling := half.telling

/-- The function at this place is the runtime's for a row. -/
def DoesRow (runtime : Places) (entries : List Entry) (row : Row) (place : funcidx) : Prop := ∃ key signature, carried row = some key ∧
  signature ∈ (moduleOf Language.Forms.exported runtime entries).functions key ∧ signature.place = place ∧ signature.takes = [.int, .int] ∧ signature.gives = if row.compares then .truth else .int
/-- The function at this place is the runtime's reading of a number's digits. -/
def DigitsRead (runtime : Places) (entries : List Entry) (place : funcidx) : Prop := ∃ signature ∈ (moduleOf Language.Forms.exported runtime entries).functions (key% "int_of_digits (text) -> int"),
  signature.place = place ∧ signature.takes = [.text] ∧ signature.gives = .int
/-- The program's half has all that is asked of a heap: its slow words are the runtime's functions, which do the operations of ints. -/
theorem program_serves {kept : List Int} {program run : Places} {entries : List Entry} (allowed : Allowed kept) (apart : ∀ address, mine.has address → ¬ other.has address)
    (check : compiles Language.Forms.exported run entries = true) (installed : Installed functions m entries) (alone : run.equal = [] ∧ run.digits = []) (answered : ∀ row : Row, row.bitwise = false → ∀ place ∈ program.slow row, ∃ x, Relayed functions m 2 place x ∧ DoesRow run entries row x)
    (half : layout.Half (runtime (mine := mine) (other := other) (functions := functions) (first := first)) m run)
    (own : layout.Half (machine (first := first) (functions := functions) kept apart) m program)
    (digits : ∀ place ∈ program.digits, ∃ x, Relayed functions m 1 place x ∧ DigitsRead run entries x) (large : ∀ n ∈ program.large, n ∈ kept ∧ Spellable n.natAbs)
    (compares : ∀ place ∈ program.equal, ∃ x, Relayed functions m 2 place x ∧ Compares functions m (moduleOf Language.Forms.exported run entries) x) :
    (layout.heap (machine (first := first) (functions := functions) kept apart)).Serves m program (.machine kept) := by
  have carries := fun start => compiles_carries (room := .words) check installed ((half.alike (one := runtime) (two := runtime_from start) rfl).serves (fun _ is => by cases is) (fun _ is => by rw [alone.2] at is; cases is) fun _ is => by rw [alone.1] at is; cases is)
  have stands : ∀ {key signature}, signature ∈ (moduleOf Language.Forms.exported run entries).functions key → ∃ address, m.FUNCS[signature.place.toNat]? = some address := by
    intro key signature known
    change signature ∈ if (Language.Forms.exported.function key).isSome ∧ run.keeping key = false then (entries.filter (·.1 == key)).map (·.2.1) else [] at known
    split at known <;> try cases known
    obtain ⟨⟨_, _, f⟩, member, rfl⟩ := List.mem_map.mp known
    obtain ⟨address, _, _, _, at_address, _⟩ := installed _ _ _ (List.mem_filter.mp member).1
    exact ⟨address, at_address⟩
  exact own.serves (fun ints is row plain x among => by
    cases is
    obtain ⟨y, relayed, key, signature, is, known, place, takes, gives⟩ := answered row plain x among
    refine Relayed.computes relayed ?_
    obtain ⟨address, at_address⟩ := stands known
    rw [← place]
    exact slow_is allowed carries is at_address known takes gives) (fun place is => by
    obtain ⟨_, relayed, signature, known, rfl, takes, gives⟩ := digits place is
    obtain ⟨address, at_address⟩ := stands known
    exact ⟨kept, rfl, relayed.counts (digits_are allowed carries at_address known takes gives), large⟩) fun place is => let ⟨_, relayed, compare⟩ := compares place is; relayed.equates (equates carries compare)
rests_on program_serves
end Layout
end Language.Wasm
