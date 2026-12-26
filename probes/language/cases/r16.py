p='wasm/loaded.lean'; t=open(p).read()
end='''end Layout
end Language.Wasm
'''
assert t.endswith(end)
t=t[:-len(end)]+'''
/-- The function at this place throws the text it is given, as the value raised and as its text. -/
def Raising (functions : Array funcinst) (m : moduleinst) (first : store) (x : funcidx) : Prop := ∃ address callee one gives place thrown tag type a b,
  m.FUNCS[x.toNat]? = some address ∧ functions[address]? = some callee ∧ callee.MODULE = m ∧ expanddt callee.TYPE = some (.FUNC [one] gives) ∧
    callee.CODE = .wasm ⟨place, [], [.LOCAL_GET 0, .LOCAL_GET 0, .THROW thrown]⟩ ∧ tag_z (first, ⟨#[], m⟩) thrown = some tag ∧ as_deftype tag.TYPE = some type ∧ expanddt type = some (.FUNC [a, b] [])
/-- Where a list has no item at a place, the module makes the text that says so and raises it. -/
def Refusing (places : Places) : Prop := ∀ code, places.refusal = some code → ∃ made x n place,
  places.spelling = some made ∧ places.literals.lookup noSuchItem = some x ∧ n.toNat = noSuchItem.toUTF8.size ∧ places.raise = some place ∧ code = text_code made x n ++ [.CALL place, .UNREACHABLE]

variable {layout : Layout} {mine other : layout.Side} {functions : Array funcinst} {first : Memory} {m : moduleinst} {places : Places}
theorem Raising.raises (raising : Raising functions m first x) (numbers : layout.Numbers mine other functions first) : (layout.heap numbers).Raises m x := by
  obtain ⟨address, callee, one, gives, place, thrown, tag, type, a, b, at_address, found, home, typed, code, tagged, is_type, expands⟩ := raising
  refine raises_text at_address found typed code fun s locals ready => ⟨tag, type, a, b, ?_, is_type, expands⟩
  rw [home, ← tagged]
  simp only [tag_z, show (s : store).TAGS = first.TAGS from ready.1.since.tags]

/-- What the module's start leaves for one half, and what its types are. -/
structure Half (numbers : layout.Numbers mine other functions first) (m : moduleinst) (places : Places) : Prop where
  named : (layout.heap numbers).Named m places
  shaped : (layout.heap numbers).Shaped m places
  starts : layout.Starts numbers m places
  raising : ∀ place, places.raise = some place → Raising functions m first place
  refusing : Refusing places
theorem Half.serves {numbers : layout.Numbers mine other functions first} (half : layout.Half numbers m places)
    (slow : ∀ ints, room = .machine ints → ∀ row : Row, row.bitwise = false → (layout.heap numbers).Slow ints m row (places.slow row))
    (equal : ∀ place, places.equal = some place → (layout.heap numbers).Equates m place) : (layout.heap numbers).Serves m places room where
  toFinds := half.starts.finds
  toNamed := half.named
  toShaped := half.shaped
  slow := slow
  raise place is := (half.raising place is).raises numbers
  equal := equal
  refuses code is := by
    obtain ⟨made, x, n, place, spelled, literal, size, raise, rfl⟩ := half.refusing code is
    exact refuses_text ((half.raising place raise).raises numbers) half.shaped half.starts.finds (half.named.spelling.symm.trans spelled) literal size
/-- What the start leaves does not ask how the numbers are read further on. -/
theorem Half.alike {one two : layout.Numbers mine other functions first} (same : one.holds = two.holds) (half : layout.Half one m places) : layout.Half two m places where
  named := ⟨half.named.kept, half.named.shared, half.named.spelling, half.named.unfilled, half.named.cases, half.named.classes, half.named.lists, half.named.closures, half.named.closing, half.named.boxes⟩
  shaped := ⟨half.shaped.spelled, half.shaped.typed, half.shaped.listed, half.shaped.closed, half.shaped.keeps, half.shaped.kinds, half.shaped.boxed⟩
  starts := { half.starts with built := fun word parts x known =>
    let ⟨address, kept, a, b, c, d⟩ := half.starts.built word parts x known
    ⟨address, kept, a, b, c, fun made is => stands_alike same (d made is)⟩ }
  raising := half.raising
  refusing := half.refusing

/-- A slow word of the program is the runtime's function for its row. -/
def Answered (program runtime : Places) (entries : List Entry) : Prop := ∀ row : Row, row.bitwise = false → ∃ key signature, carried row = some key ∧
  signature ∈ (moduleOf Kernel.exported runtime entries).functions key ∧ signature.place = program.slow row ∧ signature.takes = [.int, .int] ∧ signature.gives = if row.compares then .truth else .int
/-- The program's half has all that is asked of a heap: its slow words are the runtime's functions, which do the operations of ints. -/
theorem program_serves {kept : List Int} {program run : Places} {entries : List Entry} (allowed : Allowed kept) (apart : ∀ address, mine.has address → ¬ other.has address)
    (check : compiles Kernel.exported run entries = true) (installed : Installed functions m entries) (alone : run.equal = none) (answered : Answered program run entries)
    (half : layout.Half (runtime (mine := mine) (other := other) (functions := functions) (first := first)) m run)
    (own : layout.Half (machine (first := first) (functions := functions) kept apart) m program)
    (equal : ∀ place, program.equal = some place → (layout.heap (machine (first := first) (functions := functions) kept apart)).Equates m place) :
    (layout.heap (machine (first := first) (functions := functions) kept apart)).Serves m program (.machine kept) :=
  own.serves (fun ints is row plain => by
    cases is
    obtain ⟨key, signature, is, known, place, takes, gives⟩ := answered row plain
    have there : ∃ address, m.FUNCS[signature.place.toNat]? = some address := by
      simp only [moduleOf] at known
      split at known <;> try cases known
      obtain ⟨⟨_, _, f⟩, member, rfl⟩ := List.mem_map.mp known
      obtain ⟨address, _, _, _, at_address, _⟩ := installed _ _ _ (List.mem_filter.mp member).1
      exact ⟨address, at_address⟩
    obtain ⟨address, at_address⟩ := there
    rw [← place]
    exact slow_is allowed (fun start => compiles_carries (room := .words) check installed ((half.alike rfl).serves nofun fun _ is => by rw [alone] at is; cases is)) is at_address known takes gives) equal
rests_on program_serves
'''+end
open(p,'w').write(t)
