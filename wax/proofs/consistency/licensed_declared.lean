/- What a block that is let in declares is what its types are stated with: the types, their cases and their recursors, each as `Pattern.added` lists them.
   This is said of `World.Blocked` itself, so it is checked beside the kernel's rules: test/wax/test_checker_proof.sh. -/
import history
import licensed_makings
namespace Language.Kernel
variable {world : World}
namespace Pattern
variable {pattern : Pattern} {written : WrittenBlock} {frame : Frame} {found : List (List CaseFound)}
/-- A type with its cases, each as it is declared, and nothing of its recursor. -/
def cased (pattern : Pattern) (place : Nat) (kin : Kin) : List (Int × Entry) := (kin.type, ⟨pattern.names, pattern.header kin, .postulate⟩, some pattern.block) :: kin.cases.map fun shape => (shape.id, ⟨pattern.names, pattern.case_type place shape, .case kin.type shape.size⟩, none)
/-- The block that is let in is the one the types are stated with, and so are the types and the cases it declares. -/
theorem Writes.added_is (settled : world.Settled) (writes : pattern.Writes written) (single : pattern.types.Nodup) (said : pattern.Says) (apart : pattern.Names fun id => id ∉ pattern.types) {types : List Term} {nesting : Nesting} {made plain : List WrittenType} {taken : Taken}
    (inducted : Inducted world pattern.names written types nesting made plain frame found taken) (none_ : nesting.added = []) :
    written.block pattern.names pattern.listed frame.indices found pattern.plain = pattern.block ∧ written.added pattern.names pattern.listed frame.indices found pattern.plain = (pattern.kinds.mapIdx pattern.cased).flatten := by
  have found_ := inducted.licensed.pattern_found settled.zeroed settled.followed (writes.closing said apart inducted none_) single said.own
  have constants_ : written.constants pattern.names pattern.listed = pattern.words := by
    refine List.ext_getElem? fun place => ?_
    rw [WrittenBlock.constants, words, List.getElem?_map, List.getElem?_map]
    cases there : pattern.kinds[place]? with
    | none => rw [List.getElem?_eq_none_iff.mpr (by rw [List.length_range, writes.long]; exact List.getElem?_eq_none_iff.mp there)]; rfl
    | some kin =>
      rw [List.getElem?_range (by rw [writes.long]; exact (List.getElem?_eq_some_iff.mp there).1)]
      simp only [Option.map_some, WrittenBlock.constant, (writes.ids_are there).1]; rfl
  have family_ : ∀ (place : Nat) kin type, pattern.kinds[place]? = some kin → written.types[place]? = some type → type.type = pattern.header kin ∧ written.family pattern.names pattern.listed frame.indices found place type = pattern.family place kin := fun place kin type there type_is => by
    obtain ⟨_, is, header, count, each⟩ := writes.each place kin there
    cases type_is.symm.trans is
    obtain ⟨_, indices, cases, cases_is, count', facts⟩ := found_ place kin there
    refine ⟨header, ?_⟩
    rw [WrittenBlock.family, Pattern.family, (writes.ids_are there).1, List.getD_eq_getElem?_getD, indices]
    refine congrArg (Family.mk kin.type kin.indices) (List.ext_getElem? fun at_ => ?_)
    rw [List.getElem?_mapIdx, List.getElem?_map]
    cases shape_is : kin.cases[at_]? with
    | none => rw [List.getElem?_eq_none_iff.mpr (count ▸ List.getElem?_eq_none_iff.mp shape_is)]; rfl
    | some shape =>
      obtain ⟨case, case_is, given_⟩ := each at_ shape shape_is
      have facts_is := List.getElem?_eq_getElem (l := cases) (count' ▸ (List.getElem?_eq_some_iff.mp shape_is).1 : at_ < _)
      rw [case_is, Option.map_some, (writes.ids_are there).2 at_ shape shape_is, fieldsFound, cases_is, Option.bind_some, facts_is, constants_, given_ _ (show pattern.words.length = _ from List.length_map _), case_itself single said apart there (List.mem_of_getElem? shape_is)]
      exact congrArg (fun size => some (⟨shape.id, size, pattern.case_type place shape⟩ : _root_.Language.Kernel.Case)) (facts at_ shape _ shape_is facts_is).1
  have none_at : ∀ place : Nat, pattern.kinds[place]? = none → written.types[place]? = none := fun place is => List.getElem?_eq_none_iff.mpr (writes.long ▸ List.getElem?_eq_none_iff.mp is)
  have block_ : written.block pattern.names pattern.listed frame.indices found pattern.plain = pattern.block := by
    rw [WrittenBlock.block, Pattern.block, writes.parameters]
    refine congrArg (fun families => (⟨pattern.names, pattern.params, families, pattern.plain⟩ : Block)) (List.ext_getElem? fun place => ?_)
    rw [List.getElem?_mapIdx, List.getElem?_mapIdx]
    cases there : pattern.kinds[place]? with
    | none => rw [none_at place there]; rfl
    | some kin =>
      obtain ⟨type, is, _⟩ := writes.each place kin there
      rw [is]; exact congrArg some (family_ place kin type there is).2
  refine ⟨block_, congrArg List.flatten (List.ext_getElem? fun place => ?_)⟩
  rw [WrittenBlock.groups, List.getElem?_mapIdx, List.getElem?_mapIdx]
  cases there : pattern.kinds[place]? with
  | none => rw [none_at place there]; rfl
  | some kin =>
    obtain ⟨type, is, _⟩ := writes.each place kin there
    obtain ⟨header, family⟩ := family_ place kin type there is
    rw [is, Option.map_some, Option.map_some, family, header, block_, Family.added, cased, Pattern.family, List.map_map]; rfl
/-- So a world has all that such types are stated with once the block and its recursors are let in: no premise of this is about what they declare but that the hypotheses of a recursor are stated at indices as these are written, and none where the types have no indices. -/
theorem _root_.Language.Kernel.World.Opens.pattern_declared (settled : world.Settled) (writes : pattern.Writes written) (single : pattern.types.Nodup) (said : pattern.Says) (apart : pattern.Names fun id => id ∉ pattern.types) {types : List Term} {nesting : Nesting} {made plain : List WrittenType} {taken : Taken}
    (inducted : Inducted world pattern.names written types nesting made plain frame found taken) (none_ : nesting.added = []) (far : taken = ⟨pattern.anywhere, pattern.plain, pattern.k⟩)
    (opens : world.Opens (written.added pattern.names pattern.listed frame.indices found taken.plain)) {told : List (Term × Recursor)} (told_ : told = pattern.kinds.mapIdx fun place kin => (pattern.recursor_type place, pattern.facts place kin))
    {recursors : List (Int × Entry)} (recursors_ : recursors = (pattern.kinds.map (·.recursor)).zip (told.map (Recursor.entry (recursor_levels taken.anywhere pattern.names)))) (opens' : (world.grown (written.added pattern.names pattern.listed frame.indices found taken.plain)).Opens recursors)
    (new : ∀ id ∈ pattern.kinds.map (·.recursor), (world.grown (written.added pattern.names pattern.listed frame.indices found taken.plain)).declared id = none) :
    pattern.Declared ((world.grown (written.added pattern.names pattern.listed frame.indices found taken.plain)).grown recursors) := by
  subst far
  have first := opens.added WrittenBlock.firm
  rw [(writes.added_is settled single said apart inducted none_).2] at first opens' new ⊢
  generalize world.grown _ = between at first opens' new ⊢
  have second := opens'.added fun one among kind => by
    rw [recursors_] at among
    obtain ⟨_, _, is⟩ := List.mem_map.mp (List.of_mem_zip among).2
    rw [← is] at kind; cases kind
  have still : ∀ one ∈ (pattern.kinds.mapIdx pattern.cased).flatten, (between.grown recursors).declared one.1 = some one.2.1 ∧ (between.grown recursors).block one.1 = one.2.2 := fun one among => by
    obtain ⟨declared, block⟩ := first.here one among
    have away := second.still one.1 fun other inside same => by
      rw [recursors_] at inside
      have := new other.1 (List.of_mem_zip inside).1
      rw [same, declared] at this; cases this
    exact ⟨away.1.trans declared, away.2.trans block⟩
  constructor
  · intro one among
    obtain ⟨_, listed_, inside⟩ := List.mem_flatten.mp among
    obtain ⟨place, is⟩ := List.mem_iff_getElem?.mp listed_
    rw [List.getElem?_mapIdx] at is
    obtain ⟨kin, there, rfl⟩ := Option.map_eq_some_iff.mp is
    rw [Pattern.own] at inside
    rcases List.mem_append.mp inside with inside | inside
    · exact (still one (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := place) (by rw [List.getElem?_mapIdx, there]; rfl), inside⟩)).1
    · obtain rfl := List.mem_singleton.mp inside
      refine (second.here _ ?_).1
      rw [recursors_, told_]
      refine List.mem_of_getElem? (i := place) (List.getElem?_zip_eq_some.mpr ⟨by rw [List.getElem?_map, there]; rfl, ?_⟩)
      rw [List.getElem?_map, List.getElem?_mapIdx, there]; rfl
  · intro id among
    obtain ⟨kin, inside, rfl⟩ := List.mem_map.mp among
    obtain ⟨place, there⟩ := List.mem_iff_getElem?.mp inside
    exact (still (kin.type, _, some pattern.block) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := place) (by rw [List.getElem?_mapIdx, there]; rfl), List.mem_cons_self ..⟩)).2
#print axioms World.Opens.pattern_declared
end Pattern
end Language.Kernel
