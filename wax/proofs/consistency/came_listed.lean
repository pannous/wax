/- A world that came by the rules, its types with cases as they are stated in parametric.lean, links.lean and equated.lean, is listed as the proof of its consistency asks: in the order in which these came, each is judged by the world it came into, whatever else that had, promises and quotients among it.
   This is said of `World.Came` itself, so it is checked beside the kernel's rules: test/wax/test_checker_proof.sh. -/
import history
import equations_bound
import came_settled
import came_linked
import covered
import licensed_makings
namespace Language.Kernel
variable {world : World} {all : Dependences} {waits : Int → Prop} {id : Int}

/-! ### A block is written as the types it declares are stated -/

theorem placed_exchanged {pattern : Pattern} (distinct : pattern.types.Nodup) {values : List Term} (long : values.length = pattern.kinds.length) : ∀ {t : Term} {depth : Nat}, (∀ id, t.uses id → id ∉ pattern.types) → (t.placed pattern.words depth).exchanged (pattern.standing values) = t.placed values depth := by
  have words_ : pattern.words.length = pattern.kinds.length := List.length_map _
  intro t
  induction t with
  | bound index =>
    intro depth _
    simp only [Term.placed, words_, long]
    split
    · rfl
    split
    · next low =>
      have low : pattern.kinds.length - 1 - (index - depth) < pattern.kinds.length := by omega
      rw [Pattern.words, List.getElem?_map, List.getElem?_eq_getElem low, List.getElem?_eq_getElem (long ▸ low)]
      simp only [Option.map_some, Option.getD_some, Pattern.word, Term.exchanged, Pattern.standing]
      rw [← Pattern.kin_is low, Pattern.type_place distinct low, Option.bind_some, List.getElem?_eq_getElem (long ▸ low)]; rfl
    · rfl
  | constant id levels => intro _ none_; simp only [Term.placed, Term.exchanged]; rw [Pattern.standing_none (none_ id rfl)]; rfl
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro _ none_; simp only [Term.placed, Term.exchanged]; rw [ih fun id is => none_ id (.inl is), jh fun id is => none_ id (.inr is)]
  | letIn _ _ _ ih jh kh => intro _ none_; simp only [Term.placed, Term.exchanged]; rw [ih fun id is => none_ id (.inl is), jh fun id is => none_ id (.inr (.inl is)), kh fun id is => none_ id (.inr (.inr is))]
  | projection _ _ _ ih => intro _ none_; simp only [Term.placed, Term.exchanged]; rw [ih fun id is => none_ id (.inr is)]
  | _ => intros; rfl
theorem under_uses : ∀ {count : Nat} {t : Term}, (t.under count).uses id → t.uses id
  | 0, t, is => by cases t <;> exact is
  | count + 1, t, is => by cases t <;> first | exact .inr (under_uses is) | exact is
/-- Where the block that is declared is the one these types are stated with, and none of its cases names a type of it but as a value of the block, it is written as they are. -/
theorem Pattern.Writes.of_block {pattern : Pattern} {written : WrittenBlock} {names : List String} {ids : List Int} {indices : List Nat} {found : List (List CaseFound)} {plain : Bool} (same : written.block names ids indices found plain = pattern.block) (distinct : pattern.types.Nodup)
    (headers : ∀ (place : Nat) type, written.types[place]? = some type → ∀ kin, pattern.kinds[place]? = some kin → type.type = pattern.header kin) (uses : ∀ type ∈ written.types, ∀ case ∈ type.cases, ∀ id, (case.under written.types.length).uses id → id ∉ pattern.types) : pattern.Writes written ∧ names = pattern.names ∧ plain = pattern.plain := by
  simp only [WrittenBlock.block, Pattern.block, Block.mk.injEq] at same
  obtain ⟨names_, params, families, plain_⟩ := same
  have long : written.types.length = pattern.kinds.length := by have := congrArg List.length families; simpa using this
  have at_ : ∀ (place : Nat) type kin, written.types[place]? = some type → pattern.kinds[place]? = some kin → written.family names ids indices found place type = pattern.family place kin := fun place type kin type_is kin_is => by
    have := congrArg (·[place]?) families
    simp only [List.getElem?_mapIdx, type_is, kin_is, Option.map_some, Option.some.injEq] at this; exact this
  have constants_ : written.constants names ids = pattern.words := by
    refine List.ext_getElem? fun place => ?_
    rw [WrittenBlock.constants, Pattern.words, List.getElem?_map, List.getElem?_map]
    cases there : pattern.kinds[place]? with
    | none => rw [List.getElem?_eq_none_iff.mpr (by rw [List.length_range, long]; exact List.getElem?_eq_none_iff.mp there)]; rfl
    | some kin =>
      have low := (List.getElem?_eq_some_iff.mp there).1
      rw [List.getElem?_range (long ▸ low)]
      have := congrArg Family.id (at_ place _ kin (List.getElem?_eq_getElem (long ▸ low)) there)
      simp only [Option.map_some, WrittenBlock.constant]
      rw [show ids.getD (written.first place) 0 = kin.type from this, names_]; rfl
  refine ⟨⟨params, long, fun place kin there => ?_⟩, names_, plain_⟩
  have low := (List.getElem?_eq_some_iff.mp there).1
  have type_is := List.getElem?_eq_getElem (l := written.types) (long ▸ low)
  have family := congrArg Family.cases (at_ place _ kin type_is there)
  simp only [WrittenBlock.family, Pattern.family] at family
  have count : written.types[place].cases.length = kin.cases.length := by have := congrArg List.length family; simpa using this
  refine ⟨_, type_is, headers place _ type_is kin there, count, fun at_ shape shape_is => ?_⟩
  have case_is := List.getElem?_eq_getElem (l := written.types[place].cases) (count ▸ (List.getElem?_eq_some_iff.mp shape_is).1 : at_ < _)
  refine ⟨_, case_is, fun values many => ?_⟩
  have := congrArg (·[at_]?) family
  simp only [List.getElem?_mapIdx, List.getElem?_map, case_is, shape_is, Option.map_some, Option.some.injEq, Case.mk.injEq] at this
  rw [← this.2.2, constants_, WrittenBlock.given, WrittenBlock.given]
  exact (placed_exchanged distinct many fun id is => uses _ (List.getElem_mem _) _ (List.getElem_mem _) id is).symm

/-! ### What a world is said to have -/

/-- These are the types with cases of a world, in whatever order: those of links.lean, those of parametric.lean and its equalities, no two sharing an id; and nothing in it computes at once. -/
structure World.Stated (world : World) (chains : List Links) (patterns : List Pattern) (equalities : List Equating) : Prop where
  stand : ∀ links ∈ chains, links.Right ∧ links.Declared world
  apart : chains.Pairwise fun one other => ∀ id ∈ one.ids, id ∉ other.ids
  equated : ∀ equating ∈ equalities, equating.Right ∧ equating.Declared world
  equalities_apart : equalities.Pairwise fun one other => ∀ id ∈ one.ids, id ∉ other.ids
  unlike : ∀ equating ∈ equalities, ∀ id ∈ equating.ids, ∀ links ∈ chains, id ∉ links.ids
  patterned : ∀ pattern ∈ patterns, pattern.Declared world ∧ pattern.Wider
  once : ∀ one ∈ patterns, ∀ other ∈ patterns, ∀ id ∈ one.ids, id ∈ other.ids → one = other
  beside : ∀ pattern ∈ patterns, ∀ id ∈ pattern.ids, (∀ links ∈ chains, id ∉ links.ids) ∧ ∀ equating ∈ equalities, id ∉ equating.ids
  blocks : ∀ id, world.block id ≠ none → (∃ links ∈ chains, id = links.type) ∨ (∃ pattern ∈ patterns, id ∈ pattern.types) ∨ ∃ equating ∈ equalities, id = equating.type
  cased : ∀ id declared, world.declared id = some declared → ((∃ of fields, declared.kind = .case of fields) ∨ ∃ facts, declared.kind = .recursor facts) → (∃ links ∈ chains, id ∈ links.ids) ∨ (∃ pattern ∈ patterns, id ∈ pattern.ids) ∨ ∃ equating ∈ equalities, id ∈ equating.ids
  unequal : ∀ pattern ∈ patterns, ∀ id ∈ pattern.types, ¬ pattern.block.Equates id
  shortcuts : ∀ id kind, ¬ world.shortcut id kind
/-- What is asked of such types beside the rules: what they say is said of variables they have, under ids of their own, and names no definition, no quotient and nothing only supposed; they are taken apart no further than their cases allow and than the model can, whatever levels the rules find. -/
structure Pattern.Plain (pattern : Pattern) (world : World) : Prop where
  said : pattern.Says
  distinct : pattern.names.Nodup
  apart : pattern.ids.Nodup
  own : pattern.Names fun id => id ∉ pattern.types
  cased : pattern.Names fun id => world.Cased id ∨ world.text = some (.constant id [])
  bounded : pattern.Bounded
  modest : ∀ (before : World) rank arm_rank above, (above = true → pattern.level.Same .zero) → (pattern.leveled rank arm_rank above).Fits before → (pattern.leveled rank arm_rank above).Modest
/-- In no world on the way is one of its types with cases a promise; and where the quotients were there already, the types let in have no level parameters. -/
structure World.Timely (world : World) (all : Dependences) (waits : Int → Prop) (patterns : List Pattern) : Prop where
  unpromised : ∀ (was : World) (before : Dependences) (waits' : Int → Prop), was.Came before waits' → was.Became before waits' world all waits → ∀ id, waits' id → world.block id = none
  bare : ∀ (was : World) (before : Dependences) (waits' : Int → Prop), was.Came before waits' → was.Became before waits' world all waits → was.made ≠ none → ∀ pattern ∈ patterns, (∀ id ∈ pattern.types, was.block id = none) → pattern.names = []

/-! ### What stays as it is, step by step -/

/-- What was declared and does not wait stays as it is, with its block, and never waits. -/
theorem World.Became.calm {one two : World} {a b : Dependences} {before after : Int → Prop} (h : one.Became a before two b after) : ∀ id, one.declared id ≠ none → ¬ before id → two.declared id = one.declared id ∧ two.block id = one.block id ∧ ¬ after id := by
  induction h with
  | same => exact fun _ _ calm => ⟨rfl, rfl, calm⟩
  | @declares world _ _ new _ _ _ _ _ _ kept _ _ _ _ ih =>
    intro id known calm
    obtain ⟨there, block, calm⟩ := ih id known calm
    have not : id ≠ new := fun same => calm (same ▸ kept (same ▸ there ▸ known))
    exact ⟨(World.with_apart not).trans there, (World.with_block_apart not).trans block, fun is => calm is.1⟩
  | @promises world _ _ new _ _ _ kept _ _ _ _ ih =>
    intro id known calm
    obtain ⟨there, block, calm⟩ := ih id known calm
    have not : id ≠ new := fun same => calm (same ▸ kept (same ▸ there ▸ known))
    exact ⟨(World.with_apart not).trans there, (World.with_block_apart not).trans block, fun is => is.elim calm not⟩
  | block _ vacant blocked _ ih =>
    intro id known calm
    obtain ⟨there, block, calm⟩ := ih id known calm
    obtain ⟨_, _, _, rfl, ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, opens, _, _, _, rfl, opens', _, fresh⟩, _⟩ := blocked
    have known := there ▸ known
    have apart := (opens.added WrittenBlock.firm).still id fun one among same => by
      obtain ⟨place, at_⟩ := List.getElem?_of_mem among
      rcases vacant place one at_ with none_ | ⟨is, _⟩
      · exact World.grown_declared (added := _) (same ▸ known) none_
      · exact calm (same ▸ is)
    have apart' := (opens'.added fun one among => (recursors_firm one among).1).still id fun one among same => World.grown_declared (added := _) (same ▸ known) (fresh one.1 (List.of_mem_zip (a := one.1) (b := one.2) among).1)
    exact ⟨apart'.1.trans (apart.1.trans there), apart'.2.trans (apart.2.trans block), fun is => calm is.1⟩
  | @quotients world _ _ _ equality quotient maker lifter inducter _ none_ _ opens fresh _ _ ih =>
    intro id known calm
    obtain ⟨there, block, calm⟩ := ih id known calm
    let parting : Parting := ⟨equality, quotient, maker, lifter, inducter⟩
    have still := (World.Fresh.added (added := parting.added) fresh opens Parting.blockless.1).2.2 id fun one among same => by
      have := fresh.start one among; rw [same, there] at this; exact known this
    exact ⟨still.1.trans there, still.2.trans block, calm⟩
  | literals _ _ _ _ _ _ _ _ _ _ ih | counts _ _ _ _ ih | signs _ _ _ _ ih | binds _ _ _ _ ih => exact ih
/-- The quotients of a world are its quotients for good. -/
theorem World.Became.keeps {one two : World} {a b : Dependences} {before after : Int → Prop} (h : one.Became a before two b after) {parting : Parting} (keeps : one.Keeps before (some parting)) : two.Keeps after (some parting) :=
  keeps.wider h.within ((h.within.made keeps.1.made).trans keeps.1.made.symm) h.calm
/-- What was declared and is a type with cases, a case or a recursor in the end was so already, or is a type that waited on the way. -/
theorem World.Became.cased {one two : World} {a b : Dependences} {before after : Int → Prop} (h : one.Became a before two b after) : ∀ id, one.declared id ≠ none → two.Cased id → one.Cased id ∨ two.block id ≠ none ∧ ∃ mid c between, one.Became a before mid c between ∧ mid.Became c between two b after ∧ between id := by
  induction h with
  | same => exact fun _ _ is => .inl is
  | @declares world _ _ new _ own _ _ h free kept by_ licensed apart settled ih =>
    intro id known is
    have more := World.Became.declares (first := world) (own := own) .same free kept by_ licensed apart settled
    have back : world.Cased id := by
      rcases is with is | ⟨declared, there, kind⟩
      · exact .inl fun none_ => is (by
          by_cases same : id = new
          · subst same; simpa [World.with] using none_
          · exact (World.with_block_apart same).trans none_)
      · by_cases same : id = new
        · subst same; rw [World.with_here] at there; cases there
          rcases kind with ⟨_, _, kind⟩ | ⟨_, kind⟩ <;> rw [kind] at by_ <;> cases by_
        · rw [World.with_apart same] at there; exact .inr ⟨_, there, kind⟩
    refine (ih id known back).imp_right fun ⟨there, mid, c, between, first, last, waits⟩ => ⟨?_, mid, c, between, first, last.then more, waits⟩
    obtain ⟨_, there⟩ := Option.ne_none_iff_exists'.mp there
    rw [more.within.block there]; nofun
  | @promises world _ _ new _ h free kept kind_ licensed apart settled ih =>
    intro id known is
    have more := World.Became.promises (first := world) .same free kept kind_ licensed apart settled
    have back : world.Cased id := by
      rcases is with is | ⟨declared, there, kind⟩
      · exact .inl fun none_ => is (by
          by_cases same : id = new
          · subst same; simpa [World.with] using none_
          · exact (World.with_block_apart same).trans none_)
      · by_cases same : id = new
        · subst same; rw [World.with_here] at there; cases there
          rcases kind with ⟨_, _, kind⟩ | ⟨_, kind⟩ <;> rw [kind] at kind_ <;> cases kind_
        · rw [World.with_apart same] at there; exact .inr ⟨_, there, kind⟩
    refine (ih id known back).imp_right fun ⟨there, mid, c, between, first, last, waits⟩ => ⟨?_, mid, c, between, first, last.then more, waits⟩
    obtain ⟨_, there⟩ := Option.ne_none_iff_exists'.mp there
    rw [more.within.block there]; nofun
  | @block world larger _ _ waits names written _ h vacant blocked settled ih =>
    intro id known is
    have more := World.Became.block (first := world) .same vacant blocked settled
    have known_ : world.declared id ≠ none := by
      obtain ⟨_, there⟩ := Option.ne_none_iff_exists'.mp known
      obtain ⟨_, there, _⟩ := h.within.declared (names := _) (type := _) (kind := _) there
      rw [there]; nofun
    obtain ⟨_, _, _, rfl, ⟨ids, _, _, _, _, _, frame, found, taken, _, _, _, rfl, opens, _, _, _, rfl, opens', new, fresh⟩, _⟩ := blocked
    have stands := opens.added WrittenBlock.firm
    have stands' := opens'.added fun one among => (recursors_firm one among).1
    have apart' := stands'.still id fun one among same => World.grown_declared (added := _) (same ▸ known_) (fresh one.1 (List.of_mem_zip (a := one.1) (b := one.2) among).1)
    by_cases among : ∃ one ∈ written.added names ids frame.indices found taken.plain, one.1 = id
    · obtain ⟨one, among, rfl⟩ := among
      refine .inr ⟨?_, world, _, waits, h, more, ?_⟩
      · rw [apart'.2, (stands.here one among).2]; exact fun none_ => known_ (new one among none_)
      · obtain ⟨place, at_⟩ := List.getElem?_of_mem among
        exact (vacant place one at_).elim (fun none_ => absurd none_ (World.grown_declared (added := _) known_)) (·.1)
    · have apart := stands.still id fun one inside same => among ⟨one, inside, same⟩
      have back : world.Cased id := is.imp (fun is none_ => is (apart'.2.trans (apart.2.trans none_))) fun ⟨declared, there, kind⟩ => ⟨declared, (apart'.1.trans apart.1).symm.trans there, kind⟩
      refine (ih id known back).imp_right fun ⟨there, mid, c, between, first, last, waits⟩ => ⟨?_, mid, c, between, first, last.then more, waits⟩
      rw [apart'.2, apart.2]; exact there
  | @quotients world told more_ waits_ equality quotient maker lifter inducter h none_ equates opens fresh joined settled ih =>
    intro id known is
    have more : world.Became told waits_ _ more_ waits_ := World.Became.quotients .same none_ equates opens fresh joined settled
    have known_ : world.declared id ≠ none := by
      obtain ⟨_, there⟩ := Option.ne_none_iff_exists'.mp known
      obtain ⟨_, there, _⟩ := h.within.declared (names := _) (type := _) (kind := _) there
      rw [there]; nofun
    let parting : Parting := ⟨equality, quotient, maker, lifter, inducter⟩
    have still := (World.Fresh.added (added := parting.added) fresh opens Parting.blockless.1).2.2 id fun one among same => by
      have := fresh.start one among; rw [same] at this; exact known_ this
    have back : world.Cased id := is.imp (fun is none_ => is (still.2.trans none_)) fun ⟨declared, there, kind⟩ => ⟨declared, still.1.symm.trans there, kind⟩
    refine (ih id known back).imp_right fun ⟨there, mid, c, between, first, last, waits⟩ => ⟨?_, mid, c, between, first, last.then more, waits⟩
    exact fun none_ => there (still.2.symm.trans none_)
  | @literals world _ _ _ _ _ _ h a b c d e f g i j ih => exact fun id known is => (ih id known is).imp_right fun ⟨there, mid, c', between, first, last, waits⟩ => ⟨there, mid, c', between, first, last.then (.literals .same a b c d e f g i j), waits⟩
  | @counts world _ _ _ h a b c ih => exact fun id known is => (ih id known is).imp_right fun ⟨there, mid, c', between, first, last, waits⟩ => ⟨there, mid, c', between, first, last.then (.counts .same a b c), waits⟩
  | @signs world _ _ _ _ h a b c ih => exact fun id known is => (ih id known is).imp_right fun ⟨there, mid, c', between, first, last, waits⟩ => ⟨there, mid, c', between, first, last.then (.signs .same a b c), waits⟩
  | @binds world _ _ _ _ h a b c ih => exact fun id known is => (ih id known is).imp_right fun ⟨there, mid, c', between, first, last, waits⟩ => ⟨there, mid, c', between, first, last.then (.binds .same a b c), waits⟩

/-! ### A block with its recursors as the types are stated -/

theorem Pattern.total_is {pattern : Pattern} : pattern.total = (pattern.kinds.map (·.cases.length)).sum := by
  rw [Pattern.total, Pattern.shapes, List.length_flatten]
  congr 1
  refine List.ext_getElem? fun place => ?_
  rw [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_map]
  cases pattern.kinds[place]? <;> simp
/-- A block whose types are these, and whose first recursor shares as much with the others as theirs do, had no type added for a container: what is to be shown of one would be shared too. And it is taken apart as they are. -/
theorem Recursed.plain {larger : World} {pattern : Pattern} {written : WrittenBlock} {names : List String} {types : List Term} {nesting : Nesting} {made plain : List WrittenType} {frame : Frame} {found : List (List CaseFound)} {taken : Taken} {block : Block} {levels : List Level} {nested : List Term} {levels' : List String} {ids : List Int} {told : List (Term × Recursor)}
    (inducted : Inducted world names written types nesting made plain frame found taken) (writes : pattern.Writes written) (recursed : Recursed larger block levels (nesting.closing written.parameters (made ++ plain)) nested frame taken found levels' ids told) {type : Term} {facts : Recursor} (is : told[0]? = some (type, facts)) (shared : facts.shared = pattern.shared) : nesting.added = [] ∧ facts.k = taken.k := by
  obtain ⟨m, _, _, _, _, h, _, right, _, each⟩ := recursed
  obtain ⟨licensed, _⟩ := each 0 type facts is
  refine ⟨?_, licensed.k⟩
  obtain ⟨_, unwound⟩ := inducted.unwound
  obtain ⟨_, _, _, _, params⟩ := right.parameters
  have params : m.parameters.length = pattern.params := params.trans writes.parameters
  have made_long : made.length = written.types.length := by have := unwound.long; simpa [WrittenBlock.over, WrittenBlock.turned] using this
  have types_long : ((nesting.closing written.parameters (made ++ plain)).stood m.types).types.length = (made ++ plain).length := by simp [WrittenBlock.stood, Nesting.closing, WrittenBlock.turned]
  have rows : m.minors.map List.length = (made ++ plain).map (·.cases.length) := by
    refine List.ext_getElem? fun place => ?_
    rw [List.getElem?_map, List.getElem?_map]
    by_cases low : place < (made ++ plain).length
    · have row := List.getElem?_eq_getElem (l := m.minors) (by rw [right.minors.1, types_long]; exact low : place < _)
      have type_is := List.getElem?_eq_getElem low
      have := (right.minors.2 place _ _ (by simp only [WrittenBlock.stood, Nesting.closing, WrittenBlock.turned, List.getElem?_map, type_is]; rfl) row).1
      rw [row, type_is]; simpa [WrittenType.turned] using this
    · rw [List.getElem?_eq_none (by rw [right.minors.1, types_long]; omega), List.getElem?_eq_none (by omega)]; rfl
  have own : made.map (·.cases.length) = pattern.kinds.map (·.cases.length) := by
    refine List.ext_getElem? fun place => ?_
    rw [List.getElem?_map, List.getElem?_map]
    cases there : pattern.kinds[place]? with
    | none => rw [List.getElem?_eq_none_iff.mpr (by rw [made_long, writes.long]; exact List.getElem?_eq_none_iff.mp there)]; rfl
    | some kin =>
      obtain ⟨type, type_is, _, count, _⟩ := writes.each place kin there
      have made_is := List.getElem?_eq_getElem (l := made) (by rw [made_long]; exact (List.getElem?_eq_some_iff.mp type_is).1 : place < _)
      have := (unwound.restated place _ _ (by simp only [WrittenBlock.over, WrittenBlock.turned, List.getElem?_map, type_is]; rfl) made_is).2.1
      rw [made_is]; simp only [Option.map_some, this]; simpa [WrittenType.turned] using count
  have total : m.minors.flatten.length = pattern.total + (plain.map (·.cases.length)).sum := by rw [List.length_flatten, rows, List.map_append, List.sum_append, own, Pattern.total_is]
  have count := licensed.shared
  rw [shared, Making.shared, List.length_append, List.length_append, List.length_map, params, right.motives.1, types_long, List.length_append, made_long, writes.long, total, Pattern.shared, unwound.stood.count] at count
  exact List.length_eq_zero_iff.mp (by omega)

/-! ### In the order they came -/

section
variable {chains : List Links} {patterns : List Pattern} {equalities : List Equating}
/-- A type of a block is one of those the block has. -/
theorem World.Settled.family_of (settled : world.Settled) {block : Block} (is : world.block id = some block) : id ∈ block.families.map (·.id) := let ⟨_, among, same⟩ := settled.owned id block is; List.mem_map.mpr ⟨_, among, same⟩
theorem Pattern.families_are {pattern : Pattern} : pattern.block.families.map (·.id) = pattern.types := by
  refine List.ext_getElem? fun place => ?_
  rw [Pattern.block, Pattern.types, List.getElem?_map, List.getElem?_mapIdx, List.getElem?_map]
  cases pattern.kinds[place]? <;> rfl
/-- No constant of a block's types is one of the quotients. -/
theorem Parting.uncased {parting : Parting} (declared : parting.Declared world) (blockless : ∀ id ∈ parting.ids, world.block id = none) (inside : id ∈ parting.ids) : ¬ world.Cased id ∧ ∀ known, world.declared id = some known → known.levels ≠ [] := by
  obtain ⟨entry, among, rfl⟩ := List.mem_map.mp (Parting.blockless.2 ▸ inside)
  have known := declared.each _ among
  have which : entry.2.1.levels ≠ [] ∧ (∀ of fields, entry.2.1.kind ≠ .case of fields) ∧ ∀ facts, entry.2.1.kind ≠ .recursor facts := by
    simp only [Parting.added, Quotients.parts, Quotients.entries, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl <;> exact ⟨nofun, nofun, nofun⟩
  refine ⟨fun is => ?_, fun other is => by cases known.symm.trans is; exact which.1⟩
  rcases is with is | ⟨_, there, kind⟩
  · exact is (blockless _ inside)
  · cases known.symm.trans there
    exact kind.elim (fun ⟨_, _, kind⟩ => which.2.1 _ _ kind) fun ⟨_, kind⟩ => which.2.2 _ kind
theorem Pattern.Declared.cased {pattern : Pattern} (declared : pattern.Declared world) (inside : id ∈ pattern.ids) : world.Cased id := by
  obtain ⟨one, among_, rfl⟩ := List.mem_map.mp inside
  have known := declared.each _ among_
  rcases declared.kinds inside known with ⟨type, _⟩ | kind | ⟨_, _, kind⟩
  · exact .inl (by rw [declared.block _ type]; nofun)
  · exact .inr ⟨_, known, .inl kind⟩
  · exact .inr ⟨_, known, .inr ⟨_, kind⟩⟩
theorem Links.Declared.cased {links : Links} (declared : links.Declared world) (inside : id ∈ links.ids) : world.Cased id := by
  obtain ⟨one, there, rfl⟩ := List.mem_map.mp inside
  have known := declared.each _ there
  simp only [Links.added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at there
  rcases there with (rfl | ⟨_, _, rfl⟩) | rfl
  · exact .inl (by rw [declared.block]; nofun)
  · exact .inr ⟨_, known, .inl ⟨_, _, rfl⟩⟩
  · exact .inr ⟨_, known, .inr ⟨_, rfl⟩⟩
theorem Equating.Declared.cased {equating : Equating} (declared : equating.Declared world) (inside : id ∈ equating.ids) : world.Cased id := by
  have each := declared.each
  simp only [Equating.added, List.forall_mem_cons] at each
  simp only [Equating.ids, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl
  · exact .inl (by rw [declared.block]; nofun)
  · exact .inr ⟨_, each.2.1, .inl ⟨_, _, rfl⟩⟩
  · exact .inr ⟨_, each.2.2.1, .inr ⟨_, rfl⟩⟩
theorem Pattern.types_apart {pattern : Pattern} (apart : pattern.ids.Nodup) : pattern.types.Nodup := by
  have general : ∀ (kinds : List Kin) (own : Nat → Kin → List (Int × Entry)), (∀ place kin, ∃ rest, (own place kin).map (·.1) = kin.type :: rest) → (kinds.map (·.type)).Sublist ((kinds.mapIdx own).flatten.map (·.1)) := by
    intro kinds
    induction kinds with
    | nil => exact fun _ _ => .slnil
    | cons kin rest ih =>
      intro own each
      obtain ⟨more, is⟩ := each 0 kin
      rw [List.map_cons, List.mapIdx_cons, List.flatten_cons, List.map_append, is, List.cons_append]
      exact ((ih (fun place => own (place + 1)) fun place => each (place + 1)).trans (List.sublist_append_right ..)).cons_cons _
  exact apart.sublist (general _ _ fun place kin => ⟨_, rfl⟩)
/-- What a case or a recursor of these types is of is one of them. -/
theorem Pattern.Declared.owner {pattern : Pattern} (declared : pattern.Declared world) (inside : id ∈ pattern.ids) {known : Kernel.Declared} (is : world.declared id = some known) : (∀ of fields, known.kind = .case of fields → of ∈ pattern.types) ∧ ∀ facts, known.kind = .recursor facts → facts.of ∈ pattern.types := by
  obtain ⟨one, among, rfl⟩ := List.mem_map.mp inside
  cases (declared.each _ among).symm.trans is
  obtain ⟨s, own⟩ := Pattern.added_own among
  rcases Pattern.own_is own with rfl | ⟨_, rfl⟩ | rfl
  · exact ⟨nofun, nofun⟩
  · exact ⟨fun _ _ is => by cases is; exact Pattern.type_of_types s, nofun⟩
  · exact ⟨nofun, fun _ is => by cases is; exact Pattern.type_of_types s⟩
theorem Links.Declared.owner {links : Links} (declared : links.Declared world) (inside : id ∈ links.ids) {known : Kernel.Declared} (is : world.declared id = some known) {facts : Recursor} (kind : known.kind = .recursor facts) : facts.of = links.type := by
  obtain ⟨one, there, rfl⟩ := List.mem_map.mp inside
  cases (declared.each _ there).symm.trans is
  simp only [Links.added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at there
  rcases there with (rfl | ⟨_, _, rfl⟩) | rfl <;> cases kind
  rfl
theorem Equating.Declared.owner {equating : Equating} (declared : equating.Declared world) (inside : id ∈ equating.ids) {known : Kernel.Declared} (is : world.declared id = some known) {facts : Recursor} (kind : known.kind = .recursor facts) : facts.of = equating.type := by
  have each := declared.each
  simp only [Equating.added, List.forall_mem_cons] at each
  simp only [Equating.ids, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl
  · cases each.1.symm.trans is; cases kind
  · cases each.2.1.symm.trans is; cases kind
  · cases each.2.2.1.symm.trans is; cases kind; rfl
/-- The type of the texts is none of a block's constants. -/
theorem World.Kept.text_uncased (kept : world.Kept) (is : world.text = some (.constant id [])) : ¬ world.Cased id := fun cased => by
  obtain ⟨_, declared, same, known, _, kind, blockless⟩ := kept.texts _ is
  cases same
  rcases cased with block | ⟨_, there, which⟩
  · exact block blockless
  · cases known.symm.trans there; rw [kind] at which; exact which.elim (fun ⟨_, _, is⟩ => nomatch is) fun ⟨_, is⟩ => nomatch is
theorem Pattern.Names.both {pattern : Pattern} {one other : Int → Prop} (a : pattern.Names one) (b : pattern.Names other) : pattern.Names fun id => one id ∧ other id :=
  ⟨fun place low id is => ⟨a.params place low id is, b.params place low id is⟩, fun kin among place low id is => ⟨a.indices kin among place low id is, b.indices kin among place low id is⟩, fun kin among shape inside place low id is => ⟨a.fields kin among shape inside place low id is, b.fields kin among shape inside place low id is⟩,
    fun kin among shape inside own few place low id is => ⟨a.arms kin among shape inside own few place low id is, b.arms kin among shape inside own few place low id is⟩, fun kin among shape inside own few i less id is => ⟨a.aims kin among shape inside own few i less id is, b.aims kin among shape inside own few i less id is⟩, fun kin among shape inside i less id is => ⟨a.targets kin among shape inside i less id is, b.targets kin among shape inside i less id is⟩⟩
/-- The first recursor of a block is of the first of its types. -/
theorem Recursed.first_of {larger : World} {written : WrittenBlock} {names : List String} {ids : List Int} {indices : List Nat} {found : List (List CaseFound)} {again : Bool} {plain : WrittenBlock} {nested : List Term} {frame : Frame} {taken : Taken} {levels : List String} {recursor_ids : List Int} {told : List (Term × Recursor)}
    (recursed : Recursed larger (written.block names ids indices found again) (names.map .parameter) plain nested frame taken found levels recursor_ids told) {first : WrittenType} (first_is : written.types[0]? = some first) {type : Term} {facts : Recursor} (is : told[0]? = some (type, facts)) : facts.of = ids.getD (written.first 0) 0 := by
  obtain ⟨m, _, news, _, _, h, ⟨_, _, m_is, _⟩, _, _, each⟩ := recursed
  obtain ⟨licenses, -⟩ := each 0 type facts is
  have types_is : m.types = ((written.block names ids indices found again).families.map fun family => Term.constant family.id (names.map .parameter)) ++ news.map .free := congrArg Making.types m_is
  have family_is : (written.block names ids indices found again).families[0]? = some (written.family names ids indices found 0 first) := by simp [WrittenBlock.block, List.getElem?_mapIdx, first_is]
  have low := (List.getElem?_eq_some_iff.mp family_is).1
  obtain ⟨_, _, major_right, -, _, _, turns, head⟩ := licenses.type
  rw [major_right.is, Making.type, List.getD_eq_getElem?_getD, types_is, List.getElem?_append_left (by simpa using low), List.getElem?_map, family_is] at turns
  have := turns.head_constant (by rw [Term.head_applied]; rfl)
  rw [head] at this
  exact (Term.constant.inj this).1
/-- A layer that came by a time: one of these types, with whatever levels the rules found, whose block was there. -/
def World.Has (world : World) (patterns : List Pattern) (layer : Layer) : Prop := ∃ pattern ∈ patterns, (∃ rank arm_rank above, layer = .types (pattern.leveled rank arm_rank above)) ∧ ∃ id ∈ pattern.types, world.block id ≠ none
theorem World.Has.ids {layer : Layer} (has : world.Has patterns layer) (inside : id ∈ layer.ids) : ∃ pattern ∈ patterns, id ∈ pattern.ids ∧ ∃ id ∈ pattern.types, world.block id ≠ none := by
  obtain ⟨pattern, among, ⟨_, _, _, rfl⟩, came⟩ := has
  exact ⟨pattern, among, by rw [Layer.ids, Pattern.ids, Pattern.leveled_added] at inside; exact inside, came⟩
/-- The layers of a world as far as it came by a time. -/
def World.Upto (world was : World) (chains : List Links) (patterns : List Pattern) (equalities : List Equating) (layers : List Layer) : Prop :=
  world.Laid chains equalities layers ∧ (∀ layer ∈ layers, was.Has patterns layer) ∧ ∀ id, was.block id ≠ none → world.ground chains layers equalities id
/-- One block more. -/
theorem World.Upto.more (stated : world.Stated chains patterns equalities) (settled : world.Settled) (kept : world.Kept) (each : ∀ pattern ∈ patterns, pattern.Plain world) (timely : world.Timely all waits patterns) {was larger : World} {before more : Dependences} {waits' : Int → Prop} {names : List String} {written : WrittenBlock} {added : List (Int × Entry)}
    (came : was.Came before waits') (vacant : was.Vacant waits' added) (blocked : before.Blocked was names written added larger more) (settled' : larger.Settled) (rest : larger.Became more (Unkept waits' added) world all waits) {older : List Layer} (upto : world.Upto was chains patterns equalities older) : ∃ layers, world.Upto larger chains patterns equalities layers := by
  have onward : was.Became before waits' world all waits := World.Became.then (.block .same vacant blocked settled') rest
  obtain ⟨laid, has, covers⟩ := upto
  obtain ⟨recursors, _, away, rfl, ⟨ids, recursor_ids, types, nesting, made, plain, frame, found, taken, told, enough, inducted, rfl, opens, _, recursed, told_long, rfl, opens', new, fresh⟩, _, _⟩ := blocked
  have within := onward.within
  have settled_ := came.settled_counted.1
  have stands := opens.added WrittenBlock.firm
  have stands' := opens'.added fun one among => (recursors_firm one among).1
  have inner := opens.within.then opens'.within
  -- the first of its types, and what it is stated as
  obtain ⟨_, _, first_is, _⟩ := inducted.opened
  have some_ : 0 < written.types.length := by have := (List.getElem?_eq_some_iff.mp first_is).1; simpa [WrittenBlock.over, WrittenBlock.turned] using this
  let block := written.block names ids frame.indices found taken.plain
  have entry : ∀ (place : Nat) type, written.types[place]? = some type → ((ids.getD (written.first place) 0, ⟨names, type.type, .postulate⟩, some block) : Int × Entry) ∈ written.added names ids frame.indices found taken.plain := fun place type is => WrittenBlock.added_among.mpr ⟨place, type, is, List.mem_cons_self⟩
  have blocks_ : ∀ one ∈ written.added names ids frame.indices found taken.plain, one.2.2 ≠ none → ∃ (place : Nat) (type : WrittenType), written.types[place]? = some type ∧ one = (ids.getD (written.first place) 0, ⟨names, type.type, .postulate⟩, some block) := fun one among some_ => by
    obtain ⟨place, type, is, inside⟩ := WrittenBlock.added_among.mp among
    rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨place, type, is, rfl⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside; exact absurd rfl some_
  have here : ∀ (place : Nat) type, written.types[place]? = some type → world.block (ids.getD (written.first place) 0) = some block ∧ was.block (ids.getD (written.first place) 0) = none ∧ ∃ now, world.declared (ids.getD (written.first place) 0) = some ⟨names, type.type, now⟩ := fun place type is => by
    have among := entry place type is
    have there := stands.here _ among
    obtain ⟨_, there', _⟩ := opens'.within.declared there.1
    obtain ⟨now, there', _⟩ := rest.within.declared there'
    exact ⟨rest.within.block (opens'.within.block there.2), (stands.fresh _ among).1, now, there'⟩
  have parts : ∀ id, ((was.grown (written.added names ids frame.indices found taken.plain)).grown (recursor_ids.zip (told.map (Recursor.entry (recursor_levels taken.anywhere names))))).block id ≠ none → was.block id ≠ none ∨ world.block id = some block := fun id is => by
    have one : (was.grown (written.added names ids frame.indices found taken.plain)).block id ≠ none := by
      by_cases among : ∃ one ∈ recursor_ids.zip (told.map (Recursor.entry (recursor_levels taken.anywhere names))), one.1 = id
      · obtain ⟨one, among, rfl⟩ := among
        obtain ⟨_, _, same⟩ := List.mem_map.mp (List.of_mem_zip (a := one.1) (b := one.2) among).2
        rw [(stands'.here one among).2, ← same] at is; exact absurd rfl is
      · rw [(stands'.still id fun one inside same => among ⟨one, inside, same⟩).2] at is; exact is
    by_cases among : ∃ one ∈ written.added names ids frame.indices found taken.plain, one.1 = id
    · obtain ⟨entry_, among, rfl⟩ := among
      rw [(stands.here entry_ among).2] at one
      obtain ⟨place, type, type_is, rfl⟩ := blocks_ entry_ among one
      exact .inr (here place type type_is).1
    · rw [(stands.still id fun one inside same => among ⟨one, inside, same⟩).2] at one; exact .inl one
  obtain ⟨known, new_, _⟩ := here 0 _ (List.getElem?_eq_getElem some_)
  have has_ : ∀ layer ∈ older, ((was.grown (written.added names ids frame.indices found taken.plain)).grown (recursor_ids.zip (told.map (Recursor.entry (recursor_levels taken.anywhere names))))).Has patterns layer := fun layer among => by
    obtain ⟨pattern, listed, is, id, inside, block⟩ := has layer among
    obtain ⟨_, block⟩ := Option.ne_none_iff_exists'.mp block
    exact ⟨pattern, listed, is, id, inside, by rw [inner.block block]; nofun⟩
  -- where it is one without parameters or an equality it is no layer
  have beside (cover : ∀ id, world.block id = some block → world.ground chains [] equalities id) : ∃ layers, world.Upto ((was.grown (written.added names ids frame.indices found taken.plain)).grown (recursor_ids.zip (told.map (Recursor.entry (recursor_levels taken.anywhere names))))) chains patterns equalities layers :=
    ⟨older, laid, has_, fun id is => (parts id is).elim (covers id) fun is => (cover id is).imp_left (Or.imp_right (Or.imp_left fun ⟨_, none_, _⟩ => nomatch none_))⟩
  rcases stated.blocks _ (by rw [known]; nofun) with ⟨links, among, is⟩ | ⟨pattern, among, is⟩ | ⟨equating, among, is⟩
  · refine beside fun id there => .inl (.inl ⟨links, among, ?_⟩)
    have same : links.block = block := Option.some.inj ((is ▸ (stated.stand _ among).2.block).symm.trans known)
    have := settled.family_of there
    rw [← same] at this
    obtain rfl : id = links.type := by simpa [Links.block] using this
    exact List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩
  rotate_left
  · refine beside fun id there => .inl (.inr (.inr ⟨equating, among, ?_⟩))
    have same : equating.block = block := Option.some.inj ((is ▸ (stated.equated _ among).2.block).symm.trans known)
    have := settled.family_of there
    rw [← same] at this
    obtain rfl : id = equating.type := by simpa [Equating.block] using this
    exact List.mem_cons_self
  obtain ⟨declared, wider⟩ := stated.patterned _ among
  have as_ := each _ among
  have same : block = pattern.block := Option.some.inj (known.symm.trans (declared.block _ is))
  have single : pattern.types.Nodup := Pattern.types_apart as_.apart
  have own_types : ∀ id ∈ pattern.types, ∃ (place : Nat) (type : WrittenType), written.types[place]? = some type ∧ id = ids.getD (written.first place) 0 := fun id inside => by
    rw [← Pattern.families_are, ← same] at inside
    obtain ⟨family, listed, rfl⟩ := List.mem_map.mp inside
    obtain ⟨place, at_⟩ := List.getElem?_of_mem listed
    obtain ⟨type, type_is, rfl⟩ := WrittenBlock.family_at at_
    exact ⟨place, type, type_is, rfl⟩
  have fresh_ : ∀ id ∈ pattern.types, was.block id = none := fun id inside => by obtain ⟨place, type, type_is, rfl⟩ := own_types id inside; exact (here place type type_is).2.1
  -- it is written as they are
  have writes_ := Pattern.Writes.of_block (written := written) same single (fun place type type_is kin there => by
      have low := (List.getElem?_eq_some_iff.mp there).1
      have kin_ : pattern.kin place = kin := (Pattern.kin_is low).trans (List.getElem?_eq_some_iff.mp there).2
      have id_ : ids.getD (written.first place) 0 = kin.type := by
        have := congrArg (fun block : Block => (block.families[place]?).map (·.id)) same
        simpa [block, WrittenBlock.block, Pattern.block, List.getElem?_mapIdx, type_is, there, WrittenBlock.family, Pattern.family] using this
      obtain ⟨_, _, _, is⟩ := here place type type_is
      have own := declared.type_is ⟨place, low⟩
      rw [id_] at is
      simp only [kin_] at own
      exact congrArg Declared.type (Option.some.inj (is.symm.trans own))) fun type among case inside id used types_ => by
    obtain ⟨place, _, type_is, rfl⟩ := own_types id types_
    have declared_ : was.declared (ids.getD (written.first place) 0) ≠ none := by
      obtain ⟨⟨_, _, typed, _⟩, _⟩ := inducted.typing _ (List.mem_map_of_mem among) _ (List.mem_map_of_mem inside)
      exact typed.uses (Term.placed_uses used)
    exact (away _ (entry place _ type_is) ⟨Uses written.terms, True⟩ fun _ => .rfl).1 _ ⟨case, List.mem_flatMap.mpr ⟨type, among, List.mem_cons_of_mem _ inside⟩, under_uses used⟩ _ (entry place _ type_is) declared_ .here
  obtain ⟨writes, rfl, plain_⟩ := writes_
  -- its first recursor is one of theirs
  obtain ⟨told0, told_is⟩ : ∃ one, told[0]? = some one := ⟨_, List.getElem?_eq_getElem (by
    obtain ⟨_, _, _, _, _, _, _, _, long, _⟩ := id recursed
    obtain ⟨_, unwound⟩ := inducted.unwound
    have := unwound.long
    simp only [WrittenBlock.over, WrittenBlock.turned, List.length_map] at this
    rw [long]; simp only [Nesting.closing, WrittenBlock.turned, List.length_map, List.length_append]; omega)⟩
  obtain ⟨type0, facts0⟩ := told0
  have of_ := recursed.first_of (List.getElem?_eq_getElem some_) told_is
  have low0 : 0 < recursor_ids.length := told_long ▸ (List.getElem?_eq_some_iff.mp told_is).1
  have recursor_ := (stands'.here (recursor_ids[0], Recursor.entry (recursor_levels taken.anywhere pattern.names) (type0, facts0)) (List.mem_of_getElem? (i := 0) (List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem low0, by rw [List.getElem?_map, told_is]; rfl⟩))).1
  have recursor_ := rest.within.known recursor_ nofun
  obtain ⟨s, id_, kind_⟩ : ∃ s : Fin pattern.kinds.length, recursor_ids[0] = (pattern.kin s).recursor ∧ facts0 = pattern.facts s (pattern.kin s) := by
    rcases stated.cased _ _ recursor_ (.inr ⟨_, rfl⟩) with ⟨links, listed, inside⟩ | ⟨other, listed, inside⟩ | ⟨equating, listed, inside⟩
    · have := (stated.stand _ listed).2.owner inside recursor_ rfl
      exact absurd (by rw [of_.symm.trans this]; exact List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩) ((stated.beside _ among _ (Pattern.types_among is)).1 links listed)
    · have := ((stated.patterned _ listed).1.owner inside recursor_).2 _ rfl
      obtain rfl := stated.once _ listed _ among _ (Pattern.types_among this) (by rw [of_]; exact Pattern.types_among is)
      rcases (stated.patterned _ listed).1.kinds inside recursor_ with ⟨_, kind⟩ | ⟨_, _, kind⟩ | ⟨s, same, kind⟩
      · cases kind
      · cases kind
      · cases kind; exact ⟨s, same, rfl⟩
    · have := (stated.equated _ listed).2.owner inside recursor_ rfl
      exact absurd (by rw [of_.symm.trans this]; exact List.mem_cons_self) ((stated.beside _ among _ (Pattern.types_among is)).2 equating listed)
  have anywhere_ : taken.anywhere = pattern.anywhere := by
    have := congrArg Declared.levels (Option.some.inj ((id_ ▸ recursor_).symm.trans (declared.recursor_is s)))
    have := congrArg List.length this
    simp only [recursor_levels, Pattern.levels] at this
    revert this
    cases taken.anywhere <;> cases pattern.anywhere <;> simp
  obtain ⟨none_, k_⟩ := Recursed.plain inducted writes recursed told_is (by rw [kind_]; rfl)
  have far : taken = ⟨pattern.anywhere, pattern.plain, pattern.k⟩ := by
    have k_ : pattern.k = taken.k := by rw [← k_, kind_]; rfl
    cases taken; simp only at anywhere_ plain_ k_; rw [anywhere_, plain_, k_]
  have closing := writes.closing as_.said as_.own inducted none_
  obtain ⟨rank, arm_rank, above, zero, fits, right⟩ := inducted.licensed.fits settled_ closing single as_.said as_.own as_.distinct as_.apart (inducted.licensed.bounded settled_ closing single as_.said far)
  have right := right (as_.modest was rank arm_rank above zero fits)
  -- what was a type with cases, a case or a recursor is of the layers there are
  have uncased : ∀ id, world.Cased id → world.text ≠ some (.constant id []) := fun id cased text => kept.text_uncased text cased
  have reach : ∀ id, was.Cased id → world.ground chains older equalities id := fun id is => by
    rcases is with block | ⟨known, there, kind⟩
    · exact covers id block
    have there' := within.known (names := known.levels) (type := known.type) (kind := known.kind) there (by rcases kind with ⟨_, _, same⟩ | ⟨_, same⟩ <;> rw [same] <;> nofun)
    rcases stated.cased id known there' kind with ⟨links, listed, inside⟩ | ⟨other, listed, inside⟩ | ⟨equating, listed, inside⟩
    · exact .inl (.inl ⟨links, listed, inside⟩)
    · have owner := (stated.patterned _ listed).1.owner inside there'
      obtain ⟨of, of_types, of_block⟩ : ∃ of ∈ other.types, was.block of ≠ none := by
        rcases kind with ⟨of, fields, same⟩ | ⟨facts, same⟩
        · obtain ⟨_, block⟩ := (settled_.owners id known there).2 of fields same
          exact ⟨of, owner.1 of fields same, by rw [block]; nofun⟩
        · obtain ⟨_, block⟩ := (settled_.owners id known there).1 facts same
          exact ⟨facts.of, owner.2 facts same, by rw [block]; nofun⟩
      rcases covers of of_block with (⟨links, listed', inside'⟩ | ⟨layer, listed', inside'⟩ | ⟨equating, listed', inside'⟩) | text
      · exact absurd inside' ((stated.beside _ listed _ (Pattern.types_among of_types)).1 links listed')
      · obtain ⟨again, listed'', ⟨_, _, _, rfl⟩, _⟩ := has layer listed'
        rw [Layer.ids, Pattern.ids, Pattern.leveled_added] at inside'
        obtain rfl := stated.once _ listed'' _ listed _ inside' (Pattern.types_among of_types)
        exact .inl (.inr (.inl ⟨_, listed', by rw [Layer.ids, Pattern.ids, Pattern.leveled_added]; exact inside⟩))
      · exact absurd inside' ((stated.beside _ listed _ (Pattern.types_among of_types)).2 equating listed')
      · exact absurd text (uncased of ((stated.patterned _ listed).1.cased (Pattern.types_among of_types)))
    · exact .inl (.inr (.inr ⟨equating, listed, inside⟩))
  have names : (pattern.leveled rank arm_rank above).Names fun id => (world.only (world.ground chains older equalities)).declared id ≠ none := (fits.names.both as_.cased.leveled).wider fun id ⟨known, is⟩ => by
    obtain ⟨⟨_, _, _⟩, there⟩ := Option.ne_none_iff_exists'.mp known
    obtain ⟨_, there, _⟩ := within.declared there
    refine Option.ne_none_iff_exists'.mpr ⟨_, World.only_declared.mpr ⟨?_, there⟩⟩
    rcases is with is | text
    · rcases onward.cased id known is with is | ⟨block, mid, _, _, first, last, waits⟩
      · exact reach id is
      · exact absurd (timely.unpromised mid _ _ (World.Became.then came first) last id waits) block
    · exact .inr text
  obtain ⟨parting, keeps, grew⟩ := came.grew
  have judged : (pattern.leveled rank arm_rank above).Judged world chains older equalities := by
    obtain ⟨values, grew⟩ := grew (world.basis chains older equalities parting) (fun id is => .inl (reach id is)) fun one among id inside => .inr ⟨one, among, inside⟩
    refine ⟨names, was, parting, _, values, within, fun id is => ⟨covers id is, fun _ => ?_⟩, ⟨fun one among => ?_, fun one among id inside ground => ?_⟩, fun one among' => ?_, grew, fits⟩
    · obtain ⟨block, there⟩ := Option.ne_none_iff_exists'.mp is
      obtain ⟨_, there⟩ := came.settled_counted.2.blocks settled_ id block there
      rw [there]; nofun
    · cases among
      obtain ⟨declared, distinct, _, _, there, equates⟩ := onward.keeps keeps
      exact ⟨distinct, declared, World.equating_of (fun links listed => (stated.stand links listed).2) (fun other listed => (stated.patterned other listed).1) stated.unequal (stated.blocks _) there equates⟩
    · cases among
      obtain ⟨declared, _, apart, _⟩ := onward.keeps keeps
      obtain ⟨never, levels⟩ := Parting.uncased declared (fun id inside => (apart id inside).1) inside
      rcases ground with (⟨links, listed, inside⟩ | ⟨layer, listed, inside⟩ | ⟨equating, listed, inside⟩) | text
      · exact never ((stated.stand _ listed).2.cased inside)
      · obtain ⟨other, listed, inside, _⟩ := (has layer listed).ids inside
        exact never ((stated.patterned _ listed).1.cased inside)
      · exact never ((stated.equated _ listed).2.cased inside)
      · obtain ⟨_, declared, same, known, type, kind, _⟩ := kept.texts _ text
        cases same
        exact levels _ (settled.text_is text known type kind) rfl
    · cases among'
      exact ⟨timely.bare was _ _ came onward (by rw [keeps.1.made]; nofun) pattern among fresh_, keeps.1⟩
  have own_ids : (Layer.types (pattern.leveled rank arm_rank above)).ids = pattern.ids := by rw [Layer.ids, Pattern.ids, Pattern.leveled_added]; rfl
  refine ⟨.types (pattern.leveled rank arm_rank above) :: older, .more laid (fun id inside ground => ?_) ⟨right, declared.leveled, wider.leveled, judged⟩, fun layer listed => ?_, fun id block => World.ground_more.mpr ((parts id block).elim (fun is => .inr (covers id is)) fun there => .inl ?_)⟩
  · rw [own_ids] at inside
    rcases ground with (⟨links, listed, inside'⟩ | ⟨layer, listed, inside'⟩ | ⟨equating, listed, inside'⟩) | text
    · exact (stated.beside _ among _ inside).1 links listed inside'
    · obtain ⟨other, listed, inside', type, type_in, there⟩ := (has layer listed).ids inside'
      obtain rfl := stated.once _ listed _ among _ inside' inside
      exact there (fresh_ type type_in)
    · exact (stated.beside _ among _ inside).2 equating listed inside'
    · exact uncased id (declared.cased inside) text
  · rcases List.mem_cons.mp listed with rfl | listed
    · exact ⟨pattern, among, ⟨_, _, _, rfl⟩, _, is, by rw [opens'.within.block (stands.here _ (entry 0 _ (List.getElem?_eq_getElem some_))).2]; nofun⟩
    · exact has_ layer listed
  · have := settled.family_of there
    rw [same, Pattern.families_are] at this
    rw [own_ids]; exact Pattern.types_among this
/-- So a world that came by the rules has its types with cases laid out as `World.Listed` asks, whatever promises were made and kept on the way. -/
theorem World.Came.listed (came : world.Came all waits) (stated : world.Stated chains patterns equalities) (each : ∀ pattern ∈ patterns, pattern.Plain world) (timely : world.Timely all waits patterns) : ∃ layers, world.Listed chains layers equalities ∧ ∀ layer ∈ layers, world.Has patterns layer := by
  have settled := came.settled_counted.1
  have upto : ∀ {was : World} {before : Dependences} {waits' : Int → Prop}, was.Came before waits' → was.Became before waits' world all waits → ∃ layers, world.Upto was chains patterns equalities layers := by
    intro was before waits' first
    -- a step that changes no block changes no layer
    have still {one two : World} (same : two.block = one.block) : (∃ layers, world.Upto one chains patterns equalities layers) → ∃ layers, world.Upto two chains patterns equalities layers := fun ⟨layers, laid, has, covers⟩ => ⟨layers, laid, fun layer among => let ⟨pattern, listed, is, id, inside, block⟩ := has layer among; ⟨pattern, listed, is, id, inside, by rw [same]; exact block⟩, fun id => by rw [same]; exact covers id⟩
    induction first with
    | same => exact fun _ => ⟨[], .none, nofun, fun id is => absurd rfl is⟩
    | declares _ free kept by_ licensed apart settled ih => exact fun rest => still rfl (ih (World.Became.then (.declares .same free kept by_ licensed apart settled) rest))
    | promises _ free kept kind licensed apart settled ih => exact fun rest => still rfl (ih (World.Became.then (.promises .same free kept kind licensed apart settled) rest))
    | block came' vacant blocked settled' ih => exact fun rest => let ⟨_, upto⟩ := ih (World.Became.then (.block .same vacant blocked settled') rest); World.Upto.more stated settled came.kept each timely came' vacant blocked settled' rest upto
    | @quotients world' _ _ _ equality quotient maker lifter inducter came_ none_ equates opens fresh joined settled ih =>
      refine fun rest => still (funext fun id => ?_) (ih (World.Became.then (.quotients .same none_ equates opens fresh joined settled) rest))
      let parting : Parting := ⟨equality, quotient, maker, lifter, inducter⟩
      obtain ⟨_, here, still⟩ := World.Fresh.added (added := parting.added) fresh opens Parting.blockless.1
      by_cases among : ∃ one ∈ parting.added, one.1 = id
      · obtain ⟨one, among, rfl⟩ := among
        refine (here one among).2.trans (Option.eq_none_iff_forall_ne_some.mpr fun block there => ?_).symm
        obtain ⟨settled, counted⟩ := World.Came.settled_counted came_
        obtain ⟨_, known⟩ := counted.blocks settled _ block there
        exact absurd ((fresh.start one among).symm.trans known) nofun
      · exact (still id fun one inside same => among ⟨one, inside, same⟩).2
    | literals _ a b c d e f g i j ih => exact fun rest => still rfl (ih (World.Became.then (.literals .same a b c d e f g i j) rest))
    | counts _ a b c ih => exact fun rest => still rfl (ih (World.Became.then (.counts .same a b c) rest))
    | signs _ a b c ih => exact fun rest => still rfl (ih (World.Became.then (.signs .same a b c) rest))
    | binds _ a b c ih => exact fun rest => still rfl (ih (World.Became.then (.binds .same a b c) rest))
  obtain ⟨layers, laid, has, covers⟩ := upto came .same
  refine ⟨layers, ⟨stated.stand, stated.apart, stated.equated, stated.equalities_apart, stated.unlike, laid, fun id is => ?_, stated.shortcuts⟩, has⟩
  refine (stated.blocks id is).imp_right (Or.imp_left fun ⟨pattern, among, inside⟩ => ?_)
  rcases covers id is with (⟨links, listed, inside'⟩ | ⟨layer, listed, inside'⟩ | ⟨equating, listed, inside'⟩) | text
  · exact absurd inside' ((stated.beside _ among _ (Pattern.types_among inside)).1 links listed)
  · obtain ⟨other, listed', ⟨_, _, _, rfl⟩, _⟩ := has layer listed
    rw [Layer.ids, Pattern.ids, Pattern.leveled_added] at inside'
    obtain rfl := stated.once _ listed' _ among _ inside' (Pattern.types_among inside)
    exact ⟨_, listed, by rw [Pattern.leveled_types]; exact inside⟩
  · exact absurd inside' ((stated.beside _ among _ (Pattern.types_among inside)).2 equating listed)
  · exact absurd ((stated.patterned _ among).1.cased (Pattern.types_among inside)) (came.kept.text_uncased text)
#print axioms World.Came.listed
/-- And so such a world is all that `consistent_world` asks but for the functions computed at once: what is left to ask of it is what its types with cases are, and when they came. -/
theorem World.Came.stated_linked (came : world.Came all waits) (stated : world.Stated chains patterns equalities) (each : ∀ pattern ∈ patterns, pattern.Plain world) (timely : world.Timely all waits patterns) :
    ∃ layers parting, world.Linked chains layers equalities ∧ world.Divided chains layers equalities parting ∧ (∃ values, world.Grew (world.basis chains layers equalities parting) (all.beside (world.basis chains layers equalities parting)) values) ∧
      (world.Supposes_nothing → ∀ id declared, world.declared id = some declared → declared.kind = .postulate → world.block id ≠ none ∨ world.text = some (.constant id []) ∨ (∃ one ∈ parting, id ∈ one.ids) ∨ declared.type = Quotients.former) := by
  obtain ⟨layers, listed, has⟩ := came.listed stated each timely
  refine ⟨layers, came.linked listed (fun pattern among id inside => ?_) fun id known is kind => ?_⟩
  · obtain ⟨other, listed', ⟨_, _, _, same⟩, _⟩ := has _ among
    cases same
    rw [Pattern.leveled_types] at inside
    rw [Pattern.leveled_block]; exact stated.unequal _ listed' id inside
  · rcases stated.cased id known is kind with ⟨links, among, inside⟩ | ⟨pattern, among, inside⟩ | ⟨equating, among, inside⟩
    · exact .inl ⟨links, among, inside⟩
    · obtain ⟨type, type_in⟩ : ∃ type, type ∈ pattern.types := by
        have owner := (stated.patterned _ among).1.owner inside is
        rcases kind with ⟨_, _, same⟩ | ⟨_, same⟩
        · exact ⟨_, owner.1 _ _ same⟩
        · exact ⟨_, owner.2 _ same⟩
      rcases listed.blocks type (by rw [(stated.patterned _ among).1.block type type_in]; nofun) with ⟨links, listed', same⟩ | ⟨layer, listed', type_in'⟩ | ⟨equating, listed', same⟩
      · exact absurd (same ▸ List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩) ((stated.beside _ among _ (Pattern.types_among type_in)).1 links listed')
      · obtain ⟨other, listed'', ⟨_, _, _, same⟩, _⟩ := has _ listed'
        cases same
        rw [Pattern.leveled_types] at type_in'
        obtain rfl := stated.once _ listed'' _ among _ (Pattern.types_among type_in') (Pattern.types_among type_in)
        exact .inr (.inl ⟨_, listed', by rw [Layer.ids, Pattern.ids, Pattern.leveled_added]; exact inside⟩)
      · exact absurd (same ▸ List.mem_cons_self) ((stated.beside _ among _ (Pattern.types_among type_in)).2 equating listed')
    · exact .inr (.inr ⟨equating, among, inside⟩)
#print axioms World.Came.stated_linked
/-- Where it supposes nothing besides, the proof of consistency covers it: by `World.Covered.consistent` (world_consistent.lean) it proves no falsehood. -/
theorem World.Came.covered (came : world.Came all waits) (nothing : world.Supposes_nothing) (stated : world.Stated chains patterns equalities) (each : ∀ pattern ∈ patterns, pattern.Plain world) (timely : world.Timely all waits patterns) : world.Covered :=
  let ⟨_, _, linked, divided, ⟨_, grew⟩, supposed⟩ := came.stated_linked stated each timely
  ⟨_, _, _, _, _, _, linked, divided, grew, supposed nothing⟩
#print axioms World.Came.covered
end
end Language.Kernel
