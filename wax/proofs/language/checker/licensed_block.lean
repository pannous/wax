/- What stands once a block is let in: the block licensed, every type and case of it in the world, and a recursor licensed by it for each type made plain. -/
import given_facts
import block_readied
import recursors_licensed
import block_names
import rules_named
import counted
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {r : Roll} {written : WrittenBlock} {names : List String}

theorem FactsGiven.seen {objects others : List Object} {block : Block} {levels : List Level} {names : List String} {plain : WrittenBlock} {nested : List Term} {counts : List Nat} {anywhere : Bool} {found : List (List CaseFound)} {f : Nat} (sees : Sees objects others)
    (h : FactsGiven objects block levels names plain nested counts anywhere found f) : FactsGiven others block levels names plain nested counts anywhere found f := by
  obtain ⟨blocks, facts, D, l, T, K, c, d, i, g, h, there, block_is, types_is, plain_is, nested_is, indices_is, any_is, fields_is, recursive_is, D_there, named, familied, constants, writes, nested_, indices, counted, recursive⟩ := h
  exact ⟨blocks.seen sees, facts, D, l, T, K, c, d, i, g, h, sees there (by nofun), block_is, types_is, plain_is, nested_is, indices_is, any_is, fields_is, recursive_is, sees D_there (by nofun), named.seen sees, familied.seen sees fun _ _ => Familied.seen sees, constants.seen sees, writes.seen sees, nested_.seen sees,
    indices.seen sees, counted.seen sees fun _ _ is => is.seen sees, recursive.seen sees fun _ _ is => is.seen sees fun _ _ is => is.seen sees⟩

/-- The making is the one of this block: its types stand as their constants, those added for containers as variables, each with the container it is for. -/
def Making.Of (world : World) (block : Block) (levels : List Level) (plain : WrittenBlock) (nested : List Term) (counts : List Nat) (anywhere : Bool) (found : List (List CaseFound)) (m : Making) (types : List Term) (news : List Int) (adds : List StandIn) (made : List (List (Term × Minor))) : Prop :=
  news.length = nested.length ∧ adds.length = nested.length ∧ m = { sharing_from block levels anywhere news adds with parameters := m.parameters, motives := m.motives, minors := made.map (·.map Prod.snd) } ∧
    ∃ types1 types2 types3 types4, Chained [] (Supposes ((plain.types.drop block.families.length).map (·.type))) news types1 ∧ Later (typedBy types1) (typedBy types2) ∧
      Chained types2 (StoodIn news nested ((plain.stood m.types).types.drop block.families.length)) adds types3 ∧ Later (typedBy types3) (typedBy types4) ∧
      BindersMade world types4 (sharing_from block levels anywhere news adds) (plain.stood m.types) counts (motive_level anywhere) found m.parameters m.motives made types
/-- Recursors licensed by the block they are made for. -/
def Recursed (world : World) (block : Block) (levels : List Level) (plain : WrittenBlock) (nested : List Term) (frame : Frame) (taken : Taken) (found : List (List CaseFound)) (names : List String) (ids : List Int) (told : List (Term × Recursor)) : Prop :=
  ∃ m : Making, ∃ types news adds made hypotheses, m.Of world block levels plain nested frame.indices taken.anywhere found types news adds made ∧ m.Right world hypotheses (plain.stood m.types) frame found ∧ told.length = plain.types.length ∧
    ∀ (place : Nat) type facts, told[place]? = some (type, facts) → m.Licenses world hypotheses (plain.stood m.types) frame taken ids names place type facts ∧ type.frees = [] ∧ (∃ types level, Ranks world (typedBy types) type level) ∧ Fit world [] 0 type ∧ ∀ rule ∈ facts.rules, rule.Answers world ids names.length

/-- A declaration of a block depends on what the block's types and cases use, whichever it is. -/
def WrittenBlock.Rests (written : WrittenBlock) (_ : Entry) (one : Dependence) : Prop := ∀ used, one.names used ↔ Uses written.terms used
/-- A declaration depends on what its type uses. -/
def Entry.Rests (entry : Entry) (one : Dependence) : Prop := ∀ used, one.names used ↔ Uses [entry.1.type] used
/-- A block let in with its recursors, and its facts returned; what each of its declarations rests on is noted. -/
def BlockLetIn (world : World) (r : Roll) (names : List String) (written : WrittenBlock) (value : Value) (state after : State) : Prop :=
  ∃ (ids recursor_ids : List Int) (types : List Term) (nesting : Nesting) (made plain : List WrittenType) (frame : Frame) (found : List (List CaseFound)) (taken : Taken) (told : List (Term × Recursor)),
    ids.length = written.first written.types.length ∧ Inducted world names written types nesting made plain frame found taken ∧
    world.Opens (written.added names ids frame.indices found taken.plain) ∧ (world.grown (written.added names ids frame.indices found taken.plain)).Settled ∧
    Recursed (world.grown (written.added names ids frame.indices found taken.plain)) (written.block names ids frame.indices found taken.plain) (names.map .parameter) (nesting.closing written.parameters (made ++ plain)) (nesting.nested (written.constants names ids)) frame taken found (recursor_levels taken.anywhere names) recursor_ids told ∧
    recursor_ids.length = told.length ∧ (world.grown (written.added names ids frame.indices found taken.plain)).Opens (recursor_ids.zip (told.map (Recursor.entry (recursor_levels taken.anywhere names)))) ∧
    (∃ f, value = .object f ∧ FactsGiven (r.seen after.objects) (written.block names ids frame.indices found taken.plain) (names.map .parameter) names (nesting.closing written.parameters (made ++ plain)) (nesting.nested (written.constants names ids)) frame.indices taken.anywhere found f) ∧ (∃ rests, r.keeps rests ∧ rests.Clear written.terms ids) ∧ world.Vacant r.waits (written.added names ids frame.indices found taken.plain) ∧ (∀ one ∈ written.added names ids frame.indices found taken.plain, one.2.2 = none → world.declared one.1 = none) ∧ (world.grown (written.added names ids frame.indices found taken.plain)).Vacant (Unkept r.waits (written.added names ids frame.indices found taken.plain)) (recursor_ids.zip (told.map (Recursor.entry (recursor_levels taken.anywhere names)))) ∧ (∀ id ∈ recursor_ids, (world.grown (written.added names ids frame.indices found taken.plain)).declared id = none) ∧ Goes ((world.grown (written.added names ids frame.indices found taken.plain)).grown (recursor_ids.zip (told.map (Recursor.entry (recursor_levels taken.anywhere names))))) ((((r.noting written.Rests (written.added names ids frame.indices found taken.plain)).having (written.added names ids frame.indices found taken.plain)).noting Entry.Rests (recursor_ids.zip (told.map (Recursor.entry (recursor_levels taken.anywhere names))))).having (recursor_ids.zip (told.map (Recursor.entry (recursor_levels taken.anywhere names))))) state after

/-- What the first declarations of a block are, and where its facts stand. -/
def BlockMade (keeps : Rests → Prop) (world : World) (names : List String) (written : WrittenBlock) (ids : List Int) (entries : List Entry) (objects : List Object) (value : Value) : Prop :=
  (∃ rests, keeps rests ∧ rests.Clear written.terms ids) ∧ ∃ types nesting made plain frame found taken, ∃ f : Nat, ∃ groups : List (List Value), entries = written.entries names ids frame.indices found taken.plain ∧ Inducted world names written types nesting made plain frame found taken ∧ Items objects groups.flatten value ∧ (∀ group ∈ groups, Heads objects (.object f) group) ∧
    FactsGiven objects (written.block names ids frame.indices found taken.plain) (names.map .parameter) names (nesting.closing written.parameters (made ++ plain)) (nesting.nested (written.constants names ids)) frame.indices taken.anywhere found f ∧
    ∃ facts, objects[f]? = some (.record "InductiveFacts" facts) ∧ facts.lookup "k" = some (.truth taken.k)
theorem BlockMade.seen {keeps : Rests → Prop} {ids : List Int} {entries : List Entry} {objects others : List Object} {value : Value} (sees : Sees objects others) (h : BlockMade keeps world names written ids entries objects value) : BlockMade keeps world names written ids entries others value := by
  obtain ⟨clear_, types, nesting, made, plain, frame, found, taken, f, groups, a, b, c, d, e, facts, there, k⟩ := h
  exact ⟨clear_, types, nesting, made, plain, frame, found, taken, f, groups, a, b, c.seen sees, fun group among => (d group among).seen sees, e.seen sees, facts, sees there (by nofun), k⟩

/-- The types and cases of a block, made from the ids given. -/
theorem block_entries_told (settled : world.Settled) (depth : Nat) {w levels : Value} {ids : List Int} {given : Nat} {now : State} (h : Enrolled world r now.objects) (equipped : Equipped r now.globals now.objects)
    (writes : Writes (r.seen now.objects) written w) (levelled : Levelled (r.seen now.objects) levels w) (named : Items (r.seen now.objects) (names.map .text) levels) (ids_there : (r.seen now.objects)[given]? = some (.list (ids.map .int))) (enough : ids.length = written.first written.types.length) :
    Calls (checking depth) (inductive_λ% "λ (fn λ<Environment, InductiveBlock>, list<int>) -> list<Declaration>") [.object given] now
      (Right fun value after => ∃ objects', after = { now with objects := objects' } ∧ Sees now.objects objects' ∧ ∃ entries items, Items (r.seen objects') items value ∧ Paired (Readied (r.seen objects')) entries items ∧ BlockMade r.keeps world names written ids entries (r.seen objects') value)
      [(variable% "e" ∈ "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts", .object r.record), (variable% "written" ∈ "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts", w)] := by
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  ending block_declarations_goes settled.whole ⟨settled.owned, settled.types⟩ depth (state := State.mk _ _ _ _) (by exact h) (by exact equipped) (by exact writes) (by exact levelled) (by exact named) (by exact ⟨_, rfl, ids_there⟩) enough
  rintro value _ ⟨objects', rfl, raw, _, clear_, types, nesting, made, plain, frame, found, taken, facts, k, cases_, groups, inducted, inducts, blocks, listed, long, paired, heads, constants_⟩
  obtain ⟨f, rfl, facts_given, k_is⟩ := inducts.given blocks constants_
  exact ⟨objects', rfl, raw, _, _, listed, WrittenBlock.readied blocks long paired heads, clear_, types, nesting, made, plain, frame, found, taken, f, groups, rfl, inducted, listed, heads, facts_given, k_is⟩
rests_on block_entries_told

/-- What a block adds has its block with it or computes. -/
theorem WrittenBlock.firm {ids : List Int} {indices : List Nat} {found : List (List CaseFound)} {plain : Bool} : ∀ one ∈ written.added names ids indices found plain, one.2.Firm := fun one among kind => by
  obtain ⟨_, _, -, among⟩ := WrittenBlock.added_among.mp among
  rcases List.mem_cons.mp among with rfl | among
  · exact ⟨_, rfl⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; cases kind
/-- Each type of the block made plain has the cases it was written with. -/
theorem Inducted.cases_long {types : List Term} {nesting : Nesting} {made plain : List WrittenType} {frame : Frame} {found : List (List CaseFound)} {taken : Taken} (h : Inducted world names written types nesting made plain frame found taken) {ids : List Int} {indices : List Nat} {plain_ : Bool} (place : Nat) (family : Family) (type : WrittenType)
    (family_is : (written.block names ids indices found plain_).families[place]? = some family) (type_is : (nesting.closing written.parameters (made ++ plain)).types[place]? = some type) : family.cases.length = type.cases.length := by
  obtain ⟨_, unwound⟩ := h.unwound
  obtain ⟨one, one_is, rfl⟩ := by simpa [WrittenBlock.block, List.getElem?_mapIdx] using family_is
  have low : place < made.length := by rw [unwound.long]; simpa [WrittenBlock.over, WrittenBlock.turned] using (List.getElem?_eq_some_iff.mp one_is).1
  have made_is := List.getElem?_eq_getElem low
  have same := (unwound.restated place _ _ (by simp [WrittenBlock.over, WrittenBlock.turned, one_is]; rfl) made_is).2.1
  simp only [Nesting.closing, WrittenBlock.turned, List.getElem?_map, List.getElem?_append_left low, made_is, Option.map_some, Option.some.injEq] at type_is
  subst type_is
  simpa [WrittenBlock.family, WrittenType.turned] using same.symm
rests_on Inducted.cases_long

/-- What the recursors made last are. -/
def RecursorsMade (world : World) (block : Block) (levels : List Level) (plain : WrittenBlock) (nested : List Term) (frame : Frame) (taken : Taken) (found : List (List CaseFound)) (names : List String) (ids : List Int) (entries : List Entry) (_objects : List Object) (value : Value) : Prop :=
  ∃ told, entries = told.map (Recursor.entry names) ∧ Recursed world block levels plain nested frame taken found names ids told ∧ ∃ address, value = .object address
/-- The recursors of a block that is in the world, made from the ids given. -/
theorem recursor_entries_told {ids recursor_ids : List Int} {types : List Term} {nesting : Nesting} {made plain : List WrittenType} {frame : Frame} {found : List (List CaseFound)} {taken : Taken} {f given : Nat}
    (inducted : Inducted world names written types nesting made plain frame found taken) (enough : ids.length = written.first written.types.length) (opens : world.Opens (written.added names ids frame.indices found taken.plain))
    {larger : World} (larger_is : larger = world.grown (written.added names ids frame.indices found taken.plain)) (settled : world.Settled) (settled' : larger.Settled) (counted' : larger.Counted) (depth : Nat) {now : State} (h : Enrolled larger r now.objects) (equipped : Equipped r now.globals now.objects)
    (facts_given : FactsGiven (r.seen now.objects) (written.block names ids frame.indices found taken.plain) (names.map .parameter) names (nesting.closing written.parameters (made ++ plain)) (nesting.nested (written.constants names ids)) frame.indices taken.anywhere found f)
    (k_is : ∃ facts, (r.seen now.objects)[f]? = some (.record "InductiveFacts" facts) ∧ facts.lookup "k" = some (.truth taken.k)) (ids_there : (r.seen now.objects)[given]? = some (.list (recursor_ids.map .int)))
    (long : recursor_ids.length = (nesting.closing written.parameters (made ++ plain)).types.length) (free : ∀ id ∈ recursor_ids, larger.declared id = none) :
    Calls (checking depth) (inductive_λ% "λ (fn λ<Environment, InductiveFacts>, list<int>) -> list<Declaration>") [.object given] now
      (Right fun value after => ∃ objects', after = { now with objects := objects' } ∧ Sees now.objects objects' ∧ ∃ entries items, Items (r.seen objects') items value ∧ Paired (Readied (r.seen objects')) entries items ∧
        RecursorsMade larger (written.block names ids frame.indices found taken.plain) (names.map .parameter) (nesting.closing written.parameters (made ++ plain)) (nesting.nested (written.constants names ids)) frame taken found (recursor_levels taken.anywhere names) recursor_ids entries (r.seen objects') value)
      [(variable% "e" ∈ "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts", .object r.record), (variable% "facts" ∈ "λ (fn λ<InductiveBlock, Environment, bool>) -> InductiveFacts?", .object f)] := by
  have added : world.Added (written.added names ids frame.indices found taken.plain) larger := larger_is ▸ opens.added WrittenBlock.firm
  have within : world.Within larger := larger_is ▸ opens.within
  have fits := Inducted.plain_fits (larger := larger) within settled.whole inducted
  have spans := inducted.licensed.spans
  obtain ⟨first, first_is⟩ : ∃ first, (nesting.closing written.parameters (made ++ plain)).types[0]? = some first := by
    obtain ⟨first, _, is, -⟩ := inducted.opened
    obtain ⟨_, unwound⟩ := inducted.unwound
    have low := (List.getElem?_eq_some_iff.mp is).1
    exact ⟨_, List.getElem?_eq_getElem (by have := unwound.long; simp [Nesting.closing, WrittenBlock.turned]; omega)⟩
  have families := WrittenBlock.families_fit (written := written) (names := names) (ids := ids) (frame := frame) (found := found) (taken := taken) added
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  ending recursors_made_named settled' (counted'.blocks settled') depth (state := State.mk _ _ _ _) (by exact h.ready equipped) (by exact facts_given) (by exact k_is) (by exact ⟨_, rfl, ids_there⟩) (WrittenBlock.apart enough added) first_is inducted.long long free (fun family among => (families family among).1) (fun family among => (families family among).2)
    (fun type among => (fits type among).1) (fun type among => (fits type among).2) (Inducted.nested_fits (larger := larger) within added inducted) inducted.contained (inducted.roomy first_is)
  rintro value _ ⟨objects', rfl, raw, _, types', s, m, news, adds, made', R, T, p, fields, keys, values, slots, objects1, told, all, recursors, answers⟩
  have ground := all.grounded (fun type among => (fits type among).1.fit.names_none) fun type among case inside => ((fits type among).2 case inside).fit.names_none
  obtain ⟨hypotheses, right, told_long, licensed⟩ := all.licensed (frame := frame) (all.parameters_full first_is (inducted.roomy first_is)) ground.stood.1 spans rfl inducted.long inducted.cases_long recursors
  obtain ⟨_, out, results, -, rfl, there, results_long, told_long', each⟩ := recursors
  refine ⟨objects', rfl, raw, told.map (Recursor.entry _), results, ⟨out, rfl, there⟩, ⟨by simp [results_long, told_long'], fun place one is => ?_⟩, told, rfl, ⟨m.filled made', types', news, adds, made', hypotheses, ⟨all.count.1, all.count.2, ?_, ?_⟩, right, told_long, fun place type facts is => ?_⟩, out, rfl⟩
  · obtain ⟨⟨type, facts⟩, told_is, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans is)
    have result_is := List.getElem?_eq_getElem (show place < results.length by have low := (List.getElem?_eq_some_iff.mp is).1; simp only [List.length_map] at low; omega)
    exact ⟨_, result_is, (each place _ _ result_is told_is).1.readied⟩
  · exact congrArg (Making.filled · made') all.is
  · have types_is : (sharing_from (written.block names ids frame.indices found taken.plain) (names.map .parameter) taken.anywhere news adds).types = m.types := by rw [all.is]
    have := all.bound; rw [types_is] at this; exact this
  · have result_is := List.getElem?_eq_getElem (show place < results.length by have low := (List.getElem?_eq_some_iff.mp is).1; omega)
    obtain ⟨-, bare, ranks⟩ := each place _ _ result_is is
    exact ⟨licensed place type facts is, bare, ranks, answers _ (List.mem_of_getElem? is)⟩
rests_on recursor_entries_told
end Language.Kernel
