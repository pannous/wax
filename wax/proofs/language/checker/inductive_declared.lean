/- `inductive_declared`: what the kernel takes in as a block of types is licensed, its recursors with it. -/
import licensed_block
import resting
import key_places
import case_names
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
variable {world : World} {r : Roll} {written : WrittenBlock} {names : List String}

gives_kept kept_facts_is "InductiveFacts"
macro "attempt% " name:str : term => `(variable% $name ∈ "λ (fn λ<InductiveBlock, Environment, bool>) -> InductiveFacts?")
macro "declared% " name:str : term => `(variable% $name ∈ "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts")

theorem Goes.wherever {locals others globals : List (String × Value)} {objects : List Object} {output : Host.World} {after : State} (h : Goes world r (State.mk locals globals objects output) after) : Goes world r (State.mk others globals objects output) after :=
  ⟨h.globals, h.output, h.sees, h.enrolled⟩
/-- What a declaration's type uses is noted as what it rests on. -/
theorem rested_is (depth : Nat) {entry : Entry} {id : Int} {kept : Rests} {d : Value} {now : State} (h : Enrolled world (r.exactly kept) now.objects) (says : Declares (r.seen now.objects) entry.1 d) :
    Calls (checking depth) (key% "rested (Environment, Declaration, int) -> int") [.object r.record, d, .int id] now (Right fun _ after => Goes world (r.noted kept id entry.Rests) now after) := by
  obtain ⟨locals, globals, objects, output⟩ := now
  obtain ⟨address, name, levels, type, kind, rfl, there, -, held, -⟩ := says
  refine Calls.right (function := function% "rested (Environment, Declaration, int) -> int") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  have grown : Goes world (r.exactly kept) (State.mk locals globals objects output) (State.mk locals globals (objects ++ [.list [type]]) output) := h.grows (state := State.mk locals globals objects output) [.list [type]] rfl
  have here : Held (objects ++ [.list [type]]) entry.1.type type := (held.seen hide_sees).seen (Sees.more _)
  ending rests_on_is depth (terms := [entry.1.type]) (given := [type]) (id := id) false (State.mk _ _ _ _) (by exact grown.enrolled) (by simp) (by exact ⟨fun item among => ⟨_, List.mem_cons_self, List.mem_singleton.mp among ▸ here⟩, fun term among => ⟨_, List.mem_cons_self, List.mem_singleton.mp among ▸ here⟩⟩)
  rintro _ _ ⟨-, wide, -, goes⟩
  exact ⟨goes.globals, goes.output, Sees.then grown.sees goes.sees, goes.enrolled.known fun _ noted => ⟨_, fun _ => Iff.rfl, noted⟩⟩
rests_on rested_is

/-- What a block's types and cases use is noted as what each of its declarations rests on. -/
theorem block_rested (depth : Nat) {entry : Entry} {id : Int} {kept : Rests} {d w : Value} {now : State} (h : Enrolled world (r.exactly kept) now.objects) (writes : Writes (r.seen now.objects) written w) :
    Calls (checking depth) (inductive_λ% "λ (fn λ<Environment, InductiveBlock>, Declaration, int) -> int") [d, .int id] now (Right fun _ after => Goes world (r.noted kept id (written.Rests entry)) now after) [(declared% "e", .object r.record), (declared% "written", w)] := by
  obtain ⟨locals, globals, objects, output⟩ := now
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward types_written_told (own := r.own) (state := State.mk _ _ _ _) (by exact fun address is => let ⟨p, among⟩ := Roll.own_is.mp is; h.inside p _ among) (by exact writes)
  rintro _ _ ⟨more, rfl, given, ⟨list, rfl, listed⟩, telling⟩
  have grown : Goes world (r.exactly kept) (State.mk locals globals objects output) (State.mk locals globals (objects ++ more) output) := h.grows (state := State.mk locals globals objects output) more rfl
  straight []
  ending rests_on_is depth (terms := written.terms) (given := given) (id := id) false (State.mk _ _ _ _) (by exact grown.enrolled) (by exact hide_sees listed (by nofun)) (by exact telling.seen hide_sees)
  rintro _ _ ⟨-, wide, -, goes⟩
  exact ⟨goes.globals, goes.output, Sees.then grown.sees goes.sees, goes.enrolled.known fun _ noted => ⟨_, fun _ => Iff.rfl, noted⟩⟩
rests_on block_rested

/-- What the environment gave each case is new, where only words for types wait under a case's name: no case is a universe. -/
theorem cases_vacant {ids : List Int} {indices : List Nat} {found : List (List CaseFound)} {plain : Bool} {given : List String} {called : String → Prop} (enough : ids.length = written.first written.types.length) (meant : r.Meant world given ids) (long : given.length = ids.length)
    (named : ∀ (place : Nat) name, given[place]? = some name → (WrittenBlock.marks written.types)[place]? = some false → called name) (clear_ : ∀ name id, called name → r.waits id → r.means name id → world.Word id)
    (opens : world.Opens (written.added names ids indices found plain)) (low : ∀ one ∈ written.added names ids indices found plain, one.2.2 = none → one.2.1.type.Low) :
    ∀ one ∈ written.added names ids indices found plain, one.2.2 = none → world.declared one.1 = none := by
  intro one among case
  obtain ⟨place, is⟩ := List.getElem?_of_mem among
  have mark : (WrittenBlock.marks written.types)[place]? = some false := by rw [← WrittenBlock.added_marks (names := names) (ids := ids) (indices := indices) (found := found) (plain := plain), List.getElem?_map, is]; simp [case]
  have there := is
  rw [← WrittenBlock.added_is enough] at is
  have id_is := (List.getElem?_zip_eq_some.mp is).1
  have name_is := List.getElem?_eq_getElem (show place < given.length by rw [long]; exact (List.getElem?_eq_some_iff.mp id_is).1)
  exact (meant place _ _ name_is id_is).resolve_right fun ⟨waits, means⟩ => low one among case _ (opens.word there (clear_ _ _ (named place _ name_is mark) waits means))
/-- The attempt itself. -/
theorem inductive_attempt (settled : world.Settled) (counted : world.Counted) {called : String → Prop} (unmet : ∀ name id, world.declared id = none → r.means name id) (clear_ : ∀ name id, called name → r.waits id → r.means name id → world.Word id) (recursing : ∀ type id, r.waits id → ¬ r.means (type ++ ".recursor") id) (depth : Nat) (core : Bool) {w levels : Value} {state : State} (h : Enrolled world r state.objects) (equipped : Equipped r state.globals state.objects)
    (writes : Writes (r.seen state.objects) written w) (called_ : BlockCalled called (r.seen state.objects) w) (levelled : Levelled (r.seen state.objects) levels w) (named : Items (r.seen state.objects) (names.map .text) levels) :
    Calls (checking depth) (key% "λ (fn λ<InductiveBlock, Environment, bool>) -> InductiveFacts?") [] state (Right fun value after => (∃ address, value = .object address) ∧ BlockLetIn world r names written value state after)
      [(declared% "written", w), (declared% "e", .object r.record), (declared% "core", .truth core)] := by
  have recursor_rested (depth : Nat) (world : World) (r : Roll) (now : State) (entry : Entry) (id : Int) (kept : Rests) (d : Value) (h : Enrolled world (r.exactly kept) now.objects) (says : Declares (r.seen now.objects) entry.1 d) :
      Calls (checking depth) (inductive_λ% "λ (fn λ<Environment>, Declaration, int) -> int") [d, .int id] now (Right fun _ after => Goes world (r.noted kept id entry.Rests) now after) [(declared% "e", .object r.record)] := by
    refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
    straight []
    ending rested_is (r := r) (entry := entry) (kept := kept) depth (now := State.mk _ _ _ _) (by exact h) (by exact says)
    rintro _ _ goes
    exact ⟨goes.globals, goes.output, goes.sees, goes.enrolled⟩
  obtain ⟨locals0, globals, objects, output⟩ := state
  have old {world : World} {r : Roll} {objects : List Object} (h : Enrolled world r objects) : Old r.own objects := fun address is => let ⟨p, among⟩ := Roll.own_is.mp is; h.inside p _ among
  obtain ⟨address, levels', types_, rfl, there, types_held⟩ := id writes
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  onward names_told (own := r.own) (state := State.mk _ _ _ _) (by exact old h) (by exact types_held)
  rintro _ _ ⟨more, rfl, dnames, dnames_long, dnames_cased, list, rfl, list_there⟩
  have went := h.grows (state := State.mk locals0 globals objects output) more rfl
  straight []
  onward (declared_together_goes depth core (says := BlockMade r.keeps world names written) (lets := fun _ _ => True) (on := written.Rests) (state := State.mk [(attempt% "names", .object list), (declared% "written", .object address), (declared% "e", .object r.record), (declared% "core", .truth core)] _ _ _) BlockMade.seen (fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨address, is, _⟩, _⟩ => ⟨address, is⟩) (by exact went.enrolled) unmet (by exact list_there)
    (fun less _ now ids given goes long _ ids_there => by
      have goes := went.then ⟨goes.globals, goes.output, goes.sees, goes.enrolled⟩
      exact block_entries_told settled less goes.enrolled (equipped.after goes) (writes.seen goes.sees) (levelled.seen goes.sees) (named.seen goes.sees) ids_there (by rw [long, dnames_long]; simp [WrittenBlock.first]))
    (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun less _ world waits now entry id kept d _ goes _ => block_rested (r := { r with waits }) less goes.enrolled (writes.seen (Sees.then went.sees goes.sees)))).keeps
  rintro value ⟨_, globals', objects1, output'⟩ ⟨⟨ids, entries, ids_long, -, made_, opens, -, meant, vacant, goes⟩, rfl⟩
  have dnames_called := fun place name is mark => called_.each ⟨_, _, _, _, rfl, there, dnames_cased place name is mark⟩
  have enough : ids.length = written.first written.types.length := by rw [ids_long, dnames_long]; simp [WrittenBlock.first]
  have so_far : Goes _ ((r.noting written.Rests (ids.zip entries)).having (ids.zip entries)) (State.mk locals0 globals objects output) _ := went.anew goes.wherever
  obtain ⟨apart_, types, nesting, made, plain, frame, found, taken, f, groups, rfl, inducted, ⟨out, rfl, listed⟩, heads, facts_given, k_is⟩ := made_
  rw [WrittenBlock.added_is enough] at opens so_far vacant
  have equipped' := equipped.seen (after := State.mk locals0 globals' objects1 output') so_far.globals so_far.sees
  have equipped' : Equipped ((r.noting written.Rests (written.added names ids frame.indices found taken.plain)).having (written.added names ids frame.indices found taken.plain)) globals' objects1 := ⟨equipped'.1, equipped'.2⟩
  have settled' := inducted.settled settled enough opens
  have counted' := inducted.counted counted enough opens.within (opens.added WrittenBlock.firm)
  obtain ⟨rfl, rfl⟩ : globals' = globals ∧ output' = output := ⟨so_far.globals, so_far.output⟩
  straight []
  onward declaration_list_item _ (State.mk _ _ _ _) (by exact hide_sees listed (by nofun))
  rintro item _ ⟨rfl, among, is⟩
  obtain ⟨name, dlevels, type, address1, rfl, first_there⟩ : ∃ name levels type address, item = .object address ∧ (r.seen objects1)[address]? = some (.record "Declaration" [("name", name), ("levels", levels), ("type", type), ("kind", .case (case% "Inductive") [.object f])]) := by
    have is := is (by have := List.length_pos_of_mem among; omega)
    cases groups with
    | nil => simp at among
    | cons group groups =>
      obtain ⟨address, rest, name, levels, type, rfl, there⟩ := heads group List.mem_cons_self
      exact ⟨name, levels, type, address, by simpa using is.symm, there⟩
  straight [part_is (hide_sees first_there (by nofun)), List.lookup]
  obtain ⟨facts, _, _, _, _, c, _, _, _, _, facts_there, _, _, plain_is, _, _, _, _, _, _, _, _, _, plain_writes, _⟩ := facts_given.reads
  obtain ⟨caddress, clevels, plain_types, rfl, plain_there, plain_held⟩ := id plain_writes
  straight [part_is (hide_sees facts_there (by nofun)), plain_is, part_is (hide_sees plain_there (by nofun)), List.lookup]
  onward recursor_names_told (own := r.own) (state := State.mk _ _ _ _) (by exact (old so_far.enrolled :)) (by exact plain_held)
  rintro _ _ ⟨more', rfl, rnames, rnames_long, rnames_, list', rfl, list_there'⟩
  have went' := so_far.enrolled.grows (state := State.mk locals0 globals' objects1 output') more' rfl
  have all_far := so_far.then went'.wherever
  have recursor_vacant (recursor_ids : List Int) (long : recursor_ids.length = rnames.length) (meant : Roll.Meant ((r.noting written.Rests (written.added names ids frame.indices found taken.plain)).having (written.added names ids frame.indices found taken.plain)) (world.grown (written.added names ids frame.indices found taken.plain)) rnames recursor_ids) : ∀ id ∈ recursor_ids, (world.grown (written.added names ids frame.indices found taken.plain)).declared id = none := fun id among => by
    obtain ⟨place, is⟩ := List.getElem?_of_mem among
    have name_is := List.getElem?_eq_getElem (show place < rnames.length by rw [← long]; exact (List.getElem?_eq_some_iff.mp is).1)
    exact (meant place _ _ name_is is).resolve_right fun ⟨waits, means⟩ => let ⟨type, is⟩ := rnames_ _ (List.mem_of_getElem? name_is); recursing type _ waits.1 (is ▸ means)
  straight []
  onward (declared_together_goes (r := (r.noting written.Rests (written.added names ids frame.indices found taken.plain)).having (written.added names ids frame.indices found taken.plain)) depth core (state := State.mk [(attempt% "recursor_names", .object list'), (attempt% "facts", .object f), (_, .object f), (attempt% "declared", .object out), (attempt% "names", .object list), (declared% "written", .object address), (declared% "e", .object r.record), (declared% "core", .truth core)] _ _ _) (lets := fun _ _ => True) (on := Entry.Rests) (says := RecursorsMade (world.grown (written.added names ids frame.indices found taken.plain)) (written.block names ids frame.indices found taken.plain) (names.map .parameter) (nesting.closing written.parameters (made ++ plain)) (nesting.nested (written.constants names ids)) frame taken found (recursor_levels taken.anywhere names))
    (fun _ is => is) (fun ⟨_, _, _, is⟩ => is) (by exact went'.enrolled) (by exact fun name id none => unmet name id (Classical.byContradiction fun known => World.grown_declared known none)) (by exact list_there')
    (fun less _ now recursor_ids given goes long free ids_there => by
      have goes' := went'.then ⟨goes.globals, goes.output, goes.sees, goes.enrolled⟩
      obtain ⟨facts, there, k_is⟩ := k_is
      exact recursor_entries_told inducted enough opens rfl settled settled' counted' less goes'.enrolled (equipped'.after (state := State.mk locals0 _ _ _) goes') (facts_given.seen goes'.sees) ⟨facts, goes'.sees there (by nofun), k_is⟩ ids_there (long.trans rnames_long) (recursor_vacant recursor_ids long free))
    (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun less _ world waits now entry id kept d _ goes says => recursor_rested less world { r with waits } now entry id kept d goes.enrolled says)).keeps
  rintro value ⟨_, globals', objects2, output'⟩ ⟨⟨recursor_ids, entries, recursor_ids_long, -, ⟨told, rfl, recursed, -⟩, opens', -, meant', vacant', goes'⟩, rfl⟩
  have last := all_far.anew goes'.wherever
  straight []
  obtain ⟨_, _, _, _, _, _, _, _, told_long, _⟩ := id recursed
  exact ⟨ids, recursor_ids, types, nesting, made, plain, frame, found, taken, told, enough, inducted, opens, settled', recursed, by rw [recursor_ids_long, rnames_long, told_long], opens', ⟨_, rfl, facts_given.seen (Sees.then went'.sees goes'.sees)⟩, apart_, vacant, cases_vacant enough meant ids_long.symm dnames_called clear_ opens inducted.cases_low, vacant', recursor_vacant recursor_ids recursor_ids_long meant', last.globals, last.output, last.sees, last.enrolled⟩
rests_on inductive_attempt

/-- What `inductive_declared` takes in is a licensed block, and each recursor it adds is licensed by the block it is of. -/
theorem inductive_declared_goes (settled : world.Settled) (counted : world.Counted) {called : String → Prop} (unmet : ∀ name id, world.declared id = none → r.means name id) (clear_ : ∀ name id, called name → r.waits id → r.means name id → world.Word id) (recursing : ∀ type id, r.waits id → ¬ r.means (type ++ ".recursor") id) (depth : Nat) (core : Bool) {w levels : Value} {state : State} (h : Enrolled world r state.objects) (equipped : Equipped r state.globals state.objects)
    (writes : Writes (r.seen state.objects) written w) (called_ : BlockCalled called (r.seen state.objects) w) (levelled : Levelled (r.seen state.objects) levels w) (named : Items (r.seen state.objects) (names.map .text) levels) :
    Calls (checking depth) (key% "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts") [.object r.record, w, .truth core] state (Right fun value after => (∃ address, value = .object address) ∧ BlockLetIn world r names written value state after) := by
  have there_is (address : Nat) : Gives exported (key% "missing (InductiveFacts?) -> bool") [.object address] (.truth false) := by word_does []
  have whole_is (address : Nat) : Gives exported (key% "! (InductiveFacts?) -> InductiveFacts") [.object address] (.object address) := by word_does [↓(there_is _).calls]
  obtain ⟨locals0, globals, objects, output⟩ := state
  refine Calls.right (function := function% "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  refine Calls.go (kept_facts_is depth (gives := fun value after => (∃ address, value = .object address) ∧ BlockLetIn world r names written value (State.mk locals0 globals objects output) after) (State.mk _ _ _ _) (by exact h) (fun is => is.1) (fun ⟨is, ids, recursor_ids, a, b, c, d, e, f, g, i, j, k, l, m, n, o, p, q, v1, v2, v3, v4, v5, goes⟩ => ⟨is, ids, recursor_ids, a, b, c, d, e, f, g, i, j, k, l, m, n, o, p, q, v1, v2, v3, v4, v5, goes.globals, goes.output, goes.sees, goes.enrolled⟩) fun less _ more locals => ?_) (by easily) ?_
  · have grown := h.grows (state := State.mk locals0 globals objects output) more rfl
    refine Calls.rightly (inductive_attempt settled counted unmet clear_ recursing less core (state := State.mk _ _ _ _) (by exact grown.enrolled) (by have := equipped.after grown; exact this) (by exact writes.seen grown.sees) (by exact called_.seen grown.sees) (by exact levelled.seen grown.sees) (by exact named.seen grown.sees)) ?_
    rintro _ _ ⟨is, ids, recursor_ids, a, b, c, d, e, f, g, i, j, k, l, m, n, o, p, q, v1, v2, v3, v4, v5, goes⟩
    exact ⟨is, ids, recursor_ids, a, b, c, d, e, f, g, i, j, k, l, m, n, o, p, q, v1, v2, v3, v4, v5, goes.globals, goes.output, Sees.then grown.sees goes.sees, goes.enrolled⟩
  rintro _ _ ⟨⟨address, rfl⟩, ids, recursor_ids, a, b, c, d, e, f, g, i, j, k, l, m, n, o, p, q, v1, v2, v3, v4, v5, goes⟩
  straight [↓(whole_is _).calls]
  exact ⟨ids, recursor_ids, a, b, c, d, e, f, g, i, j, k, l, m, n, o, p, q, v1, v2, v3, v4, v5, goes.globals, goes.output, goes.sees, goes.enrolled⟩
rests_on inductive_declared_goes
end Language.Kernel
