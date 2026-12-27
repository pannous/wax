/- `inductive_declared`: what the kernel takes in as a block of types is licensed, its recursors with it. -/
import licensed_block
import resting
import key_places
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
/-- What a declaration rests on is noted; the world stays. -/
theorem rested_is (depth : Nat) {declared : Declared} {d : Value} {now : State} (h : Enrolled world r now.objects) (says : Declares (r.seen now.objects) declared d) :
    Calls (checking depth) (key% "rested (Environment, Declaration) -> int") [.object r.record, d] now (Right fun _ after => Goes world r now after) := by
  obtain ⟨locals, globals, objects, output⟩ := now
  obtain ⟨address, name, levels, type, kind, rfl, there, -, held, -⟩ := says
  have raw := hide_sees there (by nofun)
  have placed : ∀ less locals, Calls (checking less) (key% "place (Environment, text) -> int") [.object r.record, .text name] (State.mk locals globals objects output) (Right fun value after => (∃ n : Int, value = .int n) ∧ after = State.mk locals globals objects output) := fun less locals => by
    refine Calls.right (function := function% "place (Environment, text) -> int") (by known) (by known) (by rfl) fun less _ => ?_
    straight []
    onward named_id_is less name (State.mk _ _ _ _) (by exact h)
    rintro _ _ ⟨rfl, rfl | ⟨n, rfl⟩⟩
    · straight [↓id_absent.calls]
    · straight [↓(id_there _).calls]
  refine Calls.right (function := function% "rested (Environment, Declaration) -> int") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is raw, List.lookup]
  onward placed depth _
  rintro _ _ ⟨⟨n, rfl⟩, rfl⟩
  straight [part_is raw, List.lookup]
  have grown : Goes world r (State.mk locals globals objects output) (State.mk locals globals (objects ++ [.list [type]]) output) := h.grows (state := State.mk locals globals objects output) [.list [type]] rfl
  ending rests_on_is depth (given := [type]) (id := n) false (State.mk _ _ _ _) (by exact grown.enrolled) (by simp) (by rintro item among; obtain rfl := List.mem_singleton.mp among; exact ⟨_, (held.seen hide_sees).seen (Sees.more _)⟩)
  rintro _ _ ⟨-, goes⟩
  exact grown.then ⟨goes.globals, goes.output, goes.sees, goes.enrolled⟩
rests_on rested_is

/-- The attempt itself. -/
theorem inductive_attempt (settled : world.Settled) (counted : world.Counted) (calm : r.waits = false) (depth : Nat) (core : Bool) {w levels : Value} {state : State} (h : Enrolled world r state.objects) (equipped : Equipped r state.globals state.objects)
    (writes : Writes (r.seen state.objects) written w) (levelled : Levelled (r.seen state.objects) levels w) (named : Items (r.seen state.objects) (names.map .text) levels) :
    Calls (checking depth) (key% "λ (fn λ<InductiveBlock, Environment, bool>) -> InductiveFacts?") [] state (Right fun value after => (∃ address, value = .object address) ∧ BlockLetIn world r names written state after)
      [(declared% "written", w), (declared% "e", .object r.record), (declared% "core", .truth core)] := by
  have checks (key : String) (is : key = (key_at% 1 "λ (fn λ<Environment>, Declaration) -> int" ∈ "λ (fn λ<InductiveBlock, Environment, bool>) -> InductiveFacts?") ∨ key = (key_at% 2 "λ (fn λ<Environment>, Declaration) -> int" ∈ "λ (fn λ<InductiveBlock, Environment, bool>) -> InductiveFacts?")) (depth : Nat) (world : World) (now : State) (declared : Declared) (d : Value)
      (h : Enrolled world r now.objects) (says : Declares (r.seen now.objects) declared d) : Calls (checking depth) key [d] now (Right fun _ after => Goes world r now after) [(declared% "e", .object r.record)] := by
    rcases is with rfl | rfl
    all_goals
      refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
      straight []
      ending rested_is depth (now := State.mk _ _ _ _) (by exact h) (by exact says)
      rintro _ _ goes
      exact ⟨goes.globals, goes.output, goes.sees, goes.enrolled⟩
  obtain ⟨locals0, globals, objects, output⟩ := state
  have old {world : World} {objects : List Object} (h : Enrolled world r objects) : Old r.own objects := fun address is => let ⟨p, among⟩ := Roll.own_is.mp is; h.inside p _ among
  obtain ⟨address, levels', types_, rfl, there, types_held⟩ := id writes
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  onward names_told (own := r.own) (state := State.mk _ _ _ _) (by exact old h) (by exact types_held)
  rintro _ _ ⟨more, rfl, dnames, dnames_long, list, rfl, list_there⟩
  have went := h.grows (state := State.mk locals0 globals objects output) more rfl
  straight []
  onward (declared_together_goes depth core (says := BlockMade world names written) (lets := fun _ _ => True) (state := State.mk _ _ _ _) BlockMade.seen (fun ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨address, is, _⟩, _⟩ => ⟨address, is⟩) (by exact went.enrolled) (by exact list_there)
    (fun less _ now ids given goes long _ ids_there => by
      have goes := went.then ⟨goes.globals, goes.output, goes.sees, goes.enrolled⟩
      exact block_entries_told settled less goes.enrolled (equipped.after goes) (writes.seen goes.sees) (levelled.seen goes.sees) (named.seen goes.sees) ids_there (by rw [long, dnames_long]; simp [WrittenBlock.first]))
    (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun less _ world now declared d _ goes => checks _ (.inl rfl) less world now declared d goes.enrolled)).keeps
  rintro value ⟨_, globals', objects1, output'⟩ ⟨⟨ids, entries, ids_long, -, made_, opens, -, goes⟩, rfl⟩
  have enough : ids.length = written.first written.types.length := by rw [ids_long, dnames_long]; simp [WrittenBlock.first]
  have so_far : Goes _ r (State.mk locals0 globals objects output) _ := went.then goes.wherever
  obtain ⟨types, nesting, made, plain, frame, found, taken, f, groups, rfl, inducted, ⟨out, rfl, listed⟩, heads, facts_given, k_is⟩ := made_
  rw [WrittenBlock.added_is enough] at opens so_far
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
  onward recursor_names_told (own := r.own) (state := State.mk _ _ _ _) (by exact old so_far.enrolled) (by exact plain_held)
  rintro _ _ ⟨more', rfl, rnames, rnames_long, list', rfl, list_there'⟩
  have went' := so_far.enrolled.grows (state := State.mk locals0 globals' objects1 output') more' rfl
  have all_far := so_far.then went'.wherever
  straight []
  onward (declared_together_goes depth core (state := State.mk _ _ _ _) (lets := fun _ _ => True) (says := RecursorsMade (world.grown (written.added names ids frame.indices found taken.plain)) (written.block names ids frame.indices found taken.plain) (names.map .parameter) (nesting.closing written.parameters (made ++ plain)) (nesting.nested (written.constants names ids)) frame taken found (recursor_levels taken.anywhere names))
    (fun _ is => is) (fun ⟨_, _, _, is⟩ => is) (by exact went'.enrolled) (by exact list_there')
    (fun less _ now recursor_ids given goes long free ids_there => by
      have goes' := went'.then ⟨goes.globals, goes.output, goes.sees, goes.enrolled⟩
      obtain ⟨facts, there, k_is⟩ := k_is
      exact recursor_entries_told inducted enough opens rfl settled settled' counted' less goes'.enrolled (equipped.after (so_far.then goes'.wherever)) (facts_given.seen goes'.sees) ⟨facts, goes'.sees there (by nofun), k_is⟩ ids_there (long.trans rnames_long) (free calm))
    (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun less _ world now declared d _ goes => checks _ (.inr rfl) less world now declared d goes.enrolled)).keeps
  rintro value ⟨_, globals', objects2, output'⟩ ⟨⟨recursor_ids, entries, recursor_ids_long, -, ⟨told, rfl, recursed, -⟩, opens', -, goes'⟩, rfl⟩
  have last : Goes _ r (State.mk locals0 _ objects _) _ := all_far.then goes'.wherever
  straight []
  obtain ⟨_, _, _, _, _, _, _, _, told_long, _⟩ := id recursed
  exact ⟨ids, recursor_ids, types, nesting, made, plain, frame, found, taken, told, enough, inducted, opens, settled', recursed, by rw [recursor_ids_long, rnames_long, told_long], opens', last.globals, last.output, last.sees, last.enrolled⟩
rests_on inductive_attempt

/-- What `inductive_declared` takes in is a licensed block, and each recursor it adds is licensed by the block it is of. -/
theorem inductive_declared_goes (settled : world.Settled) (counted : world.Counted) (calm : r.waits = false) (depth : Nat) (core : Bool) {w levels : Value} {state : State} (h : Enrolled world r state.objects) (equipped : Equipped r state.globals state.objects)
    (writes : Writes (r.seen state.objects) written w) (levelled : Levelled (r.seen state.objects) levels w) (named : Items (r.seen state.objects) (names.map .text) levels) :
    Calls (checking depth) (key% "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts") [.object r.record, w, .truth core] state (Right fun value after => (∃ address, value = .object address) ∧ BlockLetIn world r names written state after) := by
  have there_is (address : Nat) : Gives exported (key% "missing (InductiveFacts?) -> bool") [.object address] (.truth false) := by word_does []
  have whole_is (address : Nat) : Gives exported (key% "! (InductiveFacts?) -> InductiveFacts") [.object address] (.object address) := by word_does [↓(there_is _).calls]
  obtain ⟨locals0, globals, objects, output⟩ := state
  refine Calls.right (function := function% "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  refine Calls.go (kept_facts_is depth (gives := fun value after => (∃ address, value = .object address) ∧ BlockLetIn world r names written (State.mk locals0 globals objects output) after) (State.mk _ _ _ _) (by exact h) (fun is => is.1) (fun ⟨is, ids, recursor_ids, a, b, c, d, e, f, g, i, j, k, l, m, n, o, p, goes⟩ => ⟨is, ids, recursor_ids, a, b, c, d, e, f, g, i, j, k, l, m, n, o, p, goes.globals, goes.output, goes.sees, goes.enrolled⟩) fun less _ more locals => ?_) (by easily) ?_
  · have grown := h.grows (state := State.mk locals0 globals objects output) more rfl
    refine Calls.rightly (inductive_attempt settled counted calm less core (state := State.mk _ _ _ _) (by exact grown.enrolled) (by have := equipped.after grown; exact this) (by exact writes.seen grown.sees) (by exact levelled.seen grown.sees) (by exact named.seen grown.sees)) ?_
    rintro _ _ ⟨is, ids, recursor_ids, a, b, c, d, e, f, g, i, j, k, l, m, n, o, p, goes⟩
    exact ⟨is, ids, recursor_ids, a, b, c, d, e, f, g, i, j, k, l, m, n, o, p, goes.globals, goes.output, Sees.then grown.sees goes.sees, goes.enrolled⟩
  rintro _ _ ⟨⟨address, rfl⟩, ids, recursor_ids, a, b, c, d, e, f, g, i, j, k, l, m, n, o, p, goes⟩
  straight [↓(whole_is _).calls]
  exact ⟨ids, recursor_ids, a, b, c, d, e, f, g, i, j, k, l, m, n, o, p, goes.globals, goes.output, goes.sees, goes.enrolled⟩
rests_on inductive_declared_goes
end Language.Kernel
