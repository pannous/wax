/- An environment that stands: what it tells of is a settled, counted world. Each statement that ends leaves one from which the next may start. -/
import recursor_belongs
import quotients_told
import inductive_declared
import found_names
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
variable {world : World} {r : Roll} {waits : Int → Prop} {all : Dependences} {names : List String} {written : WrittenBlock} {equality : Int}

/-- The environment tells of this world, which is settled and whose blocks have the binders their counts say, the checker's constants are there, and the lists say of every declaration exactly the axioms it comes to through what it depends on; these ids are promises whose declarations may come. -/
structure Upright (world : World) (r : Roll) (waits : Int → Prop) (all : Dependences) (state : State) : Prop where
  settled : world.Settled
  counted : world.Counted
  enrolled : Enrolled world (r.rooted world waits all) state.objects
  equipped : Equipped r state.globals state.objects
  kept : ListsKept (r.seen state.objects) state.globals
theorem Upright.after {larger : World} {waits' : Int → Prop} {all' : Dependences} {state after : State} (h : Upright world r waits all state) (settled : larger.Settled) (counted : larger.Counted) (goes : Goes larger (r.rooted larger waits' all') state after) : Upright larger r waits' all' after :=
  ⟨settled, counted, goes.enrolled, h.equipped.seen goes.globals goes.sees, goes.globals ▸ h.kept.seen goes.sees⟩
/-- What stands is told of. -/
theorem Upright.rooted (h : Upright world r waits all state) : ∃ kept, Rooted world waits kept all ∧ Enrolled world ((r.rooted world waits all).exactly kept) state.objects := h.enrolled.exactly

/-- What waits is declared. -/
theorem Upright.awaited {id : Int} (h : Upright world r waits all state) (is : waits id) : world.declared id ≠ none := let ⟨_, rooted, _⟩ := h.rooted; rooted.awaited is

theorem Writes.called {objects : List Object} {value : Value} (h : Writes objects written value) : BlockCalled (fun _ => True) objects value := by
  obtain ⟨address, levels, list, is, there, place, types, a, b, long, each⟩ := h
  refine ⟨address, levels, _, list, is, there, place, types, a, b, fun type among => ?_⟩
  obtain ⟨n, low, rfl⟩ := List.getElem_of_mem among
  obtain ⟨_, is, address, name, x, cases, is', there, -, place, all, a, b, long, each⟩ := each n _ (List.getElem?_eq_getElem (long ▸ low))
  cases (List.getElem?_eq_getElem low).symm.trans is
  refine ⟨address, _, x, cases, is', there, place, all, a, b, fun case among => ?_⟩
  obtain ⟨n, low, rfl⟩ := List.getElem_of_mem among
  obtain ⟨_, is, address, name, y, is', there, -⟩ := each n _ (List.getElem?_eq_getElem (long ▸ low))
  cases (List.getElem?_eq_getElem low).symm.trans is
  exact ⟨address, name, y, is', there, trivial⟩
/-- `inductive_declared` where no promise waits: any names will do. -/
theorem inductive_unawaited (settled : world.Settled) (counted : world.Counted) (none_ : ∀ id, ¬ r.waits id) (unmet : ∀ name id, world.declared id = none → r.means name id) (depth : Nat) (core : Bool) {w levels : Value} {state : State} (h : Enrolled world r state.objects) (equipped : Equipped r state.globals state.objects)
    (writes : Writes (r.seen state.objects) written w) (levelled : Levelled (r.seen state.objects) levels w) (named : Items (r.seen state.objects) (names.map .text) levels) :
    Calls (checking depth) (key% "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts") [.object r.record, w, .truth core] state (Right fun value after => (∃ address, value = .object address) ∧ BlockLetIn world r names written value state after) :=
  inductive_declared_goes settled counted unmet (fun _ id _ is _ => absurd is (none_ id)) (fun _ id is _ => none_ id is) depth core h equipped writes writes.called levelled named

/-- A declaration checked by itself leaves an environment that stands: it depends on what its type and its value use, and on itself where it is an axiom or named Fail. Where it keeps a promise it is awaited no more. -/
theorem declared_onward {declared : Declared} {law : Bool} {offered : Option Term} {d : Value} (core : Bool) {state after : State} {value : Value} (h : Upright world r waits all state) (offers : Offers (r.seen state.objects) declared law offered d)
    (runs : Runs exported state (key% "declared (Environment, Declaration, bool) -> int") [.object r.record, d, .truth core] after (.value value)) :
    ∃ id : Int, value = .int id ∧ LetIn world (r.rooted world waits all) id d declared law offered state after ∧ world.Within (world.with id declared) ∧ world.Became all waits (world.with id declared) (all.with id ⟨Uses (declared.type :: offered.toList), Axiomatic (r.seen state.objects) d ∨ r.Fails after.objects id⟩) (fun other => waits other ∧ other ≠ id) ∧
      Upright (world.with id declared) r (fun other => waits other ∧ other ≠ id) (all.with id ⟨Uses (declared.type :: offered.toList), Axiomatic (r.seen state.objects) d ∨ r.Fails after.objects id⟩) after := by
  obtain ⟨id, is, let_in, -⟩ := declared_right (r := r.rooted world waits all) h.settled core h.enrolled ⟨h.equipped.rows, h.equipped.constants⟩ offers (fun name _ => h.enrolled.unmet name) runs
  have goes := let_in.rooted
  obtain ⟨free, licensed, settled, -⟩ := _root_.id let_in
  exact ⟨id, is, let_in, World.with_within free, let_in.became offers, h.after settled (h.counted.with free) goes⟩
rests_on declared_onward
/-- So does a promise of one, under a name that may be promised, awaited from then on: it depends on what its type uses, and on itself. -/
theorem promise_onward {declared : Declared} {law : Bool} {offered : Option Term} {d : Value} (core named : Bool) {state after : State} {value : Value} (axiomatic : Axiomatic (r.seen state.objects) d) (bare : offered = none) (h : Upright world r waits all state) (offers : Offers (r.seen state.objects) declared law offered d) (promisable : ∀ name, Bears (r.seen state.objects) d name → Promisable name)
    (runs : Runs exported state (key% "promise (Environment, Declaration, bool, bool) -> ø") [.object r.record, d, .truth core, .truth named] after (.value value)) :
    ∃ id : Int, PromisedIn world (r.rooted world waits all) id d declared law offered state after ∧ world.Within (world.with id declared) ∧ world.Became all waits (world.with id declared) (all.with id ⟨Uses [declared.type], True⟩) (fun other => waits other ∨ other = id) ∧ Upright (world.with id declared) r (fun other => waits other ∨ other = id) (all.with id ⟨Uses [declared.type], True⟩) after := by
  obtain ⟨id, let_in, -⟩ := promise_right (r := r.promising world waits all) h.settled core named axiomatic h.enrolled.promising ⟨h.equipped.rows, h.equipped.constants⟩ offers (fun name is _ _ _ => promisable name is) runs
  have goes := let_in.rooted axiomatic bare
  obtain ⟨free, licensed, settled, goes_⟩ := _root_.id let_in
  have last := Goes.meaning goes_ (means := fun name other => waits other → Promisable name) fun _ _ _ means is => means (.inl is)
  exact ⟨id, ⟨free, licensed, settled, last⟩, World.with_within free, let_in.became axiomatic bare offers, h.after settled (h.counted.with free) goes⟩
rests_on promise_onward
/-- `inductive_declared` where only words for types wait: any names will do. -/
theorem inductive_worded (h : Upright world r waits all state) (words : ∀ id, waits id → world.Word id) (depth : Nat) (core : Bool) {w levels : Value} (writes : Writes (r.seen state.objects) written w) (levelled : Levelled (r.seen state.objects) levels w) (named : Items (r.seen state.objects) (names.map .text) levels) :
    Calls (checking depth) (key% "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts") [.object r.record, w, .truth core] state (Right fun value after => (∃ address, value = .object address) ∧ BlockLetIn world (r.rooted world waits all) names written value state after) :=
  inductive_declared_goes h.settled h.counted h.enrolled.unmet (fun _ id _ is _ => words id is) (fun type _ waited means => (means waited).1 type rfl) depth core h.enrolled ⟨h.equipped.rows, h.equipped.constants⟩ writes writes.called levelled named
rests_on inductive_worded
theorem BlockLetIn.fits {names : List String} {means : String → Int → Prop} {value : Value} {state after : State} (h : BlockLetIn world { r with means } names written value state after) (more : ∀ name id, means name id → r.means name id) : BlockLetIn world r names written value state after :=
  let ⟨ids, recursor_ids, a, b, c, d, e, f, g, i, j, k, l, m, n, o, p, q, v1, v2, v3, v4, v5, goes⟩ := h
  ⟨ids, recursor_ids, a, b, c, d, e, f, g, i, j, k, l, m, n, o, p, q, v1, v2, v3, v4, v5, Goes.fits (means := means) goes fun name id _ => more name id⟩
/-- So do types declared together, with their recursors, where only words for types wait under the name of a case: a type may keep a promise. Each type and case depends on what all of them use, each recursor on what its type uses. -/
theorem inductive_onward {w levels : Value} (core : Bool) {state after : State} {value : Value} (h : Upright world r waits all state) (writes : Writes (r.seen state.objects) written w) {called : String → Prop} (called_ : BlockCalled called (r.seen state.objects) w) (clear_ : ∀ name id, called name → waits id → Under state.objects (.object r.record) name id → world.Word id) (levelled : Levelled (r.seen state.objects) levels w) (named : Items (r.seen state.objects) (names.map .text) levels)
    (runs : Runs exported state (key% "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts") [.object r.record, w, .truth core] after (.value value)) :
    BlockLetIn world (r.rooted world waits all) names written value state after ∧ ∃ added larger more, world.Within larger ∧ all.Blocked world names written added larger more ∧ world.Became all waits larger more (Unkept waits added) ∧ Upright larger r (Unkept waits added) more after := by
  obtain ⟨-, let_in⟩ := Calls.finished (fun depth => inductive_declared_goes (r := { r.rooted world waits all with means := fun name id => waits id → Promisable name ∧ Under state.objects (.object r.record) name id }) h.settled h.counted (fun name id none is => absurd none (h.awaited is)) (fun name id is waited means => clear_ name id is waited (means waited).2) (fun type id waited means => (means waited).1.1 type rfl) depth core
    (Enrolled.fits (r := { r.rooted world waits all with means := fun name id => waits id → Promisable name ∧ Under state.objects (.object r.record) name id }) (means := fun name id => (waits id → Promisable name) ∧ Under state.objects (.object r.record) name id) h.enrolled.under fun _ _ _ means is => ⟨means.1 is, means.2⟩) ⟨h.equipped.rows, h.equipped.constants⟩ writes called_ levelled named) runs
  have let_in := BlockLetIn.fits (r := r.rooted world waits all) let_in fun _ _ means is => (means is).1
  obtain ⟨added, larger, more, within, settled, counted, -, -, vacant, blocked, goes⟩ := let_in.settled h.settled h.counted
  exact ⟨let_in, added, larger, more, within, blocked, .block .same vacant blocked settled, h.after settled counted goes⟩
rests_on inductive_onward
/-- And so do the quotients, whose names are never promised, each part of which depends on what its type uses. -/
theorem quotients_onward {others : List Level} {x : Value} {state after : State} {value : Value} (h : Upright world r waits all state) (hx : Held (r.seen state.objects) (.constant equality others) x)
    (runs : Runs exported state (key% "quotients_declared (Environment, Term) -> ø") [.object r.record, x] after (.value value)) :
    QuotientsLetIn world (r.rooted world waits all) equality state after ∧ ∃ larger more, world.Within larger ∧ (∃ added, all.Joined world Entry.Rests added more) ∧ world.Became all waits larger more waits ∧ Upright larger r waits more after := by
  have let_in := Calls.finished (fun depth => quotients_declared_goes (r := r.rooted world waits all) h.settled h.counted h.enrolled.unmet (fun name is id waited means => (means waited).2 is) depth h.enrolled ⟨h.equipped.rows, h.equipped.constants⟩ h.kept.1 hx) runs
  obtain ⟨none_, equates, added, parts, opens, settled, counted, within, fresh, goes⟩ := id let_in
  obtain ⟨now, ⟨kept, rooted, notes⟩, enrolled⟩ := goes.enrolled.exactly
  have unkept := rooted.unkept fresh
  obtain ⟨more, rooted, joined, -⟩ := rooted.notes_fresh notes opens fresh
  exact ⟨let_in, _, more, within, ⟨added, joined⟩, by subst parts; exact .quotients .same none_ equates opens fresh joined settled, h.after settled counted ⟨goes.globals, goes.output, goes.sees, Enrolled.same_waits (r := r.rooted _ waits more) (Unkept.fresh unkept) (enrolled.known fun _ is => is ▸ ⟨rooted.exact_, rooted.told, rooted.names, rooted.waits⟩)⟩⟩
rests_on quotients_onward
end Language.Kernel
