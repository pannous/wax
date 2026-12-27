/- An environment that stands: what it tells of is a settled, counted world. Each statement that ends leaves one from which the next may start. -/
import recursor_belongs
import quotients_told
import inductive_declared
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
variable {world : World} {r : Roll} {names : List String} {written : WrittenBlock} {equality : Int}

/-- The environment tells of this world, which is settled and whose blocks have the binders their counts say, and the checker's constants are there. -/
structure Upright (world : World) (r : Roll) (state : State) : Prop where
  settled : world.Settled
  counted : world.Counted
  enrolled : Enrolled world r state.objects
  equipped : Equipped r state.globals state.objects
  kept : LevelsKept (r.seen state.objects) state.globals
theorem Upright.after {larger : World} {state after : State} (h : Upright world r state) (settled : larger.Settled) (counted : larger.Counted) (goes : Goes larger r state after) : Upright larger r after :=
  ⟨settled, counted, goes.enrolled, h.equipped.after goes, kept_after h.kept goes⟩

/-- A declaration checked by itself leaves an environment that stands. -/
theorem declared_onward {declared : Declared} {law : Bool} {offered : Option Term} {d : Value} (core : Bool) {state after : State} {value : Value} (h : Upright world r state) (offers : Offers (r.seen state.objects) declared law offered d)
    (runs : Runs exported state (key% "declared (Environment, Declaration, bool) -> int") [.object r.record, d, .truth core] after (.value value)) :
    ∃ id : Int, value = .int id ∧ LetIn world r id declared law offered state after ∧ world.Within (world.with id declared) ∧ Upright (world.with id declared) r after := by
  obtain ⟨id, is, let_in, -⟩ := declared_right h.settled core h.enrolled h.equipped offers runs
  obtain ⟨free, licensed, settled, goes⟩ := _root_.id let_in
  exact ⟨id, is, let_in, World.with_within free, h.after settled (h.counted.with free) goes⟩
rests_on declared_onward
/-- So does a promise of one. -/
theorem promise_onward {declared : Declared} {law : Bool} {offered : Option Term} {d : Value} (waits : r.waits = true) (core named : Bool) {state after : State} {value : Value} (assumed : declared.kind = .postulate) (h : Upright world r state) (offers : Offers (r.seen state.objects) declared law offered d)
    (runs : Runs exported state (key% "promise (Environment, Declaration, bool, bool) -> ø") [.object r.record, d, .truth core, .truth named] after (.value value)) :
    ∃ id : Int, LetIn world r id declared law offered state after ∧ world.Within (world.with id declared) ∧ Upright (world.with id declared) r after := by
  obtain ⟨id, let_in, -⟩ := promise_right waits h.settled core named assumed h.enrolled h.equipped offers runs
  obtain ⟨free, licensed, settled, goes⟩ := _root_.id let_in
  exact ⟨id, let_in, World.with_within free, h.after settled (h.counted.with free) goes⟩
rests_on promise_onward
/-- So do types declared together, with their recursors. -/
theorem inductive_onward {w levels : Value} (calm : r.waits = false) (core : Bool) {state after : State} {value : Value} (h : Upright world r state) (writes : Writes (r.seen state.objects) written w) (levelled : Levelled (r.seen state.objects) levels w) (named : Items (r.seen state.objects) (names.map .text) levels)
    (runs : Runs exported state (key% "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts") [.object r.record, w, .truth core] after (.value value)) :
    BlockLetIn world r names written state after ∧ ∃ larger, world.Within larger ∧ Upright larger r after := by
  obtain ⟨-, let_in⟩ := Calls.finished (fun depth => inductive_declared_goes h.settled h.counted calm depth core h.enrolled h.equipped writes levelled named) runs
  obtain ⟨larger, within, settled, counted, goes⟩ := let_in.settled h.settled h.counted
  exact ⟨let_in, larger, within, h.after settled counted goes⟩
rests_on inductive_onward
/-- And so do the quotients. -/
theorem quotients_onward {others : List Level} {x : Value} (calm : r.waits = false) {state after : State} {value : Value} (h : Upright world r state) (hx : Held (r.seen state.objects) (.constant equality others) x)
    (runs : Runs exported state (key% "quotients_declared (Environment, Term) -> ø") [.object r.record, x] after (.value value)) :
    QuotientsLetIn world r equality state after ∧ ∃ larger, world.Within larger ∧ Upright larger r after := by
  have let_in := Calls.finished (fun depth => quotients_declared_goes h.settled h.counted calm depth h.enrolled h.equipped h.kept hx) runs
  obtain ⟨-, -, added, -, -, settled, counted, within, goes⟩ := id let_in
  exact ⟨let_in, _, within, h.after settled counted goes⟩
rests_on quotients_onward
end Language.Kernel
