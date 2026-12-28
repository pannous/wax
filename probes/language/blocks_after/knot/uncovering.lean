/- A type gone into as far as it computes to a function's type: the kernel's `judged`. -/
import motive_made
import positive
import staying
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)}

theorem Uncovers.later {before after : Hypotheses} {term rest : Term} {entered : List (Int × Term)} (more : Later before after) (h : Uncovers world before term entered rest) : Uncovers world after term entered rest := by
  induction h with
  | rest is => exact .rest (is.later more)
  | binder is known fresh _ ih => exact .binder (is.later more) (more known) (fresh.later more) ih

/-- Its binders, each a new variable, and what is left. -/
def GoneInto (world : World) (types : List Term) (term : Term) (types' : List Term) (objects : List Object) (value : Value) : Prop := ∃ entered rest address l y, value = .object address ∧ objects[address]? = some (.record "Opened" [("binders", l), ("rest", y)]) ∧
  Uncovers world (typedBy types') term entered rest ∧ (entered.map (·.1)).Nodup ∧ (∀ one ∈ entered, typedBy types one.1 = none ∧ typedBy types' one.1 = some one.2) ∧ Fit world types' 0 rest ∧ Each objects (Binding objects) entered l ∧ Held objects rest y ∧
  ∀ some_, Closed (typedBy types') some_ → Inside some_ term → Stays some_ entered rest
theorem opened_made (a b : Value) (state : State) (post : Post) : Calls exported (key% "Opened (list<Local>, Term) -> Opened") [a, b] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Opened" [("binders", a), ("rest", b)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
theorem judged_goes : ∀ (depth : Nat), Below world depth → ∀ {types : List Term} {term : Term} {x : Value} {state : State}, Beside world types s held state.objects → state.globals = s.shared → Held ((s.by held).seen state.objects) term x → Fit world types 0 term →
    Calls (checking depth) (key% "judged (Checker, Term) -> Opened") [.object s.checker, x] state (ComesBeside world types s held state (GoneInto world types term)) := by
  intro depth
  induction depth using Nat.strongRecOn with | _ depth ih => ?_
  intro less types term x state h shares hx fits
  refine Calls.right (function := function% "judged (Checker, Term) -> Opened") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward Beside.computed (state := State.mk _ _ _ _) (by exact h) (less depth (by omega)) (by exact shares) (by exact hx) fits
  rintro t _ ⟨types1, objects1, rfl, since1, h1, type, ht, computes⟩
  obtain ⟨shape, shaped, reads, -⟩ := held_reads ht
  have reads := fun locals => reads (State.mk locals state.globals objects1 state.world) hide_sees
  cases type with
  | pi domain body =>
    obtain ⟨binder, y, z, rfl, hy, hz⟩ := shaped
    straight [reads]
    onward Beside.enters_local binder (state := State.mk _ _ _ _) (by exact h1) (by exact hy) computes.2.1
    rintro inside _ ⟨types2, objects2, rfl, since2, h2, id, new, bound, free, known, fresh⟩
    have fresh := fresh [body] (by simpa using computes.2.2.known)
    have bound' := bound
    obtain ⟨at_, binder', d, v, rfl, there, hd, varies⟩ := bound'
    straight [part_is (hide_sees there (by nofun)), List.lookup]
    onward Beside.placed (state := State.mk _ _ _ _) (by exact h2) rfl (by exact hz.seen since2.sees) (by exact varies.held)
    rintro w _ ⟨types3, objects3, rfl, since3, h3, hw⟩
    straight []
    have since23 := since2.then since3
    onward ih depth (by omega) (less.under (by omega)) (state := State.mk _ _ _ _) (by exact h3) (by exact shares) (by exact hw)
      (Fit.placed (values := [.free id]) (by simpa using since3.fits free) (by simpa using since23.fits computes.2.2))
    rintro _ _ ⟨types4, objects4, rfl, since4, h4, entered, rest, address, l, y, rfl, opened, uncovers, apart_, news, rest_fits, binds, hrest, stays⟩
    have onto := since3.then since4
    obtain ⟨since5, h5, one⟩ := h4.one_binder (bound.seen onto.sees)
    have opened := since5.sees opened (by nofun)
    straight [part_is (hide_sees opened (by nofun)), List.lookup]
    onward locals_joined_goes (state := State.mk _ _ _ _) (by exact h5) (by exact one) (by exact binds.seen since5.sees fun _ _ is => is.seen since5.sees)
    rintro l' _ ⟨types6, objects6, rfl, since6, h6, joined⟩
    have opened := since6.sees opened (by nofun)
    straight [part_is (hide_sees opened (by nofun)), List.lookup, ↓opened_made]
    obtain ⟨since7, h7⟩ := h6.makes [.record "Opened" [("binders", l'), ("rest", y)]]
    have last := since5.then (since6.then since7)
    have all := onto.then last
    refine ⟨types6, since1.then (since2.then all), h7, (id, domain) :: entered, rest, _, l', y, rfl, h6.stands.sees_new (Nat.le_refl _) (by simp), .binder ((since2.then all).onward computes.1) (all.extends known) (fresh.later all.extends) (uncovers.later last.extends), ?_, ?_, last.fits rest_fits, joined.seen since7.sees fun _ _ is => is.seen since7.sees, hrest.seen last.sees, fun some_ closed inside => ?_⟩
    · refine List.nodup_cons.mpr ⟨fun among => ?_, apart_⟩
      obtain ⟨one, among, same⟩ := List.mem_map.mp among
      have := (news one among).1
      rw [same, since3.extends known] at this; cases this
    · intro one among
      rcases List.mem_cons.mp among with rfl | among
      · exact ⟨since1.before new, all.extends known⟩
      · exact ⟨since1.before (since23.before (news one among).1), last.extends (news one among).2⟩
    · have inner := parts (Inside.within inside (closed.sooner (since2.then all).extends) computes.within).1
      exact ⟨inner.1, (stays (or_this some_ id) ((closed.adds inner.1 (all.extends known)).sooner last.extends) inner.2.read)⟩
  | _ =>
    first
      | (simp only [Shaped] at shaped; subst shaped)
      | obtain ⟨_, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
    straight [reads, ↓opened_made]
    obtain ⟨since2, h2⟩ := h1.makes [.list [], .record "Opened" [("binders", .object objects1.length), ("rest", t)]]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact ⟨types1, since1.then since2, h2, [], _, _, .object objects1.length, t, rfl, h1.stands.sees_new (by simp) (by simp), .rest computes.1, by simp, by simp, computes.2, ⟨_, [], rfl, h1.stands.sees_new (Nat.le_refl _) (by simp), rfl, by simp⟩, ht.seen since2.sees, fun some_ closed inside => (Inside.within inside (closed.sooner since2.extends) computes.within).1⟩
rests_on judged_goes
end Language.Kernel
