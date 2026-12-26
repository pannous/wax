exec(open("../room1.py").read().split("edit(\"wasm/forms.lean\"")[0])
t=open("kept.lean").read()
i=t.index("theorem one_is"); j=t.index("/-- What the limbs from the top down")
new='''/-- The sizes the program keeps from their first use on, 1 and 2^62, where it has them. -/
structure Sizes (state : State) (among : Nat → Prop) : Prop where
  one : ∀ value, state.globals.lookup (key% "ONE () -> Magnitude") = some value → Whole state.objects 1 value among
  small : ∀ value, state.globals.lookup (key% "SMALL_SIZE () -> Magnitude") = some value → Whole state.objects 4611686018427387904 value among
/-- All that is shared but these sizes is as it was. -/
def Shares (before after : State) : Prop := ∀ key, key ≠ key% "ONE () -> Magnitude" → key ≠ key% "SMALL_SIZE () -> Magnitude" → after.globals.lookup key = before.globals.lookup key
theorem Shares.same {before after : State} (same : after.globals = before.globals) : Shares before after := fun _ _ _ => by rw [same]
theorem Shares.trans {first second third : State} (one : Shares first second) (two : Shares second third) : Shares first third := fun key a b => (two key a b).trans (one key a b)
theorem Sizes.grown {state now : State} {among : Nat → Prop} (sizes : Sizes state among) (more : state.objects <+: now.objects) (globals : now.globals = state.globals) : Sizes now among := by
  obtain ⟨more, is⟩ := more
  exact ⟨fun value there => is ▸ (sizes.one value (globals ▸ there)).later more, fun value there => is ▸ (sizes.small value (globals ▸ there)).later more⟩
/-- What the first use of such a size leaves, and each later one. -/
def SizeKept (state : State) (among : Nat → Prop) (n : Nat) : Post := fun outcome after =>
  ∃ value more, outcome = .value value ∧ after.locals = state.locals ∧ after.objects = state.objects ++ more ∧ after.output = state.output ∧ Shares state after ∧ Sizes after among ∧ Whole after.objects n value among
theorem one_is {state : State} {among : Nat → Prop} (sizes : Sizes state among) (new : ∀ list, state.objects.length ≤ list → among list) : Calls inWords (key% "ONE () -> Magnitude") [] state (SizeKept state among 1) := by
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  cases there : state.globals.lookup (key% "ONE () -> Magnitude") with
  | some value =>
    limbs_do [there]
    exact ⟨nofun, value, [], rfl, rfl, by simp, rfl, .same rfl, sizes.grown (List.prefix_refl _) rfl, sizes.one value there⟩
  | none =>
    limbs_do [there, ↓sized_in]
    have made : Whole (state.objects ++ [.list [.int 1], .record "Magnitude" [("limbs", .object state.objects.length)]]) 1 (.object (state.objects.length + 1)) among :=
      ⟨[1], ⟨_, state.objects.length, rfl, by simp, by simp [Listed, digits], new _ (Nat.le_refl _)⟩, by simp [worth], by simp [Bounded], by simp [Topped]⟩
    refine ⟨_, _, rfl, rfl, rfl, rfl, fun key one _ => ?_, ⟨fun value is => ?_, fun value is => ?_⟩, made⟩
    · simp [State.share, lookup_replaced, one]
    · simp only [State.share, lookup_replaced, ite_true, Option.some.injEq] at is; exact is ▸ made
    · simp only [State.share, lookup_replaced] at is; exact (sizes.small value (by simpa using is)).later _
/-- The size of the smallest int past the small ones. -/
theorem small_size_is {state : State} {among : Nat → Prop} (sizes : Sizes state among) (new : ∀ list, state.objects.length ≤ list → among list) :
    Calls inWords (key% "SMALL_SIZE () -> Magnitude") [] state (SizeKept state among 4611686018427387904) := by
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  cases there : state.globals.lookup (key% "SMALL_SIZE () -> Magnitude") with
  | some value =>
    limbs_do [there]
    exact ⟨nofun, value, [], rfl, rfl, by simp, rfl, .same rfl, sizes.grown (List.prefix_refl _) rfl, sizes.small value there⟩
  | none =>
  limbs_do [there, ↓small_word_is.calls, ↓word_before]
  refine Calls.new (magnitude_is (n := 4611686018427387903) (by decide)) ?_
  rintro _ m1 below
  limbs_do []
  refine (one_is (among := among) (sizes.grown (by exact ⟨m1, rfl⟩) (by rfl)) (by intro list late; exact new list (by simp at late; omega))).then ?_
  rintro _ ⟨locals, globals, objects, output⟩ ⟨one, m2, rfl, locals_is, objects_is, output_is, shares, sizes, one_there⟩
  dsimp only at locals_is objects_is output_is
  subst locals_is objects_is output_is
  limbs_do []
  refine Calls.new (sum_is (x := 4611686018427387903) (y := 1) (by exact below.anywhere.later _) one_there.anywhere (fits_word (by decide)) (fits_limb (by decide))) ?_
  rintro _ m3 whole
  limbs_do []
  have whole := whole.among (other := among) fun _ _ late => new _ (by simp at late ⊢; omega)
  refine ⟨_, m1 ++ (m2 ++ m3), rfl, rfl, by simp, rfl, fun key one small => ?_, ⟨fun value is => ?_, fun value is => ?_⟩, whole⟩
  · simp [State.share, lookup_replaced, small]; exact shares key one small
  · simp only [State.share, lookup_replaced] at is; exact (sizes.one value (by simpa using is)).later m3
  · simp only [State.share, lookup_replaced, ite_true, Option.some.injEq] at is; exact is ▸ whole
'''
open("kept.lean","w").write(t[:i]+new+t[j:])
