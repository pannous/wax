t=open('wasm/runtime.lean').read()
t=t.replace('''end
end Layout
end Language.Wasm
''','''/-- An int the machine is said to have leaves the runtime room for its work on it. -/
theorem Allowed.room (allowed : Allowed kept) (is : inWord n = true ∨ n ∈ kept) : Kernel.Fits (n.natAbs * 1000000000 * 1000000000) := by
  rcases is with low | member
  · intro k less
    rcases Nat.lt_or_ge k 268435456 with few | many
    · exact few
    · have := Nat.pow_le_pow_right (n := 1000000000) (by decide) (show 5 ≤ k by omega)
      have := (in_word.mp low).1; have := (in_word.mp low).2
      omega
  · exact allowed.fits n member
theorem machine_has (ready : (layout.heap (machine (functions := functions) (first := first) kept apart)).ready s) (holds : (machine (layout := layout) (functions := functions) (first := first) kept apart).holds s word n) : inWord n = true ∨ n ∈ kept := by
  obtain ⟨_, _, _, _, _, _, inside⟩ := ready
  exact holds.imp (fun h => in_word.mpr h.1) fun ⟨_, _, there⟩ => inside n (List.mem_of_getElem? there)
/-- The runtime's word for a value is the program's. -/
theorem word_answered (is : Kernel.Stands s.ints n value) (stands : Stands (layout.heap (runtime (mine := mine) (other := other) (functions := functions) (first := first))) s.turned .int value vs) :
    ∃ v, vs = [v] ∧ (layout.heap (machine (functions := functions) (first := first) kept apart)).whole n s v := by
  rcases is with ⟨low, rfl⟩ | ⟨place, rfl, there⟩
  · cases stands with | int holds => exact ⟨_, rfl, _, rfl, .inl holds⟩
  · cases stands with | bare same => exact ⟨_, rfl, _, rfl, .inr ⟨place, same, there⟩⟩

/-- The runtime's function that does a row past the machine's words. -/
def carried : Row → Option String
  | .below => key% "carried_below (int, int) -> bool" | .not_above => key% "carried_not_above (int, int) -> bool"
  | .above => key% "carried_above (int, int) -> bool" | .not_below => key% "carried_not_below (int, int) -> bool"
  | .sum => key% "carried_sum (int, int) -> int" | .difference => key% "carried_difference (int, int) -> int" | .product => key% "carried_product (int, int) -> int"
  | .quotient => key% "carried_quotient (int, int) -> int" | .remainder => key% "carried_remainder (int, int) -> int"
  | _ => none
/-- What its forms leave: the row's result, as the runtime's words say it. -/
def Answers (ints : List Int) (value : Value) : Value → Prop
  | .int n => Kernel.Stands ints n value
  | result => value = result
theorem carried_does {row : Row} {state : State} {bigs : List Int} {va vb : Value} (is : carried row = some key) (allowed : Allowed kept) (asked : row.asked a b) (room : row.kept kept a b) (one : inWord a = true ∨ a ∈ kept) (two : inWord b = true ∨ b ∈ kept)
    (numbering : Kernel.Numbering state bigs) (few : bigs.length < 2 ^ 29) (is_a : Kernel.Stands bigs a va) (is_b : Kernel.Stands bigs b vb) :
    Calls Kernel.inWords key [va, vb] state fun outcome after => ∃ value more, outcome = .value value ∧ Kernel.Numbering after (bigs ++ more) ∧ (∀ n ∈ more, inWord n = true ∨ n ∈ kept) ∧ Answers (bigs ++ more) value (row.gives a b) := by
  have big_a := allowed.room one
  have big_b := allowed.room two
  have mid_a : Kernel.Fits (a.natAbs * 1000000000) := big_a.less (by omega)
  have low_a : Kernel.Fits a.natAbs := big_a.less (by omega)
  have low_b : Kernel.Fits b.natAbs := big_b.less (by omega)
  have result {n : Int} (same : row.gives a b = .int n) : Kernel.Fits n.natAbs := (allowed.room (room n same)).less (by omega)
  have int {n : Int} (same : row.gives a b = .int n) (h : Calls Kernel.inWords key [va, vb] state (Kernel.Computed state bigs n)) :
      Calls Kernel.inWords key [va, vb] state fun outcome after => ∃ value more, outcome = .value value ∧ Kernel.Numbering after (bigs ++ more) ∧ (∀ n ∈ more, inWord n = true ∨ n ∈ kept) ∧ Answers (bigs ++ more) value (row.gives a b) := by
    refine h.then ?_
    rintro _ _ ⟨value, more, rfl, numbering', new, stands, _⟩
    exact ⟨value, more, rfl, numbering', fun m member => new m member ▸ room n same, by rw [same]; exact stands⟩
  have order {yes : Bool} (same : row.gives a b = .truth yes) (h : Calls Kernel.inWords key [va, vb] state (Kernel.New state fun _ value => value = .truth yes)) :
      Calls Kernel.inWords key [va, vb] state fun outcome after => ∃ value more, outcome = .value value ∧ Kernel.Numbering after (bigs ++ more) ∧ (∀ n ∈ more, inWord n = true ∨ n ∈ kept) ∧ Answers (bigs ++ more) value (row.gives a b) := by
    refine h.then ?_
    sorry
  cases row <;> simp only [carried, Option.some.injEq, reduceCtorEq] at is <;> subst is
  · exact order rfl (Kernel.carried_below_is numbering few is_a is_b low_a low_b)
  · exact order rfl (Kernel.carried_not_above_is numbering few is_a is_b low_a low_b)
  · exact order rfl (Kernel.carried_above_is numbering few is_a is_b low_a low_b)
  · exact order rfl (Kernel.carried_not_below_is numbering few is_a is_b low_a low_b)
  · exact int rfl (Kernel.carried_sum_is numbering few is_a is_b low_a low_b (result rfl))
  · exact int rfl (Kernel.carried_difference_is numbering few is_a is_b low_a low_b (result rfl))
  · exact int rfl (Kernel.carried_product_is numbering few is_a is_b low_a low_b (result rfl))
  · exact int rfl (Kernel.carried_quotient_is numbering few is_a is_b (asked.1 rfl) mid_a big_b)
  · exact int rfl (Kernel.carried_remainder_is numbering few is_a is_b (asked.1 rfl) mid_a big_b)

/-- So each slow word that is one of them does its row. -/
theorem slow_is {row : Row} {signature : Signature} (allowed : Allowed kept) (carries : ∀ start, Carries Kernel.inWords functions m (layout.heap (runtime_from (mine := mine) (other := other) (functions := functions) (first := first) start)) signatures)
    (is : carried row = some key) (known : signature ∈ signatures.functions key) (takes : signature.takes = [.int, .int]) (gives : signature.gives = if row.compares then .truth else .int) :
    (layout.heap (machine (functions := functions) (first := first) kept apart)).Slow kept m row signature.place := by
  obtain ⟨address, _, _, _, _, _, _, _, at_address, _⟩ := (carries default).function _ _ known
  refine ⟨address, at_address, fun short ⟨asked, room⟩ ready one two h => ?_⟩
  obtain ⟨s', vs, value, quiet, right, stands, h⟩ := runtime_called allowed carries known takes at_address (good := fun ints value => Answers ints value (row.gives _ _))
    (fun numbering few is_a is_b => carried_does is allowed asked room (machine_has ready one) (machine_has ready two) numbering few is_a is_b) short ready one two h
  rw [gives] at stands
  cases row <;> simp only [carried, reduceCtorEq] at is
  case below | not_above | above | not_below => cases right; cases stands; exact ⟨s', _, quiet, rfl, h⟩
  all_goals
    obtain ⟨v, rfl, whole⟩ := word_answered (kept := kept) (apart := apart) right stands
    exact ⟨s', v, quiet, whole, h⟩
rests_on slow_is
end
end Layout
end Language.Wasm
''')
open('wasm/runtime.lean','w').write(t)
