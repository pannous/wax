exec(open('../fix4.py').read().split("edit('standing.lean'")[0])
f='../stage/factorial_forms_proof.lean'
t=open(f).read()
t=t.replace("Ends exported","Ends program").replace("Give exported","Give program")
open(f,'w').write(t)
edit(f,[
("""variable {state after : State} {first second : Form} {a b : Int}
""","""variable {state after : State} {first second : Form} {a b : Int}

/-- The program itself or on a machine. -/
def Same (program : Program) : Prop := program.function = exported.function
/-- The program has room for this int. -/
def Room (program : Program) (n : Int) : Prop := program.machine = true → n.natAbs.log2 < leastUnsaidBits
theorem Room.less (h : Room program a) (less : b.natAbs ≤ a.natAbs) : Room program b := fun machine => by
  have h := h machine
  generalize leastUnsaidBits = bits at *
  by_cases zero : b.natAbs = 0
  · rw [zero]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) h
  · exact (Nat.log2_lt zero).mpr (Nat.lt_of_le_of_lt less ((Nat.log2_lt (by omega)).mp h))
"""),
("    (known : exported.function function = some","    (same : Same program) (known : exported.function function = some"),
("computes : ∀ state : State, state.operate operationName","computes : ∀ state : State, program.operate state operationName"),
("Ends.call given known rfl body","Ends.call given (same ▸ known) rfl body"),
("theorem less (given","theorem less (same : Same program) (given"),
("theorem minus (given","theorem minus (same : Same program) (room : Room program (a - b)) (given"),
("theorem times (given","theorem times (same : Same program) (room : Room program (a * b)) (given"),
("""after (.value (.truth (a < b))) :=
  in_place (by rfl) (by rfl) (fun _ => by simp [State.operate, operation]) given""","""after (.value (.truth (a < b))) :=
  in_place same (by rfl) (by rfl) (fun _ => by simp [Program.operate, State.outgrown, State.operate, operation]) given"""),
("  in_place (by rfl) (by rfl) (fun _ => by simp [State.operate, operation]) given","  in_place same (by rfl) (by rfl) (fun _ => by simpa [Program.operate, State.outgrown, State.operate, operation] using room) given",2),
("""/-- The factorial the compiler takes gives, on every int, the factorial the kernel reasons about. -/
theorem factorial_runs (before : State) (n : Int) : Runs exported before""","""theorem factorial_some (n : Int) : whole (factorial (ofWhole n)) ≠ 0 := by
  have (size : Nat) : ∀ n : Int, n.toNat ≤ size → whole (factorial (ofWhole n)) ≠ 0 := by
    induction size with
    | zero => intro n small; rw [factorial_below n (by omega)]; decide
    | succ size ih =>
      intro n small
      by_cases h : n < 2
      · rw [factorial_below n h]; decide
      · rw [factorial_above n h]; exact Int.mul_ne_zero (by omega) (ih _ (by omega))
  exact this _ n (Nat.le_refl _)

/-- The factorial the compiler takes gives, on every int, the factorial the kernel reasons about; on a machine, where that has room. -/
theorem factorial_runs {program : Program} (same : Same program) (before : State) (n : Int) (room : Room program (whole (factorial (ofWhole n)))) : Runs program before"""),
("(n : Int), n.toNat ≤ size → ∀ state : State,","(n : Int), n.toNat ≤ size → Room program (whole (factorial (ofWhole n))) → ∀ state : State,"),
("      intro n small state\n","      intro n small room state\n",2),
(".choose (less (.cons",".choose (less same (.cons",2),
("rw [factorial_above n h]; simp only [h, decide_false]","rw [factorial_above n h] at room ⊢; simp only [h, decide_false]"),
("        have inner := Ends.call (.cons (minus (.cons at_name (.cons .number .nil))) .nil) known rfl (ih (n - 1) (by omega) state) (by simp [called])\n        exact times (",
"""        have some := Int.natAbs_pos.mpr (factorial_some (n - 1))
        have most := Nat.le_mul_of_pos_right n.natAbs some
        have most' := Nat.le_mul_of_pos_left (whole (factorial (ofWhole (n - 1)))).natAbs (show 0 < n.natAbs by omega)
        have inner := Ends.call (.cons (minus same (room.less (by rw [Int.natAbs_mul]; omega)) (.cons at_name (.cons .number .nil))) .nil) (same ▸ known) rfl (ih (n - 1) (by omega) (room.less (by rw [Int.natAbs_mul]; exact most')) state) (by simp [called])
        exact times same room ("""),
("runs_of_ends known rfl (main n.toNat n (Nat.le_refl _) before)","runs_of_ends (same ▸ known) rfl (main n.toNat n (Nat.le_refl _) room before)"),
])
