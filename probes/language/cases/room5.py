import re,sys
def edit(path, pairs):
    text=open(path).read()
    for old,new in pairs:
        assert old in text,(path,old[:60]); text=text.replace(old,new)
    open(path,'w').write(text)
edit('factorial.lean',[
('''/-- The program has room for this int. -/
def Fitting (program : Forms.Program) (n : Int) : Prop := program.room = .machine → n.natAbs.log2 < leastUnsaidBits
theorem Same.room (same : Same program) : program.room = .endless ∨ program.room = .machine := by
  have := same.2
  cases is : program.room <;> simp_all
''','''/-- A machine that keeps these ints past a word has room for this one. -/
def Fits (kept : List Int) (n : Int) : Prop := n.natAbs.log2 < leastUnsaidBits ∧ (inWord n || kept.contains n) = true
/-- The program has room for this int. -/
def Fitting (program : Forms.Program) (n : Int) : Prop := ∀ kept, program.room = .machine kept → Fits kept n
/-- A program that has room for the ints on the way to a factorial: the numbers up to this one, and their factorials. -/
def Climbs (fits : Int → Prop) (n : Int) : Prop := ∀ k : Int, 1 ≤ k → k ≤ n → fits k ∧ fits (whole (factorial (ofWhole k)))
theorem Same.room (same : Same program) : program.room = .endless ∨ ∃ kept, program.room = .machine kept := by
  have := same.2
  cases is : program.room <;> simp_all
'''),
('rcases same.room with is | is <;> simp [is, Program.operate, Program.outgrown, State.outgrown, State.operate, operation]','rcases same.room with is | ⟨kept, is⟩ <;> simp [is, Program.operate, Program.outgrown, State.outgrown, State.operate, operation, keeps]'),
('rcases same.room with is | is\n','rcases same.room with is | ⟨kept, is⟩\n'),
('''    · simpa [is, Program.operate, Program.outgrown, State.outgrown, State.operate, operation] using room is) given''','''    · have ⟨low, there⟩ := room kept is
      have low := Nat.not_le.mpr low
      simp_all [Program.operate, Program.outgrown, State.outgrown, State.operate, operation, keeps]) given'''),
('(room : Fitting program (whole (factorial (ofWhole n)))) : Runs','(room : Climbs (Fitting program) n) : Runs'),
('Fitting program (whole (factorial (ofWhole n))) → ∀ state','Climbs (Fitting program) n → ∀ state'),
('rw [factorial_above n h] at room ⊢; simp only','have fits := (room n (by omega) (Int.le_refl _)).2\n        rw [factorial_above n h] at fits ⊢; simp only'),
('''        have some := Int.natAbs_pos.mpr (factorial_some (n - 1))
        have most := Nat.le_mul_of_pos_right n.natAbs some
        have most' := Nat.le_mul_of_pos_left (whole (factorial (ofWhole (n - 1)))).natAbs (show 0 < n.natAbs by omega)
''',''),
('(room.less (by rw [Int.natAbs_mul]; omega))','(room (n - 1) (by omega) (by omega)).1'),
('(room.less (by rw [Int.natAbs_mul]; exact most\'))','(fun k least most => room k least (by omega))'),
('times same room (','times same fits ('),
('on a machine, where that has room.','on a machine, where that has room for the ints on the way.'),
])
t=open('factorial.lean').read()
a=t.index('theorem Fitting.less'); b=t.index('/-- A call of a function that only runs'); t=t[:a].rstrip()+'\n\n'+t[b:]
a=t.index('theorem factorial_some'); b=t.index('/-- The factorial the compiler takes'); t=t[:a]+t[b:]
open('factorial.lean','w').write(t)
edit('wasm/factorial.lean',[
('''for every int whose factorial is one the
    machine has room for: below 2 ^ 2 ^ 30.''','''for every int where the
    machine has room for the numbers up to it and their factorials: each a word's, or below 2 ^ 2 ^ 30 and among those it keeps.'''),
('(n : Int) (room : (whole (factorial (ofWhole n))).natAbs.log2 < leastUnsaidBits)','(n : Int) {kept : List Int} (room : Climbs (Fits kept) n)'),
('serves : heap.Serves m module.places','serves : heap.Serves m module.places (.machine kept)'),
('exported.within) ⟨rfl, nofun⟩ before n fun _ => room','exported.within (.machine kept)) ⟨rfl, nofun⟩ before n fun k least most => ⟨fun | _, rfl => (room k least most).1, fun | _, rfl => (room k least most).2⟩'),
])
edit('wasm/accounts.lean',[
('exported.within','(exported.within (.machine kept))'),
('heap.Serves m module.places','heap.Serves m module.places (.machine kept)'),
('(amount : Int) (there','(amount : Int) {kept : List Int} (there'),
('(amount : Int) (installed','(amount : Int) {kept : List Int} (installed'),
('(room : (balance + amount).natAbs.log2 < leastUnsaidBits)','(low : (balance + amount).natAbs.log2 < leastUnsaidBits) (room : (inWord (balance + amount) || kept.contains (balance + amount)) = true)'),
('deposit_runs amount there has room','deposit_runs amount there has low room'),
])
edit('wasm/terms.lean',[
('heap.Serves m module.places','heap.Serves m module.places (.machine kept)'),
('exported.within','(exported.within (.machine kept))'),
('(room := .machine)','(room := .machine kept)'),
])
