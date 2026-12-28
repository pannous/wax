/- The blocks of the counts and of the ints, as they are written, are those the world's numbers ask for. -/
import recursor_belongs
import bound_shortcuts
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World} {objects : List Object} {value : Value}

/-- A block of one type in the level of the types, over none. -/
def alone (cases : List Term) : WrittenBlock := ⟨0, [⟨.sort (.successor .zero), cases⟩]⟩
/-- The counts as they are written: zero, and what is next to a count. -/
def countsWritten : WrittenBlock := alone [.pi (.sort (.successor .zero)) (.bound 0), .pi (.sort (.successor .zero)) (.pi (.bound 0) (.bound 1))]
/-- The ints as they are written: a count, and the negative of what is next to a count. -/
def intsWritten (count : Term) : WrittenBlock := alone (List.replicate 2 (.pi (.sort (.successor .zero)) (.pi count (.bound 1))))

/-- A block of one type with two cases that the world holds: its ids, and what the counts of its fields are. -/
theorem World.Holds.two {one two : Term} (counted : world.Counted) (h : world.Holds [] (alone [one, two]) objects value) : ∃ number first second plain,
    let block : Block := ⟨[], 0, [⟨number, 0, [⟨first, ((alone [one, two]).given one [.constant number []]).spans, (alone [one, two]).given one [.constant number []]⟩, ⟨second, ((alone [one, two]).given two [.constant number []]).spans, (alone [one, two]).given two [.constant number []]⟩]⟩], plain⟩
    Blocks objects block value ∧ BlockTypes objects block [] value ∧ (world.declared 0 = none → number ≠ 0) ∧ world.block number = some block := by
  obtain ⟨ids, indices, found, plain, blocks, types, known, headed⟩ := h
  have known := known _ (List.mem_cons_self)
  obtain ⟨kind, header⟩ := headed 0 _ rfl
  obtain ⟨-, ⟨declared, is, -, counts⟩, cases_⟩ := counted _ _ known _ List.mem_cons_self rfl
  have indices_is : indices.getD 0 0 = 0 := by
    have same := header.symm.trans is
    cases same
    have := counts.1
    simpa [WrittenBlock.family, WrittenBlock.block, alone, Term.spans] using this.symm
  have first := cases_ _ (List.mem_cons_self)
  have second := cases_ _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨_, -, first_type, first, -⟩ := first
  obtain ⟨_, -, second_type, second, -⟩ := second
  rw [first_type] at first; rw [second_type] at second
  have constants_is : (alone [one, two]).constants [] ids = [.constant (ids.getD 0 0) []] := rfl
  have first : _ = fieldsFound found 0 0 := first.trans (Nat.zero_add _)
  have second : _ = fieldsFound found 0 1 := second.trans (Nat.zero_add _)
  refine ⟨ids.getD 0 0, ids.getD 1 0, ids.getD 2 0, plain, ?_⟩
  have same : (alone [one, two]).block [] ids indices found plain = ⟨[], 0, [⟨ids.getD 0 0, 0, [⟨ids.getD 1 0, ((alone [one, two]).given one [.constant (ids.getD 0 0) []]).spans, (alone [one, two]).given one [.constant (ids.getD 0 0) []]⟩, ⟨ids.getD 2 0, ((alone [one, two]).given two [.constant (ids.getD 0 0) []]).spans, (alone [one, two]).given two [.constant (ids.getD 0 0) []]⟩]⟩], plain⟩ := by
    rw [← constants_is]
    show Block.mk _ _ _ _ = _
    rw [List.getD_eq_getElem?_getD] at indices_is
    simp only [alone] at first second ⊢
    simp [WrittenBlock.family, WrittenBlock.first, first, second, indices_is]
  rw [same] at blocks known types
  exact ⟨blocks, types, fun unnamed zero => (nomatch is.symm.trans ((congrArg world.declared zero).trans unnamed)), known⟩

theorem World.Holds.counting (counted : world.Counted) (h : world.Holds [] countsWritten objects value) : ∃ number zero successor plain,
    let block : Block := ⟨[], 0, [⟨number, 0, [⟨zero, 0, .constant number []⟩, ⟨successor, 1, .pi (.constant number []) (.constant number [])⟩]⟩], plain⟩
    Blocks objects block value ∧ BlockTypes objects block [] value ∧ (world.declared 0 = none → number ≠ 0) ∧
    ∀ {yes no : Term}, world.truths = some (yes, no) → (Counting.mk (.constant number []) (.constant zero []) (.constant successor []) yes no).Of world := by
  obtain ⟨number, zero, successor, plain, blocks, types, real, known⟩ := h.two counted
  exact ⟨number, zero, successor, plain, blocks, types, real, fun truths => ⟨number, zero, successor, plain, rfl, rfl, rfl, truths, known⟩⟩
rests_on World.Holds.counting
theorem World.Holds.signed (counted : world.Counted) {counting : Counting} (closed : counting.number.loose = 0) (now : world.counting = some counting) (h : world.Holds [] (intsWritten counting.number) objects value) : ∃ int one two plain,
    let block : Block := ⟨[], 0, [⟨int, 0, [⟨one, 1, .pi counting.number (.constant int [])⟩, ⟨two, 1, .pi counting.number (.constant int [])⟩]⟩], plain⟩
    Blocks objects block value ∧ BlockTypes objects block [] value ∧ (world.declared 0 = none → int ≠ 0) ∧ world.Signed (.constant one []) (.constant two []) := by
  obtain ⟨int, one, two, plain, blocks, types, real, known⟩ := h.two counted
  have given : (alone [.pi (.sort (.successor .zero)) (.pi counting.number (.bound 1)), .pi (.sort (.successor .zero)) (.pi counting.number (.bound 1))]).given (.pi (.sort (.successor .zero)) (.pi counting.number (.bound 1))) [.constant int []] = .pi counting.number (.constant int []) :=
    congrArg (Term.pi · (.constant int [])) (Term.placed_none (by omega))
  rw [given] at blocks types known
  exact ⟨int, one, two, plain, blocks, types, real, counting, int, one, two, plain, now, rfl, rfl, known⟩
rests_on World.Holds.signed
end Language.Kernel
