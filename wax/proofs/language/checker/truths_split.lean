/- What passes for the word that takes a truth apart is the recursor of a type of just these two cases. -/
import literals_told
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
variable {world : World} {r : Roll}

/-- What passes for taking a truth apart is the recursor of a type of these two cases. -/
theorem splits_truths_told (depth : Nat) {split truth : Int} {levels : List Level} {s t f : Value} {block : Block} {family : Family} {one two : Case} (state : State) (h : Enrolled world r state.objects) (hs : Held (r.seen state.objects) (.constant split levels) s) (told : Blocks (r.seen state.objects) block f)
    (alone : block.families = [family]) (cases_ : family.cases = [one, two]) (own : family.id = truth) (real : truth ≠ 0) (ht : Held (r.seen state.objects) (.constant truth []) t) :
    Calls (checking depth) (key% "splits_truths (Environment, Term, InductiveFacts, Term) -> bool") [.object r.record, s, f, t] state
      (Right fun value after => ∃ more, after = { state with objects := state.objects ++ more } ∧ ∃ yes, value = .truth yes ∧ (yes = true → world.Chooses (.constant one.id []) (.constant two.id []) split)) := by
  have old : Old r.own state.objects := fun _ is => let ⟨p, among⟩ := Roll.own_is.mp is; h.inside p _ among
  obtain ⟨locals, globals, objects, output⟩ := state
  refine Calls.right (function := function% "splits_truths (Environment, Term, InductiveFacts, Term) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward declaration_of_is depth _ (by exact Shows.rolled) (by exact h.tells) hs
  rintro _ _ ⟨rfl, declared, known, says⟩
  obtain ⟨names, type, kind⟩ := declared
  obtain ⟨address, name, ls, x, k, rfl, there, -, -, kinded⟩ := says
  have there := hide_sees there nofun
  cases kinded with
  | recursor recurs =>
    obtain ⟨at_, of_, cs, fs, rules, p, m, n, rfl, facts_there, -, ⟨items, cases_there, named⟩, fields_there, -, shared⟩ := recurs
    obtain ⟨terms, ids_are, long, each⟩ := named.terms
    straight [part_is there, part_is (hide_sees facts_there nofun), List.lookup]
    onward block_case_told (place := 0) (at_case := 0) (state := State.mk _ _ _ _) (by exact old) (by exact told) (by rw [alone]; rfl) own (by rw [cases_]; rfl) (fun _ no => absurd no (by omega)) real (by exact ht)
    rintro x _ ⟨more1, rfl, hx⟩
    straight []
    have sees1 : Sees (hide r.own objects) (hide r.own (objects ++ more1)) := hide_grows old more1
    onward block_case_told (place := 0) (at_case := 1) (state := State.mk _ _ _ _) (by exact old.longer more1) (by exact told.seen sees1) (by rw [alone]; rfl) own (by rw [cases_]; rfl) (fun _ no => absurd no (by omega)) real (by exact ht.seen sees1)
    rintro y _ ⟨more2, rfl, hy⟩
    straight []
    have raw : ∀ {address : Nat} {object : Object}, (hide r.own objects)[address]? = some object → object ≠ .hidden → (objects ++ more1 ++ more2 ++ [Object.list [x, y]])[address]? = some object := fun there shown => kept _ (kept _ (kept _ (hide_sees there shown)))
    have lefts : AllHeld (objects ++ more1 ++ more2 ++ [Object.list [x, y]]) terms (.object cs) := ⟨cs, items, rfl, raw cases_there nofun, long, fun place term is => let ⟨item, item_is, held⟩ := each place term is; ⟨item, item_is, held.seen fun there shown => raw there shown⟩⟩
    have hx := (hx.seen hide_sees).later more2 |>.later [Object.list [x, y]]
    have hy := (hy.seen hide_sees).later [Object.list [x, y]]
    have rights : AllHeld (objects ++ more1 ++ more2 ++ [Object.list [x, y]]) [.constant one.id [], .constant two.id []] (.object (objects.length + more1.length + more2.length)) := AllHeld.two (by rw [← List.length_append, ← List.length_append]; exact List.getElem?_concat_length) hx hy
    have compares := fun locals => (pairwise_same (State.mk locals globals _ output) (by exact lefts) (by exact rights)).then (post' := Right fun value after => ∃ more, after = State.mk locals globals (objects ++ more1 ++ more2 ++ [Object.list [x, y]] ++ more) output ∧ ∃ yes, value = .truth yes ∧ (yes = true → terms = [.constant one.id [], .constant two.id []]))
      (by rintro _ _ ⟨_, more, rfl, rfl, yes, rfl, same, -⟩; exact ⟨more, rfl, yes, rfl, same⟩)
    onward (compares _).followed
    rintro _ _ ⟨more3, rfl, alike, rfl, alike_is⟩
    cases alike
    · straight []
      exact ⟨_, by simp only [List.append_assoc]; rfl⟩
    straight [part_is (kept more3 (raw facts_there nofun)), List.lookup]
    onward counts_same (other := [0, 0]) (State.mk _ _ _ _) (by exact kept _ (kept more3 (raw fields_there nofun))) (by
      rw [show objects.length + more1.length + more2.length + 1 + more3.length = (objects ++ more1 ++ more2 ++ [Object.list [x, y]] ++ more3).length by simp; omega]
      exact List.getElem?_concat_length)
    rintro _ _ ⟨rfl, fields_same, rfl, fields_are⟩
    cases fields_same
    · straight []
      exact ⟨_, by simp only [List.append_assoc]; rfl⟩
    straight [part_is (kept _ (kept more3 (raw facts_there nofun))), List.lookup, ↓(added _ _).calls, ↓(same_ints _ _).calls]
    refine ⟨fun sum => ⟨⟨_, by simp only [List.append_assoc]; rfl⟩, fun plain => ?_⟩, fun _ => ⟨_, by simp only [List.append_assoc]; rfl⟩⟩
    have alike_is := alike_is rfl
    refine ⟨one.id, two.id, names, type, _, rfl, rfl, known, ?_, ?_, ?_, ?_⟩
    · rw [← ids_are, alike_is]; rfl
    · exact fields_are rfl
    · omega
    · omega
  | _ => straight [part_is there] <;> exact ⟨[], by simp⟩
rests_on splits_truths_told
end Language.Kernel
