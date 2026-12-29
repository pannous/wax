/- The program's functions that take a number's last decimal digit and the number without it, `rem` and `tens_of` of wax/types: on an int of a machine's
   word every row of theirs is one instruction, so they leave the store as it was. -/
import joining
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false
variable {functions : Array funcinst} {heap : Heap functions} {m : moduleinst}

/-- A row on small ints whose result is small is the machine's instruction: the store stays. -/
theorem row_still {s : Memory} {locals : Locals} {stack : List val} (row : Row) (inside : Language.Forms.inside row.name [.int a, .int b] = true) (divisor : row.divides = true → b ≠ 0) (fits : ∀ n, row.gives a b = .int n → Small n)
    (ready : heap.ready s) (one : heap.holds s u a) (two : heap.holds s v b) (size : l.toNat < locals.size ∧ r.toNat < locals.size ∧ o.toNat < locals.size) (apart : l ≠ r ∧ l ≠ o ∧ r ≠ o)
    (h : Within d (s.tostore, ⟨locals, m⟩) (pushed (int64 v :: int64 u :: stack)) (row_code row l r o slow ++ rest) after outcome) :
    ∃ value fast, row.right heap a b s value ∧
      Within d (s.tostore, ⟨((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))).set! o.toNat (some fast), m⟩) (pushed (value :: stack)) rest after outcome := by
  have asked : row.asked a b := ⟨divisor, fun n is => by
    have := fits n is; unfold Small at this
    have low : n.natAbs < 2 ^ 63 := by omega
    by_cases none : n.natAbs = 0
    · rw [none]; decide
    · exact Nat.lt_trans ((Nat.log2_lt none).mpr low) (by decide)⟩
  obtain ⟨fast, test, good, passes, runs⟩ := row_exact (stack := stack) row asked ready one two size apart
  have quiet := passes inside
  subst quiet
  rw [row_code, List.append_assoc] at h
  have sizes : o.toNat < ((locals.set! r.toNat (some (int64 v))).set! l.toNat (some (int64 u))).size := by simp only [size_set]; exact size.2.2
  obtain ⟨_, _, _, body, leaves, h⟩ := choice_ends (straight_ends runs h)
  have body := straight_ends (code := [.LOCAL_GET o]) (rest := []) (stack := []) (stack' := [fast]) (by rw [straight_get (at_same sizes)]; rfl) (by simpa using body)
  obtain ⟨rfl, rfl⟩ := ends_done body
  cases leaves
  exact ⟨fast, fast, good rfl, one_more (v := fast) h⟩

/-- A call of the function at this place with these values, the last first, gives a good one and leaves the store as it was. -/
def Passes (m : moduleinst) (s : store) (x : funcidx) (arguments : List val) (good : val → Prop) : Prop := ∃ address callee takes gives,
  m.FUNCS[x.toNat]? = some address ∧ s.FUNCS[address]? = some callee ∧ expanddt callee.TYPE = some (.FUNC takes gives) ∧ arguments.length = takes.length ∧
  ∀ {d own under type rest after outcome}, Within d (s, own) (under ++ pushed arguments ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome → ∃ v, good v ∧ Within d (s, own) (under ++ pushed [v]) rest after outcome
/-- How the body of such a function ends: with its value, or in the call of another one. -/
def EndsWell (m : moduleinst) (s : store) (good : val → Prop) (after : state) (outcome : Outcome) : Prop := after.1 = s ∧
  ((∃ v, good v ∧ outcome = .values (pushed [v])) ∨ ∃ x arguments address type, Passes m s x arguments good ∧ m.FUNCS[x.toNat]? = some address ∧ outcome = .tail type (pushed arguments ++ [.REF_FUNC_ADDR address]))

theorem Passes.call {s : store} {stack : List val} (passes : Passes m s x arguments good) (h : Within d (s, ⟨locals, m⟩) (pushed (arguments ++ stack)) (.CALL x :: rest) after outcome) :
    ∃ v, good v ∧ Within d (s, ⟨locals, m⟩) (pushed (v :: stack)) rest after outcome := by
  obtain ⟨address, _, _, _, at_address, _, _, _, does⟩ := passes
  obtain ⟨_, h⟩ := call_reference at_address h
  rw [pushed_append] at h
  obtain ⟨v, good, h⟩ := does h
  exact ⟨v, good, by rw [show v :: stack = [v] ++ stack from rfl, pushed_append]; exact h⟩
theorem Passes.last {s : store} (passes : Passes m s x arguments good) (h : Within d (s, ⟨locals, m⟩) (pushed arguments) (.RETURN_CALL x :: rest) after outcome) : EndsWell m s good after outcome := by
  obtain ⟨address, _, _, _, at_address, _⟩ := id passes
  obtain ⟨rfl, type, rfl⟩ := return_call_ends at_address h
  exact ⟨rfl, .inr ⟨x, arguments, address, type, passes, at_address, rfl⟩⟩
/-- A function is known by its body. -/
theorem passes_from {s : store} {arguments : List val} (coded : Coded s.FUNCS m x arguments.length 1 extra code)
    (body : ∀ {d after outcome} (more : List (Option val)), more.length = extra → Within d (s, ⟨(arguments.reverse.map some ++ more).toArray, m⟩) [] code after outcome → EndsWell m s good after outcome) : Passes m s x arguments good := by
  obtain ⟨address, callee, takes, gives, place, declared, at_address, found, home, typed, size, one, code_known, more⟩ := coded
  refine ⟨address, callee, takes, gives, at_address, found, typed, size.symm, fun {d own under type rest after outcome} h => ?_⟩
  obtain ⟨lower, between, last, less, ends, _, valued, called⟩ := reference_ends (arguments := arguments.reverse) found typed code_known (by simp [size]) h
  rw [home] at ends
  obtain ⟨same, ⟨v, is, rfl⟩ | ⟨x', given, address', type', passes, at_address', rfl⟩⟩ := body _ (by simp [more]) ends
  · exact ⟨v, is, by simpa [same] using (valued [v] one.symm (.inl rfl)).higher (Nat.le_of_lt less)⟩
  · obtain ⟨address, callee', takes', gives', at_address, found', typed', size', does⟩ := passes
    cases at_address.symm.trans at_address'
    have h := called type' [] given _ callee' takes' gives' rfl (by rw [same]; exact found') typed' size'
    rw [same] at h
    obtain ⟨v, is, h⟩ := does h
    exact ⟨v, is, h.higher (Nat.le_of_lt less)⟩
/-- A body that ends in a choice ends as the side taken does. -/
theorem choice_well {s : store} {c : u32} (h : Within d (s, ⟨locals, m⟩) (pushed [number (.I32 c)]) [.IF (._RESULT (some type)) yes no] after outcome)
    (side : ∀ {after outcome}, Within d (s, ⟨locals, m⟩) [] (if c = 0 then no else yes) after outcome → EndsWell m s good after outcome) : EndsWell m s good after outcome := by
  obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends (stack := []) h
  obtain ⟨same, ⟨v, is, rfl⟩ | ⟨x, arguments, address, type', passes, at_address, rfl⟩⟩ := side body
  · cases leaves
    obtain ⟨rfl, rfl⟩ := ends_done (values_within pushed_values h)
    exact ⟨same, .inl ⟨v, is, rfl⟩⟩
  · cases leaves
    have h := values_within (given := pushed arguments ++ [.REF_FUNC_ADDR address]) (rest := [.RETURN_CALL_REF type']) (stack := []) (values_append pushed_values (values_cons (by simp [instr_is_val]) values_nil)) (by simpa [pushed, vals_to_instrs] using h)
    obtain ⟨rfl, rfl⟩ := ends_tail h
    exact ⟨same, .inr ⟨x, arguments, address, type', passes, at_address, by simp⟩⟩
theorem choice_not {s : store} {stack : List val} (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 0) :: stack)) (.IF (._RESULT type) yes no :: rest) after outcome) :
    ∃ between inside given, Within d (s, ⟨locals, m⟩) [] no between inside ∧ LeavesLabel type.toList.length [] inside given ∧ Within d between (pushed stack) (given ++ rest) after outcome := choice_ends h
theorem choice_no {s : store} (h : Within d (s, ⟨locals, m⟩) (pushed [number (.I32 0)]) [.IF (._RESULT (some type)) yes no] after outcome)
    (side : ∀ {after outcome}, Within d (s, ⟨locals, m⟩) [] no after outcome → EndsWell m s good after outcome) : EndsWell m s good after outcome := choice_well h side
theorem choice_yes {s : store} (h : Within d (s, ⟨locals, m⟩) (pushed [number (.I32 1)]) [.IF (._RESULT (some type)) yes no] after outcome)
    (side : ∀ {after outcome}, Within d (s, ⟨locals, m⟩) [] yes after outcome → EndsWell m s good after outcome) : EndsWell m s good after outcome := choice_well h side

/-- The code of a division: refused where the divisor is 0. -/
def divided_code (refuse : List instr) (code : List instr) : List instr :=
  [.LOCAL_GET 1, .CONST (.I64 0), .RELOP (.inn .I64) (.int .EQ)] ++ .IF (._RESULT (some (.numtype (.inn .I64)))) refuse code :: []
def remainder_code (refuse : List instr) (slow : funcidx) : List instr := divided_code refuse ([.LOCAL_GET 0, .LOCAL_GET 1] ++ row_code .remainder 2 3 4 slow)
def euclidean_code (slow slow' : funcidx) : List instr := [.LOCAL_GET 0, .CONST (.I64 0)] ++ (row_code .not_below 5 6 7 slow ++ [.IF (._RESULT (some (.numtype (.inn .I64)))) [.LOCAL_GET 2]
  ([.LOCAL_GET 1, .CONST (.I64 0)] ++ (row_code .above 5 6 7 slow' ++ [.IF (._RESULT (some (.numtype (.inn .I64)))) [.LOCAL_GET 3] [.LOCAL_GET 4]]))])
def quotient_code (refuse : List instr) (slow : Row → funcidx) (euclidean : funcidx) : List instr :=
  divided_code refuse ([.LOCAL_GET 0, .LOCAL_GET 1] ++ (row_code .quotient 2 3 4 (slow .quotient) ++ ([.LOCAL_TEE 5, .DROP, .LOCAL_GET 0, .LOCAL_GET 1] ++ (row_code .remainder 2 3 4 (slow .remainder) ++
    ([.LOCAL_GET 1, .LOCAL_GET 5, .LOCAL_GET 5, .CONST (.I64 1)] ++ (row_code .difference 2 3 4 (slow .difference) ++ ([.LOCAL_GET 5, .CONST (.I64 1)] ++ (row_code .sum 2 3 4 (slow .sum) ++ [.RETURN_CALL euclidean])))))))) ++ [.UNREACHABLE]
def tens_code (slow rem quotient : funcidx) : List instr := [.LOCAL_GET 0, .LOCAL_GET 0, .CONST (.I64 10), .CALL rem] ++ (row_code .difference 1 2 3 slow ++ [.CONST (.I64 10), .RETURN_CALL quotient])
/-- The functions at these places give a number's last digit and the number without it. -/
def Tens (functions : Array funcinst) (m : moduleinst) (slow : Row → funcidx) (rem tens : funcidx) : Prop := ∃ refuse refuse' remainder quotient euclidean,
  Coded functions m rem 2 1 0 [.LOCAL_GET 0, .LOCAL_GET 1, .RETURN_CALL remainder] ∧ Coded functions m remainder 2 1 3 (remainder_code refuse (slow .remainder)) ∧
  Coded functions m tens 1 1 3 (tens_code (slow .difference) rem quotient) ∧ Coded functions m quotient 2 1 4 (quotient_code refuse' slow euclidean) ∧ Coded functions m euclidean 5 1 3 (euclidean_code (slow .not_below) (slow .above))

theorem in_words (h : Small n) : Language.Forms.inWord n = true := by simpa [Language.Forms.inWord, Small] using h
/-- A small number's word holds it. -/
theorem holds_small {s : Memory} (ready : heap.ready s) (word : u64) (is : word.toBitVec.toInt = n := by rfl) (low : Small n := by unfold Small; decide) : heap.holds s word n := (heap.small ready (by rw [is]; exact low)).mpr is

theorem divided_ends {s : Memory} (ready : heap.ready s) (two : heap.holds s v b) (some_ : b ≠ 0) (at_ : locals[1]? = some (some (int64 v)))
    (h : Within d (s.tostore, ⟨locals, m⟩) [] (divided_code refuse code ++ rest) after outcome) : Within d (s.tostore, ⟨locals, m⟩) (pushed [number (.I32 0)]) (.IF (._RESULT (some (.numtype (.inn .I64)))) refuse code :: rest) after outcome := by
  have zero : relopTyped (.inn .I64) (.int .EQ) (.I64 v) (.I64 0) = 0 := by
    have : v ≠ 0 := fun is => some_ ((heap.zero ready two).mp (by rw [is]; rfl))
    show boolToU32 (v == 0) = 0
    simp [boolToU32, this]
  exact looks_ends (code := [.LOCAL_GET 1, .CONST (.I64 0), .RELOP (.inn .I64) (.int .EQ)]) (locals := locals) (stack := []) (locals' := locals) (stack' := [number (.I32 0)]) (by simp [looks, straight, at_, zero]) (by simpa [divided_code] using h)

theorem tenth_low (low : Small a) : -2 ^ 61 ≤ a.tdiv 10 ∧ a.tdiv 10 < 2 ^ 61 := by
  have : (a.tdiv 10).natAbs = a.natAbs / 10 := Int.natAbs_tdiv a 10
  unfold Small at low; omega
section
variable {slow : Row → funcidx} {s : Memory}
theorem remainder_passes (ready : heap.ready s) (coded : Coded s.FUNCS m x 2 1 3 (remainder_code refuse slow')) (one : heap.holds s u a) (two : heap.holds s v b) (low : Small a) (low' : Small b) (some_ : b ≠ 0) :
    Passes m s x [int64 v, int64 u] (heap.whole (a.tmod b) s) := by
  refine passes_from coded fun more three h => ?_
  match more, three with
  | [e1, e2, e3], _ =>
  have h := divided_ends (rest := []) ready two some_ rfl h
  refine choice_no h fun h => ?_
  have h := looks_ends (code := [.LOCAL_GET 0, .LOCAL_GET 1]) (stack := []) (locals' := #[some (int64 u), some (int64 v), e1, e2, e3]) (stack' := [int64 v, int64 u]) (by looking []) h
  rw [← List.append_nil (row_code _ _ _ _ _)] at h
  obtain ⟨_, _, ⟨word, rfl, is⟩, h⟩ := row_still .remainder (by simp [Row.name, Language.Forms.inside, in_words low, in_words low']) (fun _ => some_)
    (fun n is => by cases is; have := Int.natAbs_tmod a b; have := Nat.mod_le a.natAbs b.natAbs; have := Nat.mod_lt a.natAbs (y := b.natAbs) (by omega); unfold Small at *; omega) ready one two (by simp) (by decide) h
  obtain ⟨rfl, rfl⟩ := ends_done h
  exact ⟨rfl, .inl ⟨_, ⟨word, rfl, is⟩, rfl⟩⟩

theorem euclidean_passes (ready : heap.ready s) (coded : Coded s.FUNCS m x 5 1 3 (euclidean_code one' two')) (one : heap.holds s u 0) :
    Passes m s x [p, q, k, w, int64 u] (· = k) := by
  refine passes_from coded fun more three h => ?_
  match more, three with
  | [e1, e2, e3], _ =>
  have h := looks_ends (code := [.LOCAL_GET 0, .CONST (.I64 0)]) (stack := []) (locals' := #[some (int64 u), some w, some k, some q, some p, e1, e2, e3]) (stack' := [int64 0, int64 u]) (by looking []) h
  obtain ⟨_, fast, right, h⟩ := row_still .not_below (by decide) nofun nofun ready one (holds_small (n := 0) ready 0) (by simp) (by decide) h
  have right : _ = number (.I32 1) := right
  subst right
  refine choice_yes h fun h => ?_
  have h := looks_ends (code := [.LOCAL_GET 2]) (rest := []) (stack := []) (locals' := #[some (int64 u), some w, some k, some q, some p, some (int64 u), some (int64 0), some fast]) (stack' := [k]) (by looking []) h
  obtain ⟨rfl, rfl⟩ := ends_done h
  exact ⟨rfl, .inl ⟨_, rfl, rfl⟩⟩

/-- A multiple of ten divided by ten. -/
theorem quotient_passes (ready : heap.ready s) (coded : Coded s.FUNCS m x 2 1 4 (quotient_code refuse slow euclidean)) (rest_ : Coded s.FUNCS m euclidean 5 1 3 (euclidean_code one' two')) (one : heap.holds s u a) (low : Small a) (whole : a.tmod 10 = 0) :
    Passes m s x [int64 10, int64 u] (heap.whole (a.tdiv 10) s) := by
  have ten : heap.holds s 10 10 := holds_small ready 10
  have unit : heap.holds s 1 1 := holds_small ready 1
  have less := tenth_low low
  have quotient_low : Small (a.tdiv 10) := by unfold Small; omega
  refine passes_from coded fun more four h => ?_
  match more, four with
  | [e1, e2, e3, e4], _ =>
  have h := divided_ends (rest := [.UNREACHABLE]) ready ten (by decide) rfl h
  obtain ⟨_, _, _, h, leaves, after_⟩ := choice_not (stack := []) h
  have h := looks_ends (code := [.LOCAL_GET 0, .LOCAL_GET 1]) (stack := []) (locals' := #[some (int64 u), some (int64 10), e1, e2, e3, e4]) (stack' := [int64 10, int64 u]) (by looking []) h
  obtain ⟨_, f1, ⟨q, rfl, q_is⟩, h⟩ := row_still .quotient (by simp [Row.name, Language.Forms.inside, in_words low, in_words quotient_low]; decide) (fun _ => by decide) (fun n is => by cases is; exact quotient_low) ready one ten (by simp) (by decide) h
  have h := looks_ends (code := [.LOCAL_TEE 5, .DROP, .LOCAL_GET 0, .LOCAL_GET 1]) (stack := [int64 q]) (locals' := #[some (int64 u), some (int64 10), some (int64 u), some (int64 10), some f1, some (int64 q)]) (stack' := [int64 10, int64 u]) (by looking []) h
  obtain ⟨_, f2, ⟨r, rfl, r_is⟩, h⟩ := row_still .remainder (by simp [Row.name, Language.Forms.inside, in_words low]; decide) (fun _ => by decide) (fun n is => by cases is; rw [whole]; unfold Small; decide) ready one ten (by simp) (by decide) h
  rw [whole] at r_is
  have h := looks_ends (code := [.LOCAL_GET 1, .LOCAL_GET 5, .LOCAL_GET 5, .CONST (.I64 1)]) (stack := [int64 r]) (locals' := #[some (int64 u), some (int64 10), some (int64 u), some (int64 10), some f2, some (int64 q)]) (stack' := [int64 1, int64 q, int64 q, int64 10, int64 r]) (by looking []) h
  obtain ⟨_, f3, ⟨w, rfl, _⟩, h⟩ := row_still .difference (by simp [Row.name, Language.Forms.inside, Language.Forms.inWord]; omega) nofun (fun n is => by cases is; unfold Small; omega) ready q_is unit (by simp) (by decide) h
  have h := looks_ends (code := [.LOCAL_GET 5, .CONST (.I64 1)]) (stack := [int64 w, int64 q, int64 10, int64 r]) (locals' := #[some (int64 u), some (int64 10), some (int64 q), some (int64 1), some f3, some (int64 q)]) (stack' := [int64 1, int64 q, int64 w, int64 q, int64 10, int64 r]) (by looking []) h
  obtain ⟨_, f4, ⟨w', rfl, _⟩, h⟩ := row_still .sum (by simp [Row.name, Language.Forms.inside, Language.Forms.inWord]; omega) nofun (fun n is => by cases is; unfold Small; omega) ready q_is unit (by simp) (by decide) h
  have last := ((euclidean_passes (m := m) (p := int64 w') (q := int64 w) (k := int64 q) (w := int64 10) ready rest_ r_is).last h)
  obtain ⟨same, ⟨v, is, rfl⟩ | ⟨y, given, address, type, passes, at_address, rfl⟩⟩ := last
  · obtain ⟨_, _, _, _, at_, _⟩ := euclidean_passes (m := m) (p := int64 w') (q := int64 w) (k := int64 q) (w := int64 10) ready rest_ r_is
    obtain ⟨_, _, no⟩ := return_call_ends at_ h
    cases no
  · cases leaves
    have after_ := values_within (given := pushed given ++ [.REF_FUNC_ADDR address]) (rest := .RETURN_CALL_REF type :: [.UNREACHABLE]) (stack := []) (values_append pushed_values (values_cons (by simp [instr_is_val]) values_nil)) (by simpa [pushed, vals_to_instrs] using after_)
    obtain ⟨rfl, rfl⟩ := ends_tail after_
    exact ⟨same, .inr ⟨y, given, address, type, by
      obtain ⟨a, b, c, e, h1, h2, h3, h4, does⟩ := passes
      exact ⟨a, b, c, e, h1, h2, h3, h4, fun h => by obtain ⟨v, rfl, h⟩ := does h; exact ⟨_, ⟨q, rfl, q_is⟩, h⟩⟩, at_address, by simp⟩⟩

theorem rem_passes (ready : heap.ready s) (tens : Tens s.FUNCS m slow rem tens_) (one : heap.holds s u a) (low : Small a) : Passes m s rem [int64 10, int64 u] (heap.whole (a.tmod 10) s) := by
  obtain ⟨_, _, _, _, _, coded, remainder, _⟩ := tens
  refine passes_from coded fun more none h => ?_
  cases List.length_eq_zero_iff.mp none
  have h := looks_ends (code := [.LOCAL_GET 0, .LOCAL_GET 1]) (stack := []) (locals' := #[some (int64 u), some (int64 10)]) (stack' := [int64 10, int64 u]) (by looking []) h
  exact (remainder_passes ready remainder one (holds_small ready 10) low (by unfold Small; decide) (by decide)).last h
/-- A small number without its last digit. -/
theorem tens_passes (ready : heap.ready s) (tens : Tens s.FUNCS m slow rem x) (one : heap.holds s u a) (low : Small a) : Passes m s x [int64 u] (heap.whole (a.tdiv 10) s) := by
  have last := rem_passes ready tens one low
  obtain ⟨_, _, _, _, _, _, _, coded, quotient, euclidean⟩ := tens
  refine passes_from coded fun more three h => ?_
  match more, three with
  | [e1, e2, e3], _ =>
  have h := looks_ends (code := [.LOCAL_GET 0, .LOCAL_GET 0, .CONST (.I64 10)]) (stack := []) (locals' := #[some (int64 u), e1, e2, e3]) (stack' := [int64 10, int64 u, int64 u]) (by looking []) h
  obtain ⟨_, ⟨r, rfl, r_is⟩, h⟩ := last.call (stack := [int64 u]) h
  have low' : Small (a.tmod 10) ∧ Small (a - a.tmod 10) := by have : (a.tmod 10).natAbs = a.natAbs % 10 := Int.natAbs_tmod a 10; have := Int.mul_tdiv_add_tmod a 10; have := tenth_low low; unfold Small at *; omega
  obtain ⟨_, fast, ⟨w, rfl, is⟩, h⟩ := row_still .difference (by simp [Row.name, Language.Forms.inside, in_words low, in_words low'.1, in_words low'.2]) nofun (fun n is => by cases is; exact low'.2) ready one r_is (by simp) (by decide) h
  have h := looks_ends (code := [.CONST (.I64 10)]) (stack := [int64 w]) (locals' := #[some (int64 u), some (int64 u), some (int64 r), some fast]) (stack' := [int64 10, int64 w]) (by looking []) h
  have whole := Int.mul_tdiv_add_tmod a 10
  have same : a - a.tmod 10 = 10 * a.tdiv 10 := by omega
  rw [same] at is low'
  exact Int.mul_tdiv_cancel_left (a.tdiv 10) (show (10 : Int) ≠ 0 by decide) ▸ (quotient_passes ready quotient euclidean is low'.2 (Int.mul_tmod_right 10 _)).last h
rests_on tens_passes
end
end Language.Wasm
