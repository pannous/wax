/- `text(int)` of wax/types/texts.wax, as the program's module holds it: a small number is spelled as `toString` spells it. -/
import written_digits
namespace Language.Wasm
open _root_.Wasm Language.Words
open Language.Kernel.Runtime (decimals)
variable [Hosted]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {functions : Array funcinst} {heap : Heap functions} {m : moduleinst} {s : Memory}

/-- How the body of such a function ends: with the text, or in the call of another one. -/
def Spelled_well (heap : Heap functions) (m : moduleinst) (s : Memory) (t : String) (after : state) (outcome : Outcome) : Prop :=
  (∃ (s' : Memory) (u : val), after.1 = s'.tostore ∧ heap.Quiet s s' ∧ heap.text s' u t ∧ outcome = .values (pushed [u])) ∨
    ∃ x kind spelling word n address type, after.1 = s.tostore ∧ heap.Tells m x kind spelling ∧ kind n ∧ heap.holds s word n ∧ spelling n = t ∧ m.FUNCS[x.toNat]? = some address ∧
      outcome = .tail type (pushed [int64 word] ++ [.REF_FUNC_ADDR address])

theorem tells_from (coded : Coded functions m x 1 1 extra code)
    (body : ∀ {d after outcome} {s : Memory} {word n} (more : List (Option val)), more.length = extra → kind n → heap.ready s → heap.holds s word n →
      Within d (s.tostore, ⟨(some (int64 word) :: more).toArray, m⟩) [] code after outcome → Spelled_well heap m s (spelling n) after outcome) : heap.Tells m x kind spelling := by
  obtain ⟨address, callee, takes, gives, place, declared, at_address, found, home, typed, size, one, code_known, more⟩ := coded
  refine ⟨address, callee, takes, gives, at_address, found, typed, size, fun {d s own under word n type rest after outcome} low ready held h => ?_⟩
  obtain ⟨lower, between, last, less, ends, _, valued, called⟩ := reference_ends (arguments := [int64 word]) (by rw [heap.functions_kept ready]; exact found) typed code_known (by simp [size]) h
  rw [home] at ends
  rcases body _ (by simp [more]) low ready held ends with ⟨s', u, same, quiet, is, rfl⟩ | ⟨x', kind', spelling', word', n', address', type', same, tells, low', held', is_same, at_address', rfl⟩
  · exact ⟨s', u, quiet, is, by simpa [same] using (valued [u] one.symm (.inl rfl)).higher (Nat.le_of_lt less)⟩
  · obtain ⟨address, callee', takes', gives', at_address, found', typed', size', does⟩ := tells
    cases at_address.symm.trans at_address'
    have h := called type' [] [int64 word'] _ callee' takes' gives' rfl (by rw [same, heap.functions_kept ready]; exact found') typed' size'.symm
    rw [same] at h
    obtain ⟨s', u, quiet, is, h⟩ := does low' ready held' h
    exact ⟨s', u, quiet, is_same ▸ is, h.higher (Nat.le_of_lt less)⟩

/-- The digits of a number that is not above 0. -/
def digits_below (n : Int) : String := Kernel.Runtime.numeral (decimals n.natAbs)
def low_number (n : Int) : Prop := Small n ∧ n ≤ 0

theorem negated_tells {made : Listing} {items place : deftype} {slow : Row → funcidx} {rem tens owned : funcidx} {numerals : globalidx} (spelled : heap.spelling = some made) (items_is : heap.types made.items = some items) (place_is : heap.types made.place = some place)
    (bytes : Bytes m made.items items) (structs : Spelled m made.place place) (tens_ : Tens functions m slow rem tens)
    (finds : ∀ s, heap.ready s → ∃ address kept, m.GLOBALS[numerals.toNat]? = some address ∧ s.GLOBALS[address]? = some kept ∧ heap.text s kept.VALUE "0123456789")
    (coded : Coded functions m x 1 1 16 (negated_code made slow rem tens owned numerals)) : heap.Tells m x low_number digits_below := by
  refine tells_from coded fun {d after outcome s word n} more many ⟨low, below⟩ ready held h => ?_
  match more, many with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
  have is : n = -(n.natAbs : Int) := by omega
  obtain ⟨s', _, u, quiet, text, rfl, rfl⟩ := negated_ends ready spelled items_is place_is bytes structs (by rw [heap.functions_kept ready]; exact tens_) finds (by rw [← is]; exact low) (by rw [← is]; exact held) h
  exact .inl ⟨s', u, rfl, quiet, text, rfl⟩

/-- What `text(int)` compiles to. -/
def told_code (made : Listing) (slow : Row → funcidx) (not_ big negated joined : funcidx) (minus : dataidx) (result : valtype) : List instr :=
  (.LOCAL_GET 0 :: .LOCAL_SET 1 :: (result_test 1 ++ [.TESTOP (.inn .I32) .EQZ])) ++ .CALL not_ :: [.IF (._RESULT (some result)) [.LOCAL_GET 0, .RETURN_CALL big]
    ([.LOCAL_GET 0, .CONST (.I64 0)] ++ (row_code .below 1 2 3 (slow .below) ++ [.IF (._RESULT (some result)) (text_code made minus 1 ++ ([.LOCAL_GET 0] ++ .CALL negated :: [.CALL joined]))
      ([.CONST (.I64 0), .LOCAL_GET 0] ++ (row_code .difference 1 2 4 (slow .difference) ++ [.RETURN_CALL negated]))]))]
def not_code (result : valtype) : List instr := [.LOCAL_GET 0, .IF (._RESULT (some result)) [.CONST (.I32 0)] [.CONST (.I32 1)]]

theorem not_passes {result : valtype} {s : store} (coded : Coded s.FUNCS m x 1 1 0 (not_code result)) : Passes m s x [number (.I32 1)] (· = number (.I32 0)) := by
  refine passes_from coded fun more none h => ?_
  cases List.length_eq_zero_iff.mp none
  have h := looks_ends (code := [.LOCAL_GET 0]) (stack := []) (locals' := #[some (number (.I32 1))]) (stack' := [number (.I32 1)]) (by looking []) h
  refine choice_yes h fun h => ?_
  have h := looks_ends (code := [.CONST (.I32 0)]) (stack := []) (locals' := #[some (number (.I32 1))]) (stack' := [number (.I32 0)]) (by looking []) h
  obtain ⟨rfl, rfl⟩ := ends_done h
  exact ⟨rfl, .inl ⟨_, rfl, rfl⟩⟩

theorem spelled_above {n : Int} (above : ¬ n < 0) : digits_below (0 - n) = toString n := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.not_lt.mp above)
  rw [digits_below, show (0 - (k : Int)).natAbs = k by omega, ← Kernel.Runtime.numeral_is]; rfl
theorem spelled_below {n : Int} (below : n < 0) : "-" ++ digits_below n = toString n := by
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero below
  rw [digits_below, ← Kernel.Runtime.numeral_is]; rfl

/-- A choice that ends the body ends it as the side taken does. -/
theorem choice_spelled {store : store} {c : u32} (h : Within d (store, ⟨locals, m⟩) (pushed [number (.I32 c)]) [.IF (._RESULT (some type)) yes no] after outcome)
    (side : ∀ {after outcome}, Within d (store, ⟨locals, m⟩) [] (if c = 0 then no else yes) after outcome → Spelled_well heap m s t after outcome) : Spelled_well heap m s t after outcome := by
  obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends (stack := []) h
  rcases side body with ⟨s', u, same, quiet, is, rfl⟩ | ⟨x', kind', spelling', word', n', address', type', same, tells, low', held', is, at_address', rfl⟩
  · cases leaves
    obtain ⟨rfl, rfl⟩ := ends_done (values_within (stack := []) (pushed_values (vs := [u])) (by simpa using h))
    exact .inl ⟨s', u, same, quiet, is, rfl⟩
  · cases leaves
    have h := values_within (given := pushed [int64 word'] ++ [.REF_FUNC_ADDR address']) (rest := [.RETURN_CALL_REF type']) (stack := []) (values_append pushed_values (values_cons (by simp [instr_is_val]) values_nil)) (by simpa [pushed, vals_to_instrs] using h)
    obtain ⟨rfl, rfl⟩ := ends_tail h
    exact .inr ⟨x', kind', spelling', word', n', address', type', same, tells, low', held', is, at_address', by simp⟩

theorem told_tells {made : Listing} {items place : deftype} {slow : Row → funcidx} {minus : dataidx} {result result' : valtype} (spelled : heap.spelling = some made) (items_is : heap.types made.items = some items) (place_is : heap.types made.place = some place)
    (bytes : Bytes m made.items items) (structs : Spelled m made.place place) (at_minus : ∀ s : Memory, heap.ready s → ∃ segment, m.DATAS[minus.toNat]? = some segment ∧ s.DATAS[segment]? = some ⟨"-".toUTF8⟩)
    (not_ : Coded functions m not_place 1 1 0 (not_code result')) (negated : heap.Tells m negated_place low_number digits_below) (joins : heap.Joins m joined)
    (coded : Coded functions m x 1 1 4 (told_code made slow not_place big negated_place joined minus result)) : heap.Tells m x Small toString := by
  refine tells_from coded fun {d after outcome s word n} more many low ready held h => ?_
  match more, many with
  | [x1, x2, x3, x4], _ =>
  have h := straight_ends (stack := []) (rest := .CALL not_place :: _) (code := .LOCAL_GET 0 :: .LOCAL_SET 1 :: (result_test 1 ++ [.TESTOP (.inn .I32) .EQZ])) (locals' := #[some (int64 word), some (int64 word), x2, x3, x4]) (stack' := [number (.I32 1)]) ((straight_small (stack := []) (locals := #[some (int64 word), x1, x2, x3, x4]) (o := 1) (a := word) (by simp)).trans (by rw [heap.small_iff ready held, in_words low]; rfl)) h
  obtain ⟨_, rfl, h⟩ := (not_passes (s := s.tostore) (by rw [heap.functions_kept ready]; exact not_)).call (stack := []) h
  refine choice_spelled h fun body => ?_
  have body := looks_ends (code := [.LOCAL_GET 0, .CONST (.I64 0)]) (stack := []) (locals' := #[some (int64 word), some (int64 word), x2, x3, x4]) (stack' := [int64 0, int64 word]) (by looking []) body
  obtain ⟨_, f, right, body⟩ := row_still (stack := []) (a := n) (b := 0) .below (by simp [Row.name, Language.Forms.inside, in_words low]; decide) nofun nofun ready held (holds_small ready 0) (by simp) (by decide) body
  have right : _ = number (.I32 (boolToU32 (decide (n < 0)))) := right
  subst right
  refine choice_spelled body fun side => ?_
  by_cases below : n < 0
  · rw [decide_eq_true below, ite_eq_right (by decide)] at side
    obtain ⟨segment, at_data, data_there⟩ := at_minus s ready
    have side := written_ends (stack := []) bytes structs at_data data_there rfl (by decide +kernel) side
    have ⟨quiet, text⟩ := written_quiet (t := "-") (size := 1) ready spelled items_is place_is (by decide +kernel)
    have side : Within d ((s.written items place 1 "-".toUTF8.toList).tostore, _) _ _ _ _ := side
    have side := looks_ends (code := [.LOCAL_GET 0]) (stack := [.ref (.REF_STRUCT_ADDR s.STRUCTS.size)]) (locals' := #[some (int64 word), some (int64 word), some (int64 0), some f, x4]) (stack' := [int64 word, .ref (.REF_STRUCT_ADDR s.STRUCTS.size)]) (by looking []) side
    obtain ⟨address, _, _, _, at_address, _, _, _, does⟩ := negated
    obtain ⟨_, side⟩ := call_reference at_address side
    obtain ⟨s2, u, quiet2, digits, side⟩ := does (under := [val_to_instr (.ref (.REF_STRUCT_ADDR s.STRUCTS.size))]) ⟨low, by omega⟩ quiet.later.1 (quiet.later.2.1 _ _ held) side
    obtain ⟨address, at_address, does⟩ := joins
    obtain ⟨_, side⟩ := call_reference at_address side
    obtain ⟨s3, u3, quiet3, whole, side⟩ := does (under := []) (v := .ref (.REF_STRUCT_ADDR s.STRUCTS.size)) (w := u) (by
      have few : n = -(n.natAbs : Int) := by omega
      have := few_digits (few ▸ low)
      rw [digits_below, ← Kernel.byte_size, ← Kernel.byte_size, Kernel.Runtime.numeral_bytes (Kernel.Runtime.decimals_decimal _), List.length_map, show "-".toUTF8.toList.length = 1 by decide +kernel]; omega) quiet2.later.1 (quiet2.later.2.2.1 _ _ text) digits side
    obtain ⟨rfl, rfl⟩ := ends_done side
    exact .inl ⟨s3, u3, rfl, (quiet.trans quiet2).trans quiet3, spelled_below below ▸ whole, rfl⟩
  · rw [decide_eq_false below, ite_eq_left (by decide)] at side
    have side := looks_ends (code := [.CONST (.I64 0), .LOCAL_GET 0]) (stack := []) (locals' := #[some (int64 word), some (int64 word), some (int64 0), some f, x4]) (stack' := [int64 word, int64 0]) (by looking []) side
    obtain ⟨_, f', ⟨less, rfl, less_is⟩, side⟩ := row_still (stack := []) (a := 0) (b := n) .difference (by simp [Row.name, Language.Forms.inside, Language.Forms.inWord]; unfold Small at low; omega) nofun (fun n is => by cases is; unfold Small at *; omega) ready (holds_small ready 0) held (by simp) (by decide) side
    obtain ⟨address, _, _, _, at_address, _⟩ := id negated
    obtain ⟨rfl, type, rfl⟩ := return_call_ends at_address side
    exact .inr ⟨_, _, _, less, 0 - n, address, type, rfl, negated, ⟨by unfold Small at *; omega, by omega⟩, less_is, spelled_above below, at_address, rfl⟩

/-- The function at this place spells an int, with the functions, the texts and the texts' type it does so by. -/
def Telling (functions : Array funcinst) (m : moduleinst) (places : Places) (x : funcidx) : Prop := ∃ made slow slow' rem tens owned not_place big negated joined minus numerals result result',
  places.spelling = some made ∧ places.join = some joined ∧ places.literals.lookup "-" = some minus ∧ places.texts.lookup "0123456789" = some numerals ∧ Tens functions m slow' rem tens ∧
  Coded functions m not_place 1 1 0 (not_code result') ∧ Coded functions m negated 1 1 16 (negated_code made slow' rem tens owned numerals) ∧ Coded functions m x 1 1 4 (told_code made slow not_place big negated joined minus result)
theorem Telling.tells {places : Places} (telling : Telling functions m places x) (spelled : heap.spelling = places.spelling) (shaped : heap.Shaped m places) (finds : heap.Finds m places) (join : ∀ place, places.join = some place → heap.Joins m place) : heap.Tells m x Small toString := by
  obtain ⟨made, slow, slow', rem, tens, owned, not_place, big, negated, joined, minus, numerals, result, result', spelling, joins, at_minus, at_numerals, tens_, not_, negated_, told⟩ := telling
  obtain ⟨items, place, items_is, place_is, bytes, structs, _⟩ := shaped.spelled _ (spelled.trans spelling)
  exact told_tells (spelled.trans spelling) items_is place_is bytes structs (finds.literals _ _ at_minus) not_ (negated_tells (spelled.trans spelling) items_is place_is bytes structs tens_ (finds.texts _ _ at_numerals) negated_) (join _ joins) told
rests_on Telling.tells
end Language.Wasm
