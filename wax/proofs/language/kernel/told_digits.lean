/- The int its decimal digits spell, read by the library's own functions, in the machine's words alone. -/
import carried
import numerals
namespace Language.Kernel.Runtime
open Language.Forms
set_option maxRecDepth 100000
section
variable {ds : List Nat} {state : State}
theorem numeral_count (decimal : Decimal ds) (few : ds.length < 2 ^ 31) : Gives inWords (key% "byte_count (text) -> int") [.text (numeral ds)] (.int ds.length) := by
  have size : (numeral ds).utf8ByteSize = ds.length := numeral_size decimal
  small_does [size, Int.natAbs_natCast _ ▸ word_said (n := (ds.length : Int)) small]
theorem numeral_byte (decimal : Decimal ds) {place : Nat} (within : place < ds.length) : Gives inWords (key% "byte_at (text, int) -> int") [.text (numeral ds), .int place] (.int (48 + ds[place] : Nat)) := by
  have low := decimal _ (List.getElem_mem within)
  have there : (numeral ds).toByteArray.toList[place]? = some (UInt8.ofNat (48 + ds[place])) := by
    have := numeral_bytes decimal
    rw [show (numeral ds).toByteArray.toList = _ from this]; simp [within]
  have positive : ¬ (place : Int) < 0 := by omega
  have is : ((48 : Int) + (ds[place] : Nat)) % 256 = 48 + (ds[place] : Nat) := by omega
  small_does [there, positive, is, word_said (n := (48 : Int) + (ds[place] : Nat)) small]
theorem limb_digits : Gives inWords (key% "LIMB_DIGITS () -> int") [] (.int 9) := by small_does []
theorem minus_byte : Gives inWords (key% "MINUS_BYTE () -> int") [] (.int 45) := by small_does []
theorem zero_byte : Gives inWords (key% "ZERO_BYTE () -> int") [] (.int 48) := by small_does []
/-- A part of a numeral, by its bytes. -/
theorem numeral_between (decimal : Decimal ds) {start stop : Nat} (order : start ≤ stop) (within : stop ≤ ds.length) :
    Gives inWords (key% "bytes_between (text, int, int) -> text") [.text (numeral ds), .int start, .int stop] (.text (numeral ((ds.take stop).drop start))) := by
  have is : of_word "text.view" [.text (numeral ds), .int start, .int stop] = .value (.text (numeral ((ds.take stop).drop start))) := by
    show (match viewed _ _ _ with | some part => Outcome.value (.text part) | none => _) = _
    rw [viewed_numeral decimal order within]
  small_does [is]
set_option maxHeartbeats 1000000 in
/-- At most nine digits, read one by one. -/
theorem numeral_read (decimal : Decimal ds) (few : ds.length ≤ 9) (some_digit : 0 < ds.length) (post : Post) :
    Calls inWords (key% "int (text) -> int") [.text (numeral ds)] state post ↔ post (.value (.int (spelled ds))) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  have first_low := decimal _ (List.getElem_mem some_digit)
  have first : Gives inWords (key% "byte_at (text, int) -> int") [.text (numeral ds), .int 0] (.int (48 + (ds[0] : Nat))) := numeral_byte decimal some_digit
  have sign : ¬ ((48 : Int) + (ds[0] : Nat)) = 45 := by omega
  have size := numeral_count decimal (by omega)
  have there : ¬ (ds.length : Int) = 0 := by omega
  by_cases more : (ds.length : Int) > 1
  all_goals
    limbs_do [↓size.calls, ↓first.calls, ↓minus_byte.calls, sign, there, more]
    refine Meets.count (fun done now => (now.read (variable% "t" ∈ "int (text) -> int") = some (.text (numeral ds)) ∧ now.read (variable% "negative" ∈ "int (text) -> int") = some (.truth false) ∧
      now.read (variable% "first·" ∈ "int (text) -> int") = some (.int 0) ∧ now.read (variable% "value" ∈ "int (text) -> int") = some (.int (spelled (ds.take done)))) ∧
      now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects) ds.length ?_ (by omega) ?_ ?_ ?_
    · rfl
    · rintro done now within ⟨⟨t_is, negative_is, first_is, value_is⟩, rest⟩
      have low := decimal _ (List.getElem_mem within)
      have before : spelled (ds.take done) < 10 ^ 8 := Nat.lt_of_lt_of_le (spelled_below fun d is => decimal d (List.mem_of_mem_take is)) (Nat.pow_le_pow_right (by decide) (show (ds.take done).length ≤ 8 by simp; omega))
      have next : spelled (ds.take (done + 1)) = spelled (ds.take done) * 10 + ds[done] := by rw [List.take_add_one, List.getElem?_eq_getElem within]; exact spelled_more
      limbs_do [t_is, first_is, value_is, ↓(numeral_byte decimal within).calls, ↓zero_byte.calls, rest]
      exact ⟨⟨⟨by reads [t_is], by reads [negative_is], by reads [first_is], by reads; rw [next]; omega⟩, rest⟩, by reads, by reads⟩
    · exact ⟨⟨by reads [State.counting], by reads [State.counting], by reads [State.counting], by reads [State.counting]; rfl⟩, rfl, rfl, rfl⟩
    · rintro now ⟨⟨t_is, negative_is, first_is, value_is⟩, globals, world, objects⟩
      limbs_do [negative_is, value_is, globals, world, objects]
theorem one_dash : Gives inWords (key% "byte_count (text) -> int") [.text "-"] (.int 1) := by
  have size : "-".utf8ByteSize = 1 := by decide +kernel
  small_does [size, show ¬ leastUnsaidBits ≤ Nat.log2 1 from word_said (n := 1) small]
theorem dash_byte : Gives inWords (key% "byte_at (text, int) -> int") [.text "-", .int 0] (.int 45) := by
  have there : "-".toByteArray.toList[0]? = some 45 := by decide +kernel
  small_does [there, show ¬ leastUnsaidBits ≤ Nat.log2 45 from word_said (n := 45) small]
/-- A numeral has no sign. -/
theorem numeral_unsigned (decimal : Decimal ds) (few : ds.length < 2 ^ 31) (some_digit : 0 < ds.length) : Gives inWords (key% "starts_with (text, text) -> bool") [.text (numeral ds), .text "-"] (.truth false) := by
  have low := decimal _ (List.getElem_mem some_digit)
  have sign : ¬ ((48 : Int) + (ds[0] : Nat)) = 45 := by omega
  have first : Gives inWords (key% "byte_at (text, int) -> int") [.text (numeral ds), .int 0] (.int (48 + (ds[0] : Nat))) := numeral_byte decimal some_digit
  have matched : Gives inWords (key% "bytes_match_at (text, text, int) -> bool") [.text (numeral ds), .text "-", .int 0] (.truth false) := by
    intro state
    refine Calls.of_does (function := _) (by known) (by rfl) ?_
    limbs_do [↓(numeral_count decimal few).calls, ↓one_dash.calls]
    refine Meets.loop (fun _ now => now.read (variable% "t" ∈ "bytes_match_at (text, text, int) -> bool") = some (.text (numeral ds)) ∧ now.read (variable% "part" ∈ "bytes_match_at (text, text, int) -> bool") = some (.text "-") ∧
      now.read (variable% "at" ∈ "bytes_match_at (text, text, int) -> bool") = some (.int 0) ∧ now.read (variable% "i" ∈ "bytes_match_at (text, text, int) -> bool") = some (.int 0) ∧
      now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects) ?_ 0 _ ?_
    · rintro _ now ⟨t_is, part_is, at_is, i_is, globals, world, objects⟩
      limbs_do [t_is, part_is, at_is, i_is, ↓one_dash.calls, ↓dash_byte.calls, ↓first.calls, sign, globals, world, objects]
    · exact ⟨by reads, by reads, by reads, by reads, rfl, rfl, rfl⟩
  small_does [↓matched.calls]
/-- Nine digits more at the front: what the limbs of the digits behind them are worth. -/
theorem worth_front {limbs : List Nat} {stop : Nat} (within : stop ≤ ds.length) (same : worth limbs + 1000000000 ^ limbs.length * spelled (ds.take stop) = spelled ds) :
    worth (limbs ++ [spelled ((ds.take stop).drop (stop - 9))]) + 1000000000 ^ (limbs.length + 1) * spelled (ds.take (stop - 9)) = spelled ds := by
  have split : ds.take stop = ds.take (stop - 9) ++ (ds.take stop).drop (stop - 9) := by
    have := (List.take_append_drop (stop - 9) (ds.take stop)).symm
    rwa [List.take_take, Nat.min_eq_left (by omega)] at this
  rw [split, spelled_append] at same
  rw [worth_more, Nat.pow_succ, show worth [spelled ((ds.take stop).drop (stop - 9))] = spelled ((ds.take stop).drop (stop - 9)) by simp [worth]]
  rw [← same]
  by_cases many : 9 ≤ stop
  · rw [show ((ds.take stop).drop (stop - 9)).length = 9 by simp; omega]; grind
  · rw [show stop - 9 = 0 by omega]; simp [spelled]
set_option maxHeartbeats 2000000 in
/-- The size its digits spell. -/
theorem numeral_size_is (decimal : Decimal ds) (few : ds.length < 64) : Calls inWords (key% "magnitude_of_digits (text) -> Magnitude") [.text (numeral ds)] state (Gets state (spelled ds)) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  limbs_do [↓(numeral_count decimal (by omega)).calls]
  refine Meets.loop (fun stop now => ∃ limbs more, stop ≤ ds.length ∧ (limbs.length * 9 + stop = ds.length ∨ stop = 0) ∧ limbs.length ≤ ds.length - stop ∧ Bounded limbs ∧ worth limbs + 1000000000 ^ limbs.length * spelled (ds.take stop) = spelled ds ∧
    now.read (variable% "written" ∈ "magnitude_of_digits (text) -> Magnitude") = some (.text (numeral ds)) ∧ now.read (variable% "limbs" ∈ "magnitude_of_digits (text) -> Magnitude") = some (.object state.objects.length) ∧
    now.read (variable% "stop" ∈ "magnitude_of_digits (text) -> Magnitude") = some (.int stop) ∧ now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ++ .list (digits limbs) :: more) ?_ ds.length _ ?_
  · rintro stop now ⟨limbs, more, within, whole, short, bounded, same, written_is, limbs_is, stop_is, globals, world, objects⟩
    have there : now.objects[state.objects.length]? = some (.list (digits limbs)) := by rw [objects]; simp
    by_cases some_left : 0 < stop
    · have largest : max (0 : Int) ((stop : Int) - 9) = (stop - 9 : Nat) := by omega
      have part : Decimal ((ds.take stop).drop (stop - 9)) := fun d is => decimal d (List.mem_of_mem_take (List.mem_of_mem_drop is))
      have length : ((ds.take stop).drop (stop - 9)).length = min 9 stop := by simp; omega
      have low : spelled ((ds.take stop).drop (stop - 9)) < 1000000000 := Nat.lt_of_lt_of_le (spelled_below part) (Nat.pow_le_pow_right (by decide) (show _ ≤ 9 by omega))
      limbs_do [written_is, limbs_is, stop_is, ↓limb_digits.calls, ↓most_does, largest, ↓(numeral_between decimal (start := stop - 9) (by omega) within).calls]
      refine (numeral_read part (by omega) (by omega) _).mpr ?_
      limbs_do []
      refine (add_words (address := state.objects.length) (items := digits limbs) (by rw [digits_count]; omega) _ _ (by exact there) _).mpr ?_
      limbs_do []
      refine ⟨stop - 9, by omega, by omega, limbs ++ [spelled ((ds.take stop).drop (stop - 9))], ?_, ?_, bounded.more low, ?_, written_is, limbs_is, rfl, globals, world, more, ?_⟩
      · rw [List.length_append, List.length_singleton]; omega
      · rw [List.length_append, List.length_singleton]; omega
      · rw [List.length_append, List.length_singleton]; exact worth_front within same
      · rw [objects]; simp [digits]
    · obtain rfl : stop = 0 := by omega
      limbs_do [limbs_is, stop_is]
      refine (trimmed_is (limbs := limbs) there bounded (by omega)).new ?_
      rintro value grown whole
      limbs_do []
      have none_left : worth limbs = spelled ds := by simpa [spelled] using same
      exact ⟨value, .list (digits limbs) :: more ++ grown, rfl, by rw [globals, world, objects]; simp, none_left ▸ whole.among fun list _ late => by rw [objects] at late; simp at late; omega⟩
  · exact ⟨[], [], by omega, .inl (by simp), by simp, by simp [Bounded], by simp [worth], by reads, by reads, by reads, rfl, rfl, by simp [written_objects, digits]⟩
set_option maxHeartbeats 1000000 in
/-- The int its decimal digits spell, of at most 63 digits. -/
theorem int_of_digits_is {bigs : List Int} (numbering : Numbering state bigs) (count : bigs.length < 2 ^ 29) (decimal : Decimal ds) (few : ds.length < 64) (some_digit : 0 < ds.length) :
    Calls inWords (key% "int_of_digits (text) -> int") [.text (numeral ds)] state (Computed state bigs (spelled ds)) := by
  have fits : Fits ((spelled ds : Nat) : Int).natAbs := by
    intro k least
    have low : spelled ds < 10 ^ 63 := Nat.lt_of_lt_of_le (spelled_below decimal) (Nat.pow_le_pow_right (by decide) (by omega))
    have : 1000000000 ^ k < 1000000000 ^ 7 := by rw [Int.natAbs_natCast] at least; exact Nat.lt_of_le_of_lt least low
    have := (Nat.pow_lt_pow_iff_right (by decide)).mp this
    omega
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  limbs_do []
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  limbs_do [↓(numeral_unsigned decimal (by omega) some_digit).calls]
  refine Calls.new (numeral_size_is decimal few) ?_
  rintro size more whole
  limbs_do [↓big_made]
  have made : Counted (state.objects ++ more ++ [.record "Big" [("negative", .truth false), ("magnitude", size)]]) (spelled ds) (.object (state.objects ++ more).length) (state.objects.length ≤ ·) := Counted.made whole (by simp [signed])
  rw [List.length_append] at made
  refine (computed numbering count ⟨_, (List.append_assoc ..).symm⟩ (by rfl) (by rfl) (Nat.le_refl _) made fits state.locals).then ?_
  rintro outcome after ⟨ended, value, kept, is, rest⟩
  cases outcome
  all_goals
    simp only [called] at ended is
    try cases is
  all_goals exact ⟨nofun, nofun, value, kept, rfl, rest⟩
rests_on int_of_digits_is
end
end Language.Kernel.Runtime
