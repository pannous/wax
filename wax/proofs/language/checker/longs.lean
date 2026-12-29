/- The library's long division of two big sizes. -/
import guessing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem divided_makes {x y : Nat} {one two : Value} (state : State) (first : Whole state.objects x one) (second : Whole state.objects y two) (some_divisor : 0 < y) :
    Calls exported (key% "divided (Magnitude, Magnitude) -> Division") [one, two] state (Right fun value after => ∃ more quotient rest address, value = .object address ∧ after = { state with objects := state.objects ++ more } ∧
      ∀ before : List Object, before.length = state.objects.length → (before ++ more)[address]? = some (.record "Division" [("quotient", quotient), ("rest", rest)]) ∧ Whole (before ++ more) (x / y) quotient ∧ Whole (before ++ more) (x % y) rest) := by
  obtain ⟨xs, xsized, rfl, xbounded, xtopped⟩ := id first
  obtain ⟨ys, ysized, rfl, ybounded, ytopped⟩ := id second
  obtain ⟨a, as, rfl, arecord, ahere, _⟩ := id xsized
  obtain ⟨b, bs, rfl, brecord, bhere, _⟩ := id ysized
  have bhere' : state.objects[bs]? = some (.list (digits ys)) := bhere
  have some_limb : 0 < ys.length := by cases ys with | nil => simp [worth] at some_divisor | cons => simp
  have top_low := limb_below ybounded (ys.length - 1)
  have not_zero : ∀ locals post, Calls exported (key% "is_zero (Magnitude) -> bool") [.object b] (State.mk locals state.globals state.objects state.world) post ↔ post (.value (.truth false)) (State.mk locals state.globals state.objects state.world) := fun locals post => by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    straight [part_is brecord, List.lookup]
    refine (empty_is (State.mk _ _ _ _) (by exact bhere') _).mpr ?_
    straight []
    cases ys with | nil => simp at some_limb | cons => simp [digits]
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓not_zero, ↓a_billion.calls, part_is brecord, List.lookup]
  refine (top_limb (State.mk _ _ _ _) (by exact bhere') some_limb _).mpr ?_
  generalize ys.getD (ys.length - 1) 0 = t at *
  straight [↓(added _ _).calls]
  rw [show ((t : Int) + 1) = ((t + 1 : Nat) : Int) by omega, show (1000000000 : Int) = ((1000000000 : Nat) : Int) by rfl]
  refine ((parted_is 1000000000 (t + 1) (by omega)).2.calls _ _).mpr ?_
  have scales : 0 < 1000000000 / (t + 1) := Nat.div_pos (by omega) (by omega)
  generalize 1000000000 / (t + 1) = s at *
  straight []
  onward magnitude_counted s (State.mk _ _ _ _)
  rintro scale _ ⟨more1, rfl, scale_made⟩
  have scale_is := scale_made _ rfl
  straight []
  onward product_makes (State.mk _ _ _ _) (by exact second.later more1) (by exact scale_is)
  rintro divisor _ ⟨more2, rfl, divisor_made⟩
  have divisor_is := divisor_made _ rfl
  obtain ⟨ds, dsized, dworth, dbounded, dtopped⟩ := id divisor_is
  obtain ⟨d, dl, rfl, drecord, dhere, _⟩ := id dsized
  straight [part_is drecord, List.lookup]
  refine (int_list_count (State.mk _ _ _ _) (by exact dhere) _).mpr ?_
  straight [digits_count]
  refine (magnitude_makes _ _ _).mpr ?_
  straight []
  onward product_makes (State.mk _ _ _ _) (by exact ((((first.later more1).later more2).later _).later _).later _) (by exact (((scale_is.later more2).later _).later _).later _)
  rintro number _ ⟨beyond, rfl, number_made⟩
  obtain ⟨from_, from_is⟩ : ∃ from_, from_ = state.objects.length + more1.length + more2.length := ⟨_, rfl⟩
  obtain ⟨more3, more3_is⟩ : ∃ more3, more3 = [Object.list []] ++ [Object.record "Magnitude" [("limbs", .object (from_ + 1))]] ++ beyond := ⟨_, rfl⟩
  obtain ⟨nought, nought_is⟩ : ∃ nought, nought = Value.object (from_ + 1 + 1) := ⟨_, rfl⟩
  have is_zero (before : List Object) (long : before.length = (state.objects ++ more1 ++ more2 ++ [Object.list []]).length) : Whole (before ++ more3) 0 nought := by
    have long : before.length = from_ + 1 := by rw [long, from_is]; simp only [List.length_append, List.length_singleton]
    refine ⟨[], ⟨_, from_ + 1, nought_is, ?_, ?_, trivial⟩, by simp [worth], by simp [Bounded], by simp [Topped]⟩ <;> rw [more3_is, ← long]
    · simp
    · simp [Listed, digits]
  have together : state.objects ++ more1 ++ more2 ++ [Object.list []] ++ [Object.list []] ++ [Object.record "Magnitude" [("limbs", .object (state.objects.length + more1.length + more2.length + 1))]] ++ beyond =
      state.objects ++ more1 ++ more2 ++ [Object.list []] ++ more3 := by rw [more3_is, from_is]; simp only [List.append_assoc]
  have number_made := number_made _ rfl
  rw [together] at number_made
  simp only []
  rw [together, ← from_is, ← nought_is, from_is]
  obtain ⟨ns, nsized, nworth, nbounded, -⟩ := number_made
  obtain ⟨n, nl, rfl, nrecord, nhere, _⟩ := id nsized
  straight [part_is nrecord, List.lookup]
  onward int_list_reversed (State.mk _ _ _ _) (by exact nhere)
  rintro _ _ ⟨more4, held, rfl, rfl, held_past, held_there⟩
  have walks (value : Value) : Gives exported (key% "walked (list<int>) -> list<int>") [value] value := by word_does []
  straight [↓(walks _).calls]
  refine (int_list_count (State.mk _ _ _ _) (by exact held_there) _).mpr ?_
  straight [digits_count]
  have L : (state.objects ++ more1 ++ more2).length = state.objects.length + more1.length + more2.length := by simp only [List.length_append]
  have base : state.objects ++ more1 ++ more2 ++ [Object.list []] ++ more3 ++ more4 = state.objects ++ (more1 ++ more2 ++ [Object.list []] ++ more3 ++ more4) := by simp only [List.append_assoc]
  have d_low : d < (state.objects ++ more1 ++ more2).length := (List.getElem?_eq_some_iff.mp drecord).1
  have dl_low : dl < (state.objects ++ more1 ++ more2).length := (List.getElem?_eq_some_iff.mp (show (state.objects ++ more1 ++ more2)[dl]? = _ from dhere)).1
  have dhere' : (state.objects ++ more1 ++ more2)[dl]? = some (.list (digits ds)) := dhere
  have held_there' : (state.objects ++ more1 ++ more2 ++ [Object.list []] ++ more3 ++ more4)[held]? = some (.list (digits ns.reverse)) := by rw [show digits ns.reverse = (digits ns).reverse by simp [digits]]; exact held_there
  have held_past' : (state.objects ++ more1 ++ more2 ++ [Object.list []] ++ more3).length ≤ held := held_past
  have begins : worth (ns.drop (ns.length - 0)) % (worth ys * s) = 0 := by simp [worth]
  generalize changes : state.objects.length + more1.length + more2.length = changing at *
  have divides : Divides changing held (worth xs) (worth ys) (worth ys * s) d dl ns ds (.object a) (.object b) state.objects (state.objects ++ more1 ++ more2 ++ [Object.list []] ++ more3 ++ more4) := by
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_, ?_, ?_, ?_, ?_, by omega, _, base⟩
    · rw [base]; exact first.firm _ _ (by omega)
    · rw [base]; exact second.firm _ _ (by omega)
    · simp only [List.append_assoc (state.objects ++ more1 ++ more2)]; exact divisor_is.firm _ _ (by omega)
    · refine Unchanged.of ?_ (by omega); simp only [List.append_assoc (state.objects ++ more1 ++ more2)]; exact kept _ drecord
    · refine Unchanged.of ?_ (by omega); simp only [List.append_assoc (state.objects ++ more1 ++ more2)]; exact kept _ dhere'
    · refine Unchanged.of held_there' ?_; simp only [List.length_append, List.length_singleton] at held_past'; omega
  have listed : (state.objects ++ more1 ++ more2 ++ [Object.list []] ++ more3 ++ more4)[changing]? = some (.list []) := by
    simp only [List.append_assoc (state.objects ++ more1 ++ more2)]
    rw [List.getElem?_append_right (by omega), show changing - (state.objects ++ more1 ++ more2).length = 0 by omega]; simp
  have nought_firm : Firm changing (state.objects ++ more1 ++ more2 ++ [Object.list []] ++ more3 ++ more4) 0 nought :=
    (firm_made (List.getElem?_eq_some_iff.mp (show (state.objects ++ more1 ++ more2 ++ [Object.list []])[changing]? = _ by
      rw [List.getElem?_append_right (by omega), show changing - (state.objects ++ more1 ++ more2).length = 0 by omega]; rfl)).1 is_zero).later _ (by simp only [List.length_append, List.length_singleton]; omega)
  have scaled_some : 0 < worth ys * s := Nat.mul_pos some_divisor scales
  generalize scaled_is : worth ys * s = scaled at *
  have ds_some : 0 < ds.length := by rw [← dworth] at scaled_some; cases ds with | nil => simp [worth] at scaled_some | cons => simp
  refine Meets.each (Dividing changing held (worth xs) (worth ys) scaled d dl ns ds (.object a) (.object b) state) ns.length (by omega) ?_ ?_ ?_
  · rintro done ⟨locals, _, objects, _⟩ within ⟨found, rest, divides, listed, long, bounded, quotient_is, rest_firm, a_is, b_is, divisor_is, top_is, limbs_is, held_is, rest_is, rfl, rfl⟩
    replace a_is := reads_still a_is
    replace b_is := reads_still b_is
    replace divisor_is := reads_still divisor_is
    replace top_is := reads_still top_is
    replace limbs_is := reads_still limbs_is
    replace held_is := reads_still held_is
    replace rest_is := reads_still rest_is
    have held_there := divides.held.here listed
    have next_low := nbounded _ (List.getElem_mem (show ns.length - done - 1 < ns.length by omega))
    have next_drop := List.drop_eq_getElem_cons (show ns.length - done - 1 < ns.length by omega)
    rw [show ns.length - done - 1 + 1 = ns.length - done by omega] at next_drop
    obtain ⟨rs, rsized, rworth, rbounded, rtopped⟩ := rest_firm.whole listed
    obtain ⟨r, rl, rfl, rrecord, rhere, _⟩ := id rsized
    have rhere' : objects[rl]? = some (.list (digits rs)) := rhere
    turning [read_made, write_made, locals_read, held_is]
    refine (limb_read (State.mk _ _ _ _) (by exact held_there) (by simpa using within) _).mpr ?_
    rw [show ns.reverse[done]'(by simpa using within) = ns[ns.length - done - 1]'(by omega) by rw [List.getElem_reverse]; congr 1; omega]
    generalize ns[ns.length - done - 1]'(by omega) = next at *
    turning [read_made, write_made, locals_read, rest_is, part_is (Language.Kernel.kept [Object.list [Value.int next]] rrecord), List.lookup]
    have single : (objects ++ [Object.list [Value.int next]])[objects.length]? = some (.list [.int next]) := by simp
    onward int_list_joined (State.mk _ _ _ _) (by exact single) (by exact Language.Kernel.kept _ rhere')
    rintro value _ joined
    obtain ⟨more1, list, rfl, rfl, list_low, joins⟩ := joined.anew
    have joins := joins _ rfl
    rw [show [Value.int next] ++ digits rs = digits (next :: rs) by simp [digits]] at joins
    turning []
    onward trimmed_makes (State.mk _ _ _ _) (by exact joins) (by intro l is; rcases List.mem_cons.mp is with rfl | is; exact next_low; exact rbounded l is)
    rintro rest1 _ ⟨more2, rfl, rest1_made⟩
    obtain ⟨tops, topsized, tworth, tbounded, ttopped⟩ := rest1_made _ rfl
    turning [read_made, write_made, locals_read, top_is]
    onward limb_is ds.length (State.mk _ _ _ _) (by exact topsized)
    rintro _ _ ⟨rfl, rfl⟩
    turning [read_made, write_made, locals_read, top_is, ↓a_billion.calls, ↓(multiplied _ _).calls, ↓(subtracted _ _).calls]
    rw [show (ds.length : Int) - 1 = ((ds.length - 1 : Nat) : Int) by omega]
    onward limb_is (ds.length - 1) (State.mk _ _ _ _) (by exact topsized)
    rintro _ _ ⟨rfl, rfl⟩
    turning [read_made, write_made, locals_read, divisor_is, ↓(added _ _).calls]
    have divides := ((divides.later [Object.list [Value.int next]]).later more1).later more2
    have listed := kept more2 (kept more1 (kept [Object.list [Value.int next]] listed))
    have rest1_firm := firm_made (changing := changing) (by have := divides.past; simp only [List.length_append] at this ⊢; have := (List.getElem?_eq_some_iff.mp single).1; have := (List.getElem?_eq_some_iff.mp ‹objects[changing]? = _›).1; omega) rest1_made
    generalize joined_is : objects ++ [Object.list [Value.int next]] ++ more1 ++ more2 = now at *
    turning [part_is (divides.record.here listed), List.lookup]
    refine (top_limb (State.mk _ _ _ _) (by exact divides.parts.here listed) ds_some _).mpr ?_
    turning [↓a_billion.calls, ↓(subtracted _ _).calls]
    have top_some : 0 < ds.getD (ds.length - 1) 0 := by
      have := dtopped (ds.getD (ds.length - 1) 0) (by simp [List.getLast?_eq_getElem?, List.getD, List.getElem?_eq_getElem (show ds.length - 1 < ds.length by omega)])
      omega
    obtain ⟨next_quotient, next_rest, next_limb⟩ := limb_divided (number := worth (ns.drop (ns.length - done))) (divisor := scaled) (limb := next) scaled_some next_low
    have rest1_is : worth tops = next + 1000000000 * (worth (ns.drop (ns.length - done)) % scaled) := by rw [tworth]; simp only [worth, rworth]
    have few : tops.length ≤ ds.length + 1 := by
      by_cases none : tops = []
      · simp [none]
      · have least := worth_least ttopped none
        rw [Nat.div_lt_iff_lt_mul scaled_some, ← rest1_is] at next_limb
        have most := worth_below dbounded
        rw [dworth] at most
        have := Nat.mul_lt_mul_of_pos_left most (show 0 < 1000000000 by decide)
        rw [Nat.mul_comm 1000000000 (1000000000 ^ _), ← Nat.pow_succ] at this
        have := (Nat.pow_lt_pow_iff_right (show 1 < 1000000000 by decide)).mp (Nat.lt_of_le_of_lt least (Nat.lt_trans next_limb (by simpa only [Nat.mul_comm] using this)))
        omega
    have high := guess_high tbounded top_some ds_some few (by rw [dworth, rest1_is]; exact next_limb)
    rw [dworth] at high
    simp only [List.getD_eq_getElem?_getD] at high top_some
    generalize tops[ds.length]?.getD 0 = hi at *
    generalize tops[ds.length - 1]?.getD 0 = lo at *
    generalize ds[ds.length - 1]?.getD 0 = td at *
    rw [show (hi : Int) * 1000000000 + lo = ((hi * 1000000000 + lo : Nat) : Int) by omega]
    refine ((parted_is (hi * 1000000000 + lo) td top_some).2.calls _ _).mpr ?_
    turning [read_made, write_made, locals_read, ↓a_billion.calls, ↓(subtracted _ _).calls, ↓(lesser _ _).calls]
    simp only [guess_cast]
    have started : min ((hi * 1000000000 + lo) / td) 999999999 ≤ 999999999 := Nat.min_le_right _ _
    generalize min ((hi * 1000000000 + lo) / td) 999999999 = started_ at *
    have rest1_whole := rest1_firm
    generalize begun_is : State.mk (replaced (dividing% "rest") rest1 (replaced (dividing% "next") (Value.int next) (replaced (dividing% "at·") (Value.int (done + 1)) locals))) state.globals now state.world = begun
    have b_a : begun.read (dividing% "a") = some (.object a) := by rw [← begun_is]; carried (a_is now)
    have b_b : begun.read (dividing% "b") = some (.object b) := by rw [← begun_is]; carried (b_is now)
    have b_divisor : begun.read (dividing% "divisor") = some (.object d) := by rw [← begun_is]; carried (divisor_is now)
    have b_top : begun.read (dividing% "top") = some (.int ds.length) := by rw [← begun_is]; carried (top_is now)
    have b_limbs : begun.read (dividing% "limbs") = some (.object changing) := by rw [← begun_is]; carried (limbs_is now)
    have b_held : begun.read (dividing% "held·") = some (.object held) := by rw [← begun_is]; carried (held_is now)
    have b_rest : begun.read (dividing% "rest") = some rest1 := by rw [← begun_is]; simp [State.read, lookup_replaced]
    have b_at : begun.read (dividing% "at·") = some (.int (done + 1)) := by rw [← begun_is]; simp [State.read, lookup_replaced]
    have b_limit : begun.read (limitOf (dividing% "at·")) = (State.mk locals state.globals [] state.world).read (limitOf (dividing% "at·")) := by rw [← begun_is]; simp [State.read, lookup_replaced, limitOf]
    have b_globals : begun.globals = state.globals := by rw [← begun_is]
    have b_world : begun.world = state.world := by rw [← begun_is]
    have b_objects : begun.objects = now := by rw [← begun_is]
    rw [← b_objects] at listed rest1_firm divides
    refine guess_found (changing := changing) (scaled := scaled) (rest := worth tops) (guess := started_) (divisor := .object d) (resting := rest1) begun _ (by easily) scaled_some listed divides.whole (by rw [tworth]; exact rest1_firm) b_divisor b_rest
      ⟨by rw [rest1_is] at high ⊢; exact high, started, _, [], by rw [List.append_nil]; rfl, by simp [read_write], fun other differs => by simp [read_write, differs]⟩ ?_
    rintro _ ⟨-, within_limb, locals1, more3, rfl, guess_is, others⟩
    have r_a := reads_still ((others (dividing% "a") (by simp)).trans b_a)
    have r_b := reads_still ((others (dividing% "b") (by simp)).trans b_b)
    have r_divisor := reads_still ((others (dividing% "divisor") (by simp)).trans b_divisor)
    have r_top := reads_still ((others (dividing% "top") (by simp)).trans b_top)
    have r_limbs := reads_still ((others (dividing% "limbs") (by simp)).trans b_limbs)
    have r_held := reads_still ((others (dividing% "held·") (by simp)).trans b_held)
    have r_rest := reads_still ((others (dividing% "rest") (by simp)).trans b_rest)
    have r_at := reads_still ((others (dividing% "at·") (by simp)).trans b_at)
    have r_limit := reads_still ((others (limitOf (dividing% "at·")) (by simp [limitOf])).trans b_limit)
    have r_guess := reads_still guess_is
    have past := divides.past
    have divides := divides.later more3
    have rest1_firm := rest1_firm.later more3 past
    have listed := kept more3 listed
    rw [b_globals, b_world] at *
    generalize begun.objects ++ more3 = here at *
    obtain ⟨q, q_is⟩ : ∃ q, q = worth tops / scaled := ⟨_, rfl⟩
    rw [← q_is] at r_guess within_limb
    turning [r_limbs, r_guess]
    onward int_list_add _ (State.mk _ _ _ _) (by exact listed)
    rintro _ _ rfl
    have grew : digits found ++ [Value.int (q : Nat)] = digits (found ++ [q]) := by simp [digits]
    turning [State.listed, r_rest, r_divisor, r_guess]
    have divides := divides.changed (digits found ++ [Value.int q])
    have rest1_firm := rest1_firm.changed (digits found ++ [Value.int q])
    have listed : (here.set changing (.list (digits found ++ [Value.int q])))[changing]? = some (.list (digits found ++ [Value.int q])) := List.getElem?_set_self (List.getElem?_eq_some_iff.mp listed).1
    onward magnitude_counted q (State.mk _ _ _ _)
    rintro last_limb _ ⟨more4, rfl, last_made⟩
    turning []
    onward product_makes (State.mk _ _ _ _) (by exact (divides.later more4).whole.whole (kept _ listed)) (by exact last_made _ rfl)
    rintro times _ ⟨more5, rfl, times_made⟩
    turning []
    have fits_ : scaled * q ≤ worth tops := by rw [q_is]; exact Nat.mul_div_le _ _
    onward difference_makes (State.mk _ _ _ _) (by exact ((rest1_firm.later more4 divides.past).later more5 (divides.later more4).past).whole (kept _ (kept _ listed))) (by exact times_made _ rfl) (by rw [← tworth]; exact fits_)
    rintro left _ ⟨more6, rfl, left_made⟩
    turning []
    have left_is : worth (next :: rs) - scaled * q = worth (ns.drop (ns.length - (done + 1))) % scaled := by
      rw [show ns.length - (done + 1) = ns.length - done - 1 by omega, next_drop, ← tworth]
      simp only [worth]
      rw [next_rest, ← rest1_is, q_is]
      have := Nat.div_add_mod (worth tops) scaled; omega
    rw [left_is] at left_made
    refine ⟨⟨found ++ [q], left, ((divides.later more4).later more5).later more6, by rw [← grew]; exact kept _ (kept _ (kept _ listed)), by simp [long], Bounded.more bounded (by omega), ?_, firm_made ((divides.later more4).later more5).past left_made,
      by carried (r_a []), by carried (r_b []), by carried (r_divisor []), by carried (r_top []), by carried (r_limbs []), by carried (r_held []), by simp [State.read, State.write, lookup_replaced], rfl, rfl⟩, by carried (r_at []), by carried (r_limit [])⟩
    rw [show ns.length - (done + 1) = ns.length - done - 1 by omega, next_drop, List.reverse_append]
    simp only [worth, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    rw [quotient_is, next_quotient, ← rest1_is, q_is]
    omega
  · refine ⟨[], nought, divides, listed, rfl, by simp [Bounded], by simp [worth], by rw [begins]; exact nought_firm, by reads, by reads, by reads, by reads, by reads, by reads, by reads, rfl, rfl⟩
  · rintro ⟨locals, _, objects, _⟩ ⟨found, rest, divides, listed, long, bounded, quotient_is, rest_firm, a_is, b_is, divisor_is, top_is, limbs_is, held_is, rest_is, rfl, rfl⟩
    replace a_is := reads_still a_is
    replace b_is := reads_still b_is
    replace limbs_is := reads_still limbs_is
    rw [Nat.sub_self, List.drop_zero, nworth, ← scaled_is, Nat.mul_div_mul_right _ _ scales] at quotient_is
    turning [limbs_is, a_is, b_is]
    onward int_list_reversed (State.mk _ _ _ _) (by exact listed)
    rintro _ _ joined
    obtain ⟨more5, list, rfl, rfl, list_low, joins⟩ := joined.anew
    have joins := joins _ rfl
    rw [show (digits found).reverse = digits found.reverse by simp [digits]] at joins
    have low := divides.past
    have divides := divides.later more5
    have listed := kept more5 listed
    turning []
    onward trimmed_makes (State.mk _ _ _ _) (by exact joins) (by intro l is; exact bounded l (by simpa using is))
    rintro quotient _ ⟨more6, rfl, quotient_made⟩
    have quotient_whole := quotient_made _ rfl
    rw [quotient_is] at quotient_made quotient_whole
    turning [a_is, b_is]
    onward product_makes (State.mk _ _ _ _) (by exact quotient_whole) (by exact (divides.later more6).second.whole (kept _ listed))
    rintro times _ ⟨more7, rfl, times_made⟩
    turning [a_is]
    onward difference_makes (State.mk _ _ _ _) (by exact ((divides.later more6).later more7).first.whole (kept _ (kept _ listed))) (by exact times_made _ rfl) (by exact Nat.div_mul_le_self _ _)
    rintro left _ ⟨more8, rfl, left_made⟩
    turning []
    refine (division_makes _ _ _ _).mpr ?_
    turning []
    obtain ⟨-, grown_, grown_is⟩ := divides.grown
    have left_is : worth xs - worth xs / worth ys * worth ys = worth xs % worth ys := by have := Nat.div_add_mod (worth xs) (worth ys); rw [Nat.mul_comm] at this; omega
    rw [left_is] at left_made
    refine ⟨grown_ ++ more6 ++ more7 ++ more8 ++ [Object.record "Division" [("quotient", quotient), ("rest", left)]], by rw [grown_is]; simp only [List.append_assoc], quotient, left, fun before long => ⟨?_, ?_, ?_⟩⟩
    · have sizes := congrArg List.length grown_is
      simp only [List.length_append] at sizes
      simp only [← List.append_assoc]
      rw [List.getElem?_append_right (by simp only [List.length_append]; omega)]
      simp only [List.length_append]
      rw [show objects.length + more5.length + more6.length + more7.length + more8.length - (before.length + grown_.length + more6.length + more7.length + more8.length) = 0 by omega]; rfl
    · simp only [← List.append_assoc]
      exact ((quotient_made (before ++ grown_) (by rw [show objects ++ more5 = state.objects ++ grown_ from grown_is]; simp [long])).later more7).later more8 |>.later _
    · simp only [← List.append_assoc]
      exact (left_made (before ++ grown_ ++ more6 ++ more7) (by rw [show objects ++ more5 = state.objects ++ grown_ from grown_is]; simp [long])).later _
rests_on divided_makes
end Language.Kernel
