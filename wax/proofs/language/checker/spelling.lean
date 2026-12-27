/- A number written as a count is, whatever the literal's limbs are: the kernel spells its size anew and compares. -/
import concluding
import shortcuts
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types : List Term} {s : Site}

/-- Any number divided by one above 0: what is left, never below 0, and how often it goes. -/
theorem parted_any (a : Int) {b : Int} (some_ : 0 < b) : Gives exported (key% "% (int, int) -> int") [.int a, .int b] (.int (a % b)) ∧ Gives exported (key% "÷ (int, int) -> int") [.int a, .int b] (.int (a / b)) := by
  by_cases low : 0 ≤ a
  · exact parted_ints low some_
  have here : ¬ b = 0 := by omega
  have parts := Int.tmod_add_mul_tdiv a b
  have parts' := Int.emod_add_mul_ediv a b
  have rest_low : a.tmod b ≤ 0 := by have := Int.tmod_nonneg b (a := -a) (by omega); rw [Int.neg_tmod] at this; omega
  have rest_high : -b < a.tmod b := by have := Int.tmod_lt_of_pos (-a) some_; rw [Int.neg_tmod] at this; omega
  have goes : if a.tmod b = 0 then a % b = 0 ∧ a / b = a.tdiv b else a % b = a.tmod b + b ∧ a / b = a.tdiv b - 1 := by
    split
    · next is => rw [is] at parts; have : a = b * a.tdiv b := by omega
                 constructor
                 · rw [this]; simp
                 · conv => lhs; rw [this]
                   exact Int.mul_ediv_cancel_left _ here
    · next is =>
      have : a = (a.tmod b + b) + b * (a.tdiv b - 1) := by rw [Int.mul_sub, Int.mul_one]; omega
      constructor
      · conv => lhs; rw [this]
        rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega)
      · conv => lhs; rw [this]
        rw [Int.add_mul_ediv_left _ _ here, Int.ediv_eq_zero_of_lt (by omega) (by omega)]; omega
  have euclid (kept at_positive at_negative : Int) : Gives exported (key% "euclidean (int, int, int, int, int) -> int") [.int (a.tmod b), .int b, .int kept, .int at_positive, .int at_negative] (.int (if a.tmod b = 0 then kept else at_positive)) := by
    generalize a.tmod b = r at *
    word_does [↓(at_least _ _).calls, ↓(above _ _).calls, some_]
    omega
  constructor <;> word_does [↓(same_ints _ _).calls, here, ↓(added _ _).calls, ↓(subtracted _ _).calls, ↓(euclid _ _ _).calls] <;> split at goes <;> simp_all
theorem negated (a : Int) : Gives exported (key% "- (int) -> int") [.int a] (.int (-a)) := by word_does [↓(subtracted _ _).calls]
/-- The size of a number, whichever sign it has. -/
def Shrinking (sign : Int) (n : Nat) (base : State) (rest : Nat) (now : State) : Prop :=
  ∃ low : List Nat, worth low + 1000000000 ^ low.length * rest = n ∧ Bounded low ∧ (rest = 0 → Topped low) ∧ now.read (measuring% "limbs") = some (.object base.objects.length) ∧ now.read (measuring% "rest") = some (.int (sign * rest)) ∧
    now.globals = base.globals ∧ now.world = base.world ∧ now.objects = base.objects ++ [.list (digits low)]
theorem size_either (n : Nat) {sign : Int} (is : sign = 1 ∨ sign = -1) : Gives exported (key% "abs (int) -> int") [.int (sign * n)] (.int n) := by 
  rcases is with rfl | rfl
  · rw [Int.one_mul]; exact size_of n
  · word_does [↓(below _ _).calls, ↓(negated _).calls]; omega
/-! ### Two limbs that may be any numbers -/

/-- The limb at a place, whatever numbers the limbs are, or 0 past them. -/
theorem limb_any {limbs : List Int} {address list : Nat} (index : Nat) (state : State) (record : state.objects[address]? = some (.record "Magnitude" [("limbs", .object list)])) (there : state.objects[list]? = some (.list (limbs.map .int))) :
    Calls exported (key% "limb (Magnitude, int) -> int") [.object address, .int index] state (Right fun value after => after = state ∧ value = .int (limbs.getD index 0)) := by
  have counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) there post
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is record, List.lookup, ↓counts, List.length_map, ↓(below _ _).calls, ↓(placed_from _ (Int.natCast_nonneg index)).calls]
  refine ⟨fun within => ?_, fun past => ?_⟩
  · refine Calls.ends_so (int_list_item (index + 1) (State.mk _ _ _ _) (by exact there)) ?_
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((index : Int) + 1 - 1).toNat = index by omega, List.getElem?_map, List.getElem?_eq_getElem within] at item_at
    cases item_at
    simp [List.getElem?_eq_getElem within]
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt (by omega : ¬ index < limbs.length))]
/-- Limbs with another on top that is no 0 are kept as they are. -/
theorem trimmed_whole {items : List Value} {top : Int} {address : Nat} (some_ : top ≠ 0) (state : State) (there : state.objects[address]? = some (.list (items ++ [.int top]))) :
    Calls exported (key% "trimmed (list<int>) -> Magnitude") [.object address] state (Right fun value after => ∃ more made list, after = { state with objects := state.objects ++ more } ∧ value = .object made ∧
      ∀ before : List Object, before.length = state.objects.length → (before ++ more)[made]? = some (.record "Magnitude" [("limbs", .object list)]) ∧ (before ++ more)[list]? = some (.list (items ++ [.int top]))) := by
  have counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) there post
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓counts, List.length_append]
  refine Meets.loop (fun _ now => now.read (variable% "count" ∈ "trimmed (list<int>) -> Magnitude") = some (.int (items.length + 1)) ∧ now.read (variable% "limbs" ∈ "trimmed (list<int>) -> Magnitude") = some (.object address) ∧
    now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects) ?_ 0 _ ⟨by reads, by reads, rfl, rfl, rfl⟩
  rintro _ ⟨locals, _, _, _⟩ ⟨counted, held, rfl, rfl, rfl⟩
  turning [counted, held, ↓(above _ _).calls, ↓(subtracted _ _).calls, ↓(placed_from _ (Int.natCast_nonneg items.length)).calls]
  onward int_list_item (items.length + 1) (State.mk _ _ _ _) (by exact there)
  rintro item _ ⟨rfl, -, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((items.length : Int) + 1 - 1).toNat = items.length by omega, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at item_at
  cases item_at
  turning [counted, held, ↓(same_ints _ _).calls, some_]
  onward int_list_taken (State.mk _ _ _ _) (by exact there) (n := items.length + 1) (by simp)
  rintro _ _ joined
  obtain ⟨more, list, rfl, rfl, low, listed⟩ := joined.anew
  turning []
  refine (magnitude_makes _ _ _).mpr ?_
  turning []
  rw [List.take_of_length_le (by simp)] at listed
  exact ⟨_, by simp only [List.append_assoc]; rfl, list, fun before long => ⟨by rw [← List.append_assoc, List.getElem?_append_right (by simp [long])]; simp [long], by rw [← List.append_assoc]; exact Language.Kernel.kept _ (listed before long)⟩⟩
/-- What stands before each round of a sum of any limbs and none: the limbs made so far, each in range, and what is carried. -/
def Respelling (xs : List Int) (one two : Value) (state : State) (done : Nat) (now : State) : Prop :=
  ∃ (low : List Nat) (carry : Int), low.length = done ∧ Bounded low ∧
    now.read (adding% "a") = some one ∧ now.read (adding% "b") = some two ∧ now.read (adding% "limbs") = some (.object state.objects.length) ∧ now.read (adding% "carry") = some (.int carry) ∧ now.read (adding% "first·") = some (.int 0) ∧
    now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ++ [.list (digits low)]
/-- Any limbs spelled anew: the size of a whole number, or as many limbs with one more on top. -/
def Respelled (limbs : List Int) (objects : List Object) (value : Value) : Prop := (∃ n, Whole objects n value) ∨ ∃ (low : List Nat) (top : Int) (made list : Nat), low.length = limbs.length ∧ value = .object made ∧
  objects[made]? = some (.record "Magnitude" [("limbs", .object list)]) ∧ objects[list]? = some (.list ((low.map Int.ofNat ++ [top]).map .int))
theorem sum_any {xs : List Int} {a as : Nat} {two : Value} (state : State) (arecord : state.objects[a]? = some (.record "Magnitude" [("limbs", .object as)])) (ahere : state.objects[as]? = some (.list (xs.map .int))) (second : Whole state.objects 0 two) :
    Calls exported (key% "sum (Magnitude, Magnitude) -> Magnitude") [.object a, two] state (Right fun value after => ∃ more, after = { state with objects := state.objects ++ more } ∧ ∀ before : List Object, before.length = state.objects.length → Respelled xs (before ++ more) value) := by
  obtain ⟨ys, ysized, none, ybounded, ytopped⟩ := second
  obtain rfl : ys = [] := by
    by_cases some_limb : ys = []
    · exact some_limb
    · have := worth_least ytopped some_limb; have := Nat.pow_pos (n := ys.length - 1) (show 0 < 1000000000 by decide); omega
  obtain ⟨b, bs, rfl, brecord, bhere, _⟩ := id ysized
  have arecord' := Language.Kernel.kept [.list []] arecord
  have brecord' := Language.Kernel.kept [.list []] brecord
  have ahere' := Language.Kernel.kept [.list []] ahere
  have bhere' : (state.objects ++ [.list []])[bs]? = some (.list (digits [])) := Language.Kernel.kept [.list []] bhere
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is arecord', part_is brecord', List.lookup]
  refine (int_list_count _ (by exact ahere') _).mpr ?_
  straight [part_is brecord', List.lookup]
  refine (int_list_count _ (by exact bhere') _).mpr ?_
  straight [↓(larger_is _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls, digits_count]
  refine Meets.each (Respelling xs (.object a) (.object b) state) xs.length (by simp; try omega) ?_ ?_ ?_
  · rintro done ⟨locals, _, _, _⟩ within ⟨low, carry, length, bounded, a_is, b_is, limbs_is, carry_is, first_is, rfl, rfl, rfl⟩
    turning [read_made, write_made, a_is, b_is, limbs_is, carry_is, first_is, ↓(added _ _).calls, ↓(subtracted _ _).calls]
    onward limb_any done (State.mk _ _ _ _) (by exact Language.Kernel.kept _ arecord) (by exact Language.Kernel.kept _ ahere)
    rintro _ _ ⟨rfl, rfl⟩
    turning [read_made, write_made, b_is, carry_is]
    onward limb_is done (State.mk _ _ _ _) (by exact ysized.later _)
    rintro _ _ ⟨rfl, rfl⟩
    turning [read_made, write_made, limbs_is, carry_is, ↓(added _ _).calls, ↓a_billion.calls]
    refine ((parted_any _ (by decide)).1.calls _ _).mpr ?_
    turning [read_made, write_made, limbs_is]
    generalize hu : xs[done]?.getD 0 + carry = total
    rw [show total % 1000000000 = ((total % 1000000000).toNat : Int) by omega]
    onward int_list_add _ (State.mk _ _ _ _) (by exact (by simp : (state.objects ++ [Object.list (digits low)])[state.objects.length]? = some (.list (digits low))))
    rintro _ _ rfl
    turning [read_made, write_made, State.listed, hu, ↓a_billion.calls]
    refine ((parted_any _ (by decide)).2.calls _ _).mpr ?_
    turning [read_made, write_made]
    exact ⟨⟨low ++ [(total % 1000000000).toNat], total / 1000000000, by simp [length], Bounded.more bounded (by omega), by carried a_is, by carried b_is, by carried limbs_is, by simp [State.read, State.write, lookup_replaced], by carried first_is, rfl, rfl, by rw [objects_still]; simp [digits]⟩, by simp [State.read, lookup_replaced, limitOf]⟩
  · exact ⟨[], 0, rfl, by simp [Bounded], by reads [State.counting], by reads [State.counting], by reads [State.counting], by reads [State.counting], by reads [State.counting], rfl, rfl, rfl⟩
  · rintro ⟨locals, _, _, _⟩ ⟨low, carry, length, bounded, a_is, b_is, limbs_is, carry_is, first_is, rfl, rfl, rfl⟩
    turning [limbs_is, carry_is]
    onward int_list_joined (State.mk _ _ _ _) (by exact Language.Kernel.kept _ (by simp : (state.objects ++ [Object.list (digits low)])[state.objects.length]? = some (.list (digits low)))) (others := [Value.int carry]) (by simp)
    rintro value _ joined
    obtain ⟨more, list, after, rfl, -, listed⟩ := joined.anew
    subst after
    turning []
    by_cases some_ : carry = 0
    · subst some_
      rw [show digits low ++ [Value.int 0] = digits (low ++ [0]) by simp [digits]] at listed
      onward trimmed_makes (limbs := low ++ [0]) (address := list) (State.mk _ _ _ _) (by exact listed _ rfl) (Bounded.more bounded (by omega))
      rintro value _ ⟨others, rfl, whole⟩
      turning []
      exact ⟨_, by simp only [List.append_assoc]; rfl, fun before long => .inl ⟨_, by
        have := whole (before ++ [Object.list (digits low)] ++ [Object.list [Value.int 0]] ++ more) (by simp [long])
        simpa only [List.append_assoc] using this⟩⟩
    · onward trimmed_whole some_ (State.mk _ _ _ _) (by exact listed _ rfl)
      rintro value _ ⟨others, made, list, rfl, rfl, both⟩
      turning []
      exact ⟨_, by simp only [List.append_assoc]; rfl, fun before long => by
        obtain ⟨record, there⟩ := both (before ++ [Object.list (digits low)] ++ [Object.list [Value.int carry]] ++ more) (by simp [long])
        simp only [List.append_assoc] at record there
        exact .inr ⟨low, carry, made, list, length, rfl, by simpa only [List.append_assoc] using record, by simpa [digits, Function.comp_def] using there⟩⟩
theorem magnitude_either {sign : Int} (is : sign = 1 ∨ sign = -1) (n : Nat) (state : State) : Calls exported (key% "magnitude (int) -> Magnitude") [.int (sign * n)] state (Sizes state n) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  refine Meets.loop (Shrinking sign n state) ?_ n _ ⟨[], by simp [worth], by simp [Bounded], by simp [Topped], by reads, by reads, rfl, rfl, rfl⟩
  rintro rest ⟨locals, _, _, _⟩ ⟨low, same, bounded, topped, limbs_is, rest_is, rfl, rfl, rfl⟩
  have limbs_still (objects : List Object) : (State.mk locals state.globals objects state.world).read (measuring% "limbs") = some (.object state.objects.length) := limbs_is
  have rest_still (objects : List Object) : (State.mk locals state.globals objects state.world).read (measuring% "rest") = some (.int (sign * rest)) := rest_is
  have parted (a : Int) := parted_any a (b := 1000000000) (by decide)
  have some_sign : ¬ sign = 0 := by omega
  by_cases some_ : rest = 0
  case' neg =>
    turning [limbs_is, rest_is, some_, some_sign, ↓(unlike_ints _ _).calls, ↓a_billion.calls]
    refine ((parted _).1.calls _ _).mpr ?_
    turning [read_made, write_made, locals_read, limbs_is, rest_is, ↓(below _ _).calls, ↓(unlike_ints _ _).calls, ↓a_billion.calls, ↓(subtracted _ _).calls]
    have toward : ∀ part : Int, (sign * rest < 0 ∧ ¬ sign * rest % 1000000000 = 0 ∧ part = sign * rest % 1000000000 - 1000000000) ∨ ((0 ≤ sign * rest ∨ sign * rest % 1000000000 = 0) ∧ part = sign * rest % 1000000000) → part = sign * (rest % 1000000000 : Nat) := by
      intro part; rcases is with rfl | rfl <;> omega
    refine ⟨fun below_ => ⟨fun some_part => ?_, fun no_part => ?_⟩, fun above_ => ?_⟩
    case' refine_1 => rw [toward _ (.inl ⟨below_, some_part, rfl⟩)]
    case' refine_2 => rw [toward _ (.inr ⟨.inr no_part, rfl⟩)]
    case' refine_3 => rw [toward _ (.inr ⟨.inl (by omega), rfl⟩)]
    all_goals
      refine ((size_either _ is).calls _ _).mpr ?_
      turning [read_made, write_made, locals_read, limbs_is, rest_is]
      rw [show ((rest : Int) % 1000000000) = ((rest % 1000000000 : Nat) : Int) by simp]
      onward int_list_add _ (State.mk _ _ _ _) (by exact (by simp : (state.objects ++ [Object.list (digits low)])[state.objects.length]? = some (.list (digits low))))
      rintro _ _ rfl
      turning [read_made, write_made, locals_read, State.listed, limbs_still, rest_still, ↓(subtracted _ _).calls, ↓a_billion.calls]
      refine ((parted _).2.calls _ _).mpr ?_
      turning [read_made, write_made, locals_read]
      have parts := Nat.div_add_mod rest 1000000000
      refine ⟨rest / 1000000000, by omega, low ++ [rest % 1000000000], ?_, Bounded.more bounded (by omega), fun none limb is => ?_, by carried limbs_is, ?_, rfl, rfl, by simp [digits, State.write]⟩
      · rw [worth_more, List.length_append, List.length_singleton, Nat.pow_succ, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
        simp only [worth, Nat.mul_zero, Nat.add_zero]
        rw [Nat.add_comm (rest % _), parts, same]
      · simp at is; omega
      · have fewer : (sign * rest - sign * (rest % 1000000000 : Nat)) / 1000000000 = sign * (rest / 1000000000 : Nat) := by rcases is with rfl | rfl <;> omega
        simpa [State.read, State.write, lookup_replaced] using fewer
  · subst some_
    turning [limbs_is, rest_is, ↓(unlike_ints _ _).calls]
    refine (magnitude_makes _ _ _).mpr ?_
    turning []
    exact ⟨_, by simp only [List.append_assoc]; rfl, fun before long => ⟨low, ⟨_, state.objects.length, rfl, by simp [← long], by simp [Listed, ← long], trivial⟩, by simpa using same, bounded, topped rfl⟩⟩
/-! ### Its literal -/

/-- Any limbs as an int: some number. -/
theorem whole_any {limbs : List Int} {address list : Nat} (state : State) (record : state.objects[address]? = some (.record "Magnitude" [("limbs", .object list)])) (there : state.objects[list]? = some (.list (limbs.map .int))) :
    Calls exported (key% "whole (Magnitude) -> int") [.object address] state (Grows state fun _ result => ∃ value, result = .int value) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is record, List.lookup]
  onward int_list_reversed (State.mk _ _ _ _) (by exact there)
  rintro _ _ ⟨more, turned, rfl, rfl, -, there⟩
  straight []
  rw [← List.map_reverse] at there
  have folded := fun locals => int_list_folded (state := State.mk locals state.globals (state.objects ++ more) state.world) (key := key% "λ (fn λ, int, int) -> int" ∈ "whole (Magnitude) -> int") (held := []) (fun done => (limbs.reverse.take done).foldl (fun value limb => value * 1000000000 + limb) 0) (by exact there) ?_
  · refine (folded _).ends_so ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨more, rfl, _, rfl⟩
  · intro done item is now _
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [↓a_billion.calls, ↓(multiplied _ _).calls, ↓(added _ _).calls]
    rw [List.take_add_one, is, List.foldl_append]; rfl
/-- The literal of limbs that are no count's: a numeral, or those limbs. -/
theorem count_literal_any {limbs : List Int} {address list : Nat} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (record : (s.seen state.objects)[address]? = some (.record "Magnitude" [("limbs", .object list)]))
    (there : (s.seen state.objects)[list]? = some (.list (limbs.map .int))) :
    Calls exported (key% "count_literal (Magnitude) -> Term") [.object address] state (Comes world types s state fun _ objects value => ∃ literal, Held objects literal value ∧ ((∃ number, literal = .numeral number) ∨ literal = .large limbs)) := by
  obtain ⟨largest, kept_there, most⟩ := h.constants.largest
  have kept_ : ∀ locals post, Calls exported (key% "LARGEST_MAGNITUDE () -> Magnitude") [] (State.mk locals state.globals state.objects state.world) post ↔ post (.value largest) (State.mk locals state.globals state.objects state.world) := fun locals post => by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    straight [shares, kept_there]
  obtain ⟨parts, ⟨most_at, most_list, rfl, most_record, most_there, -⟩, -, -, -⟩ := most
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓kept_]
  onward (compared_is (right := parts.map Int.ofNat) (State.mk _ _ _ _) (by exact hide_sees record (by nofun)) (by exact hide_sees most_record (by nofun)) (by exact hide_sees there (by nofun)) (by exact hide_sees (by simpa [Listed, digits, Function.comp_def] using most_there) (by nofun))).fresh
  rintro _ _ ⟨more, rfl, order, rfl, -⟩
  have since := h.beside more
  have record := since.sees record (by nofun)
  have there := since.sees there (by nofun)
  straight [↓(at_most _ _).calls]
  refine ⟨fun low => ?_, fun high => ?_⟩
  · onward whole_any (State.mk _ _ _ _) (by exact hide_sees record (by nofun)) (by exact hide_sees there (by nofun))
    rintro _ _ ⟨more', rfl, number, rfl⟩
    straight []
    have since := since.then (since.stands.beside more')
    ending numeral_comes number (state := State.mk _ _ _ _) (by exact since.stands)
    rintro value _ ⟨types1, objects1, rfl, since1, held⟩
    exact ⟨types1, _, rfl, since.then since1, _, held, .inl ⟨_, rfl⟩⟩
  · ending large_any (state := State.mk _ _ _ _) (by exact since.stands) (by exact record) (by exact there)
    rintro value _ ⟨types1, objects1, rfl, since1, held⟩
    exact ⟨types1, _, rfl, since.then since1, _, held, .inr rfl⟩
/-- A size a term's literal is spelled from: a count's, or one no literal of the term comes from. -/
def Spells (term : Term) (objects : List Object) (value : Value) : Prop := (∃ n, Whole objects n value) ∨ ∃ limbs address list, value = .object address ∧ objects[address]? = some (.record "Magnitude" [("limbs", .object list)]) ∧ objects[list]? = some (.list (limbs.map .int)) ∧
  term ≠ .large limbs ∧ ∀ number, term ≠ .numeral number
theorem spelled_comes {term : Term} {value : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (is : Spells term (s.seen state.objects) value) :
    Calls exported (key% "count_literal (Magnitude) -> Term") [value] state (Comes world types s state fun _ objects value => ∃ literal, Held objects literal value ∧ (literal = term → (∃ n, term.count = some n) ∧ ∀ world types, Fit world types 0 term)) := by
  rcases is with ⟨n, whole⟩ | ⟨limbs, address, list, rfl, record, there, unlike, unlike'⟩
  · refine (count_literal_comes h shares whole).then ?_
    rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
    obtain ⟨types1, objects1, rfl, since1, literal, held, count, fits⟩ := given
    exact ⟨types1, _, rfl, since1, literal, held, fun is => is ▸ ⟨⟨n, count⟩, fits⟩⟩
  · refine (count_literal_any h shares record there).then ?_
    rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
    obtain ⟨types1, objects1, rfl, since1, literal, held, ⟨number, rfl⟩ | rfl⟩ := given
    · exact ⟨types1, _, rfl, since1, _, held, fun is => absurd is.symm (unlike' _)⟩
    · exact ⟨types1, _, rfl, since1, _, held, fun is => absurd is.symm unlike⟩
/-- A literal is of the number type, and is the one literal of its count. -/
theorem numeral_rule_comes (whole : world.Whole) (depth : Nat) {term : Term} {x : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (hx : Held (s.seen state.objects) term x)
    (literal : (∃ number, term = .numeral number) ∨ ∃ limbs, term = .large limbs) :
    Calls (checking depth) (key% "numeral_rule (Checker, Term) -> Checked") [.object s.checker, x] state (Comes world types s state (Judgement world term)) := by
  obtain ⟨nought, zero_kept, zero⟩ := h.constants.none
  rw [← shares] at zero_kept
  have spelled : ∀ locals, Calls exported (key% "whole_of (Term) -> Magnitude?") [x] (State.mk locals state.globals state.objects state.world) (Comes world types s (State.mk locals state.globals state.objects state.world) fun _ objects value =>
      ∃ address, value = .object address ∧ ((∃ n, Whole objects n value) ∨ ∃ limbs list, term = .large limbs ∧ objects[address]? = some (.record "Magnitude" [("limbs", .object list)]) ∧ objects[list]? = some (.list (limbs.map .int)))) := fun locals => by
    obtain ⟨shape, shaped, reads⟩ := hx.sight hide_sees
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    rcases literal with ⟨number, rfl⟩ | ⟨limbs, rfl⟩
    · obtain rfl := shaped
      straight [reads]
      obtain ⟨sign, is, same⟩ : ∃ sign : Int, (sign = 1 ∨ sign = -1) ∧ number = sign * number.natAbs := by
        rcases Int.natAbs_eq number with is | is
        · exact ⟨1, .inl rfl, by omega⟩
        · exact ⟨-1, .inr rfl, by omega⟩
      rw [same]
      ending sized_comes (state := State.mk _ _ _ _) (by exact h) (magnitude_either is number.natAbs _)
      rintro value _ ⟨types1, objects1, rfl, since1, held1⟩
      obtain ⟨_, ⟨address, _, rfl, _⟩, _⟩ := id held1
      exact ⟨types1, _, rfl, since1, address, rfl, .inl ⟨_, held1⟩⟩
    · obtain ⟨number, list, rfl, record, there⟩ := shaped
      straight [reads]
      exact ⟨⟨types, .here h⟩, .inr ⟨list, record, there⟩⟩
  have placed (value : Value) : Gives exported (key% "by_method (Numbers) -> Numbers") [value] value := by word_does []
  have kept_ (value : Value) : Gives exported (key% "in_place (Numbers) -> Numbers") [value] value := by word_does []
  refine Calls.right (function := function% "numeral_rule (Checker, Term) -> Checked") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward spelled _
  rintro _ _ ⟨types1, objects1, rfl, since1, address, rfl, either⟩
  straight [↓(size_forced _).calls, zero_kept]
  have zero := zero.seen since1.sees
  have summed : ∀ locals, Calls exported (key% "sum (Magnitude, Magnitude) -> Magnitude") [.object address, nought] (State.mk locals state.globals objects1 state.world) (Comes world types1 s (State.mk locals state.globals objects1 state.world) fun _ objects value => Spells term objects value) := fun locals => by
    rcases either with ⟨n, size⟩ | ⟨limbs, list, rfl, record, there⟩
    · refine (sized_comes (state := State.mk _ _ _ _) (by exact since1.stands) (sum_makes _ (by exact size.seen hide_sees) (by exact zero.seen hide_sees))).then ?_
      rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
      obtain ⟨types2, objects2, rfl, since2, held⟩ := given
      exact ⟨types2, _, rfl, since2, .inl ⟨_, held⟩⟩
    · refine (sum_any _ (by exact hide_sees record (by nofun)) (by exact hide_sees there (by nofun)) (by exact zero.seen hide_sees)).then ?_
      rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
      obtain ⟨more, rfl, is⟩ := given
      have sees : Sees (s.seen objects1 ++ more) (s.seen (objects1 ++ more)) := since1.stands.seen_more more
      refine ⟨types1, _, rfl, since1.stands.beside more, ?_⟩
      rcases is (s.seen objects1) (by simp [Site.seen, hide]) with ⟨n, size⟩ | ⟨low, top, made, list', long, rfl, record', there'⟩
      · exact .inl ⟨n, size.seen sees⟩
      · refine .inr ⟨_, made, list', rfl, sees record' (by nofun), sees there' (by nofun), fun is => ?_, nofun⟩
        injection is with is
        have := congrArg List.length is
        simp at this; omega
  onward summed _
  rintro m _ ⟨types2, objects2, rfl, since2, spells⟩
  straight []
  onward spelled_comes (state := State.mk _ _ _ _) (by exact since2.stands) (by exact shares) (by exact spells)
  rintro z _ ⟨types3, objects3, rfl, since3, literal, held, counts⟩
  straight []
  have since := since1.then (since2.then since3)
  onward same_comes (state := State.mk _ _ _ _) (by exact since3.stands) (by exact held) (by exact hx.seen since.sees)
  rintro _ _ ⟨types4, objects4, rfl, since4, yes, rfl, means⟩
  have since := since.then since4
  cases yes
  case false =>
    straight [↓(inverted _).calls]
    exact ⟨refused_never (by rfl), by easily⟩
  obtain ⟨⟨n, count⟩, fits⟩ := counts (means rfl)
  have fits := fits world types4
  have hx := hx.seen since.sees
  obtain ⟨steps, budget, depth_, fields⟩ := since4.stands.reads
  obtain ⟨address, words, log, items, environment_is, environment, -, -, -, ⟨literals, numbers, quotients, literals_is, numbers_is, -, speaks, speaks', -⟩, -⟩ := since4.stands.tells
  have part := part_is (environment _ since4.stands.shows)
  have concludes {type : Term} {y : Value} (known : world.number = some type) (hy : Held (s.seen objects4) type y) (locals : List (String × Value)) := concluded_comes (state := State.mk locals state.globals objects4 state.world) since4.stands hx hy (.number count known) fits ((whole.literals _ (.inl known)).anywhere types4)
  rcases speaks' with ⟨rfl, -⟩ | ⟨counting, -, known, record, _, _, _, _, rfl, there, ⟨number, number_at, held⟩, -⟩
  · rcases speaks with rfl | ⟨record, number, _, _, _, _, _, _, _, _, _, rfl, there, held, -, -, -, known, -⟩
    · straight [↓(inverted _).calls, fields, Site.fields, List.lookup, environment_is, part, literals_is, numbers_is, ↓(counts_missing (.inl ⟨rfl, rfl⟩)).calls, ↓literals_absent.calls]
      exact ⟨refused_never (by rfl), by easily⟩
    · straight [↓(inverted _).calls, fields, Site.fields, List.lookup, environment_is, part, literals_is, numbers_is, ↓(counts_missing (.inl ⟨rfl, rfl⟩)).calls, ↓(literals_there _).calls, part_is (hide_sees there (by nofun))]
      onward concludes (known rfl) held _
      rintro value _ ⟨types5, objects5, rfl, since5, judged⟩
      straight []
      exact ⟨types5, since.then since5, judged⟩
  · straight [↓(inverted _).calls, fields, Site.fields, List.lookup, environment_is, part, literals_is, numbers_is, ↓(counts_missing (.inr ⟨⟨record, rfl⟩, rfl⟩)).calls, ↓(placed _).calls, ↓(kept_ _).calls, part_is (there _ since4.stands.shows), number_at]
    onward concludes known held _
    rintro value _ ⟨types5, objects5, rfl, since5, judged⟩
    straight []
    exact ⟨types5, since.then since5, judged⟩
rests_on numeral_rule_comes
end Language.Kernel
