/- The library's long division of two big sizes: its loop over the number divided, and its two results. -/
import divisions
import tells
import memories
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

macro "dividing% " name:str : term => `(variable% $name ∈ "divided (Magnitude, Magnitude) -> Division")
/-- An object that is there whatever the changing list holds. -/
def Unchanged (changing : Nat) (objects : List Object) (place : Nat) (object : Object) : Prop := ∀ items : List Value, (objects.set changing (.list items))[place]? = some object
theorem Unchanged.later {changing place : Nat} {objects : List Object} {object : Object} (more : List Object) (low : changing < objects.length) (h : Unchanged changing objects place object) : Unchanged changing (objects ++ more) place object := fun items => by
  rw [List.set_append_left _ _ low]; exact kept _ (h items)
theorem Unchanged.changed {changing place : Nat} {objects : List Object} {object : Object} (items : List Value) (h : Unchanged changing objects place object) : Unchanged changing (objects.set changing (.list items)) place object := fun again => by
  rw [List.set_set]; exact h again
theorem Unchanged.here {changing place : Nat} {objects : List Object} {object : Object} {items : List Value} (h : Unchanged changing objects place object) (there : objects[changing]? = some (.list items)) : objects[place]? = some object := by
  obtain ⟨low, is⟩ := List.getElem?_eq_some_iff.mp there
  have := h items
  rwa [← is, List.set_getElem_self] at this
theorem Unchanged.of {changing place : Nat} {objects : List Object} {object : Object} (there : objects[place]? = some object) (apart : place ≠ changing) : Unchanged changing objects place object := fun items => by
  rwa [List.getElem?_set_ne apart.symm]
/-- What stands all through a division while the list of its quotient's limbs grows. -/
structure Divides (changing held x y scaled divisor list : Nat) (limbs parts : List Nat) (one two : Value) (base objects : List Object) : Prop where
  past : changing < objects.length
  first : Firm changing objects x one
  second : Firm changing objects y two
  whole : Firm changing objects scaled (.object divisor)
  record : Unchanged changing objects divisor (.record "Magnitude" [("limbs", .object list)])
  parts : Unchanged changing objects list (.list (digits parts))
  held : Unchanged changing objects held (.list (digits limbs.reverse))
  grown : base.length ≤ changing ∧ ∃ more, objects = base ++ more
section
variable {changing held x y scaled divisor list : Nat} {limbs parts : List Nat} {one two : Value} {base objects : List Object}
theorem Divides.later (more : List Object) (h : Divides changing held x y scaled divisor list limbs parts one two base objects) : Divides changing held x y scaled divisor list limbs parts one two base (objects ++ more) := by
  obtain ⟨past, first, second, whole, record, parts, held, early, others, rfl⟩ := h
  exact ⟨by simp only [List.length_append] at past ⊢; omega, first.later _ past, second.later _ past, whole.later _ past, record.later _ past, parts.later _ past, held.later _ past, early, others ++ more, by simp⟩
theorem Divides.changed (items : List Value) (h : Divides changing held x y scaled divisor list limbs parts one two base objects) : Divides changing held x y scaled divisor list limbs parts one two base (objects.set changing (.list items)) := by
  obtain ⟨past, first, second, whole, record, parts, held, early, others, rfl⟩ := h
  exact ⟨by simpa using past, first.changed _, second.changed _, whole.changed _, record.changed _, parts.changed _, held.changed _, early, _, List.set_append_right _ _ early⟩
end
/-- After so many limbs of the number divided: the quotient's limbs so far, the highest first, and the rest. -/
def Dividing (changing held x y scaled divisor list : Nat) (limbs parts : List Nat) (one two : Value) (base : State) (done : Nat) (now : State) : Prop :=
  ∃ (found : List Nat) (rest : Value), Divides changing held x y scaled divisor list limbs parts one two base.objects now.objects ∧ now.objects[changing]? = some (.list (digits found)) ∧ found.length = done ∧ Bounded found ∧
    worth found.reverse = worth (limbs.drop (limbs.length - done)) / scaled ∧ Firm changing now.objects (worth (limbs.drop (limbs.length - done)) % scaled) rest ∧
    now.read (dividing% "a") = some one ∧ now.read (dividing% "b") = some two ∧ now.read (dividing% "divisor") = some (.object divisor) ∧ now.read (dividing% "top") = some (.int parts.length) ∧ now.read (dividing% "limbs") = some (.object changing) ∧
    now.read (dividing% "held·") = some (.object held) ∧ now.read (dividing% "rest") = some rest ∧ now.globals = base.globals ∧ now.world = base.world
/-- The rest's top limbs over the divisor's top limb guess the quotient's next limb never too low. -/
theorem guess_high {rests divisors : List Nat} (bounded : Bounded rests) (some_top : 0 < divisors.getD (divisors.length - 1) 0) (some_limb : 0 < divisors.length) (few : rests.length ≤ divisors.length + 1) (low : worth rests / worth divisors < 1000000000) :
    worth rests / worth divisors ≤ min ((rests.getD divisors.length 0 * 1000000000 + rests.getD (divisors.length - 1) 0) / divisors.getD (divisors.length - 1) 0) 999999999 := by
  refine Nat.le_min.mpr ⟨?_, by omega⟩
  have most := worth_next divisors (divisors.length - 1)
  rw [show divisors.length - 1 + 1 = divisors.length by omega, List.take_length] at most
  have one := worth_next rests (divisors.length - 1)
  have two := worth_next rests divisors.length
  rw [show divisors.length - 1 + 1 = divisors.length by omega] at one
  rw [List.take_of_length_le few, one] at two
  have small_part := worth_below (bounded.take (divisors.length - 1))
  have length : (rests.take (divisors.length - 1)).length ≤ divisors.length - 1 := by simp; omega
  have small_part := Nat.lt_of_lt_of_le small_part (Nat.pow_le_pow_right (by decide) length)
  have tops : worth rests / 1000000000 ^ (divisors.length - 1) = rests.getD divisors.length 0 * 1000000000 + rests.getD (divisors.length - 1) 0 := by
    have split : 1000000000 ^ divisors.length = 1000000000 ^ (divisors.length - 1) * 1000000000 := by rw [← Nat.pow_succ]; congr 1; omega
    rw [two, split, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt small_part]
    omega
  rw [← tops]
  exact guess_enough (divisor := worth divisors) (Nat.div_mul_le_self _ _) (by rw [Nat.mul_comm]; omega) some_top (Nat.pow_pos (by decide))
rests_on guess_high

/-- While the guess goes down: it is never below the quotient's limb, only new objects are made and only the guess changes. -/
def Guessing (least : Nat) (from_ : State) (guess : Nat) (now : State) : Prop :=
  least ≤ guess ∧ guess ≤ 999999999 ∧ ∃ locals more, now = State.mk locals from_.globals (from_.objects ++ more) from_.world ∧ now.read (dividing% "guess") = some (.int guess) ∧ ∀ other, other ≠ dividing% "guess" → now.read other = from_.read other
/-- A variable reads the same whatever the objects are. -/
theorem reads_still {locals globals : List (String × Value)} {objects : List Object} {world : Host.World} {key : String} {value : Option Value} (is : (State.mk locals globals objects world).read key = value) (others : List Object) : (State.mk locals globals others world).read key = value := is
/-- Goes past a call by what it gives, where what follows is asked for. -/
macro "towards " call:term : tactic => `(tactic| (refine Calls.go $call ?_ ?_; · (easily; assumption)))
theorem least_cast (a b : Nat) : min (a : Int) (b : Int) = (min a b : Nat) := by omega
theorem guess_cast (hi lo td : Nat) : min (((hi : Int) * 1000000000 + lo) / td) 999999999 = ((min ((hi * 1000000000 + lo) / td) 999999999 : Nat) : Int) := by
  have := least_cast ((hi * 1000000000 + lo) / td) 999999999
  simpa using this
/-- The loop that lowers the guess, as the source has it. -/
def lowering : Form := .loop (.call (key% "> (int, int) -> bool") [.call (key% "compared (Magnitude, Magnitude) -> int") [.call (key% "product (Magnitude, Magnitude) -> Magnitude") [.name (dividing% "divisor"), .call (key% "magnitude (int) -> Magnitude") [.name (dividing% "guess")]], .name (dividing% "rest")], .number 0])
  (.block [.set (dividing% "guess") (.call (key% "- (int, int) -> int") [.name (dividing% "guess"), .number 1])])
/-- It ends at the quotient's limb. -/
theorem guess_found {changing scaled rest guess : Nat} {divisor resting : Value} {items : List Value} {post : Post} (begun state : State) (smooth : post.easy) (some_divisor : 0 < scaled)
    (listed : begun.objects[changing]? = some (.list items)) (divides : Firm changing begun.objects scaled divisor) (rests : Firm changing begun.objects rest resting)
    (divisor_is : begun.read (dividing% "divisor") = some divisor) (rest_is : begun.read (dividing% "rest") = some resting) (start : Guessing (rest / scaled) begun guess state)
    (goes : ∀ now, Guessing (rest / scaled) begun (rest / scaled) now → post (.value .nothing) now) : Meets exported lowering state post := by
  refine Meets.loop (Guessing (rest / scaled) begun) ?_ guess state start
  rintro guess _ ⟨enough, within_limb, locals, more, rfl, guess_is, others⟩
  have r_divisor := reads_still ((others (dividing% "divisor") (by simp)).trans divisor_is)
  have r_rest := reads_still ((others (dividing% "rest") (by simp)).trans rest_is)
  have r_guess := reads_still guess_is
  have low := (List.getElem?_eq_some_iff.mp listed).1
  have low1 : changing < (begun.objects ++ more).length := by simp only [List.length_append]; omega
  turning [r_divisor, r_guess]
  towards magnitude_counted guess (State.mk _ _ _ _)
  rintro guessed _ ⟨more1, rfl, guessed_made⟩
  have low2 : changing < (begun.objects ++ more ++ more1).length := by simp only [List.length_append]; omega
  turning [r_divisor, r_guess]
  towards product_makes (State.mk _ _ _ _) (by exact ((divides.later more low).later more1 low1).whole (kept _ (kept _ listed))) (by exact guessed_made _ rfl)
  rintro times _ ⟨more2, rfl, times_made⟩
  turning [r_rest]
  towards sizes_compared (State.mk _ _ _ _) (by exact times_made _ rfl) (by exact (((rests.later more low).later more1 low1).later more2 low2).whole (kept _ (kept _ (kept _ listed))))
  rintro _ _ ⟨rfl, rfl⟩
  turning [↓(above _ _).calls]
  refine ⟨fun more_ => ?_, fun done => ?_⟩
  · have past : rest < scaled * guess := by unfold standing at more_; split at more_ <;> (try split at more_) <;> omega
    have past : rest / scaled < guess := (Nat.div_lt_iff_lt_mul some_divisor).mpr (by rwa [Nat.mul_comm])
    have some_guess : 0 < guess := Nat.lt_of_le_of_lt (Nat.zero_le _) past
    turning [r_guess, ↓(subtracted _ _).calls]
    exact ⟨guess - 1, by omega, by omega, by omega, _, _, by simp only [List.append_assoc]; rfl, by simp only [State.read, State.write, lookup_replaced, ite_true]; congr 2; omega, fun other differs => by have := others other differs; simpa [State.read, State.write, lookup_replaced, differs] using this⟩
  · have within : scaled * guess ≤ rest := by unfold standing at done; split at done <;> (try split at done) <;> omega
    have within : guess ≤ rest / scaled := (Nat.le_div_iff_mul_le some_divisor).mpr (by rwa [Nat.mul_comm])
    obtain rfl : guess = rest / scaled := by omega
    exact goes _ ⟨enough, within_limb, _, _, by simp only [List.append_assoc]; rfl, guess_is, others⟩
rests_on guess_found
end Language.Kernel
