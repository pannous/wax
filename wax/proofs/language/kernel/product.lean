/- The product of the library's big sizes (wax/kernel/magnitude.wax), limb by limb, in the machine's words alone. -/
import maps
namespace Language.Kernel.Runtime
open Language.Forms
set_option maxRecDepth 100000

/-! ### A limb written in the middle -/
theorem _root_.Language.Kernel.Bounded.set {limbs : List Nat} (h : Bounded limbs) (place : Nat) {limb : Nat} (low : limb < 1000000000) : Bounded (limbs.set place limb) := by
  intro l is; rcases List.mem_or_eq_of_mem_set is with is | rfl
  · exact h l is
  · exact low
theorem digits_set {limbs : List Nat} {place limb : Nat} : (digits limbs).set place (.int limb) = digits (limbs.set place limb) := by simp [digits, List.map_set]
theorem worth_set {limbs : List Nat} : ∀ {place : Nat} (within : place < limbs.length) (limb : Nat), worth (limbs.set place limb) + 1000000000 ^ place * limbs[place] = worth limbs + 1000000000 ^ place * limb := by
  induction limbs with
  | nil => intro place within; simp at within
  | cons first limbs ih =>
    intro place within limb
    cases place with
    | zero => simp [worth]; omega
    | succ place =>
      have := ih (place := place) (by simpa using within) limb
      simp only [List.set_cons_succ, worth, List.getElem_cons_succ, Nat.pow_succ]
      have := congrArg (1000000000 * ·) this
      simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 1000000000 (1000000000 ^ place)] at this
      omega
theorem worth_zeros (count : Nat) : worth (List.replicate count 0) = 0 := by induction count <;> simp_all [List.replicate_succ, worth]
section
variable {address : Nat} {state : State} {post : Post}
/-- Writing a limb at a position, counted from 1. -/
theorem set_does (limbs : List Nat) (few : limbs.length < 2 ^ 30) (there : state.objects[address]? = some (.list (digits limbs))) {a b : Int} (h : 1 ≤ a ∧ a ≤ limbs.length ∧ 0 ≤ b ∧ b < 1000000000) :
    Calls inWords (key% "set (int, list<int>, int) -> ø") [.int b, .object address, .int a] state post ↔ post (.value .nothing) ⟨state.locals, state.globals, state.objects.set address (.list (digits (limbs.set (a - 1).toNat b.toNat))), state.world⟩ := by
  obtain ⟨limb, rfl⟩ : ∃ limb : Nat, b = limb := ⟨b.toNat, by omega⟩
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  limbs_do []
  simp [Program.operate, Program.outgrown, State.outgrown, inside, State.operate, State.items, there, ← digits_set, digits_count, leastUnsaidLength,
    show ¬ 1073741824 ≤ limbs.length by omega, show ¬ (1 ≤ a → (limbs.length : Int) ≤ a - 1) by omega, called]
end

/-! ### The numbers of a round -/
/-- One limb of one row: with what stood there and the carry, the limb written and the new carry say the same. -/
theorem column_step {limbs : List Nat} {place column row before : Nat} {x y w carry : Nat} (within : place < limbs.length) (is : place = row + column)
    (same : worth limbs + 1000000000 ^ place * carry = before + 1000000000 ^ row * (x * w)) :
    worth (limbs.set place ((x * y + limbs[place] + carry) % 1000000000)) + 1000000000 ^ (place + 1) * ((x * y + limbs[place] + carry) / 1000000000) = before + 1000000000 ^ row * (x * (w + 1000000000 ^ column * y)) := by
  have written := worth_set within ((x * y + limbs[place] + carry) % 1000000000)
  have whole := congrArg (1000000000 ^ place * ·) (Nat.mod_add_div (x * y + limbs[place] + carry) 1000000000)
  have power : 1000000000 ^ row * (x * (1000000000 ^ column * y)) = 1000000000 ^ place * (x * y) := by rw [is, Nat.pow_add]; ac_rfl
  simp only [Nat.mul_add, power, Nat.pow_succ, Nat.mul_assoc] at *
  omega
/-- A row's last carry goes to a place that held nothing. -/
theorem row_end {limbs : List Nat} {place row before : Nat} {x w carry above : Nat} (within : place < limbs.length) (nothing : limbs[place] = 0) (is : before = above * w)
    (same : worth limbs + 1000000000 ^ place * carry = before + 1000000000 ^ row * (x * w)) : worth (limbs.set place carry) = (above + 1000000000 ^ row * x) * w := by
  have written := worth_set within carry
  rw [nothing, Nat.mul_zero] at written
  rw [Nat.add_mul, Nat.mul_assoc, ← is]; omega
/-- The product of two limbs. -/
theorem limbs_product {x y : Nat} (one : x < 1000000000) (two : y < 1000000000) : x * y ≤ 999999998000000001 :=
  Nat.le_trans (Nat.mul_le_mul (Nat.le_sub_one_of_lt one) (Nat.le_sub_one_of_lt two)) (by decide)
/-! ### The product -/
theorem replicated {first : Int} {count : Nat} : numbers ((onward first count).map fun _ => 0) = digits (List.replicate count 0) := by
  apply List.ext_getElem <;> simp [numbers, onward, digits]
/-- What a round of either loop finds: the two numbers, the limbs, in the one list this call made. -/
def Multiplying (length : Nat) (a b out : Nat) (globals : List (String × Value)) (world : Host.World) (made : List Object) (limbs : List Nat) (above : Nat) (now : State) : Prop :=
  limbs.length = length ∧ Bounded limbs ∧ (∀ place (within : place < limbs.length), above ≤ place → limbs[place] = 0) ∧
    now.read (variable% "a" ∈ "product (Magnitude, Magnitude) -> Magnitude") = some (.object a) ∧ now.read (variable% "b" ∈ "product (Magnitude, Magnitude) -> Magnitude") = some (.object b) ∧ now.read (variable% "limbs" ∈ "product (Magnitude, Magnitude) -> Magnitude") = some (.object out) ∧ now.read (variable% "first·" 1 ∈ "product (Magnitude, Magnitude) -> Magnitude") = some (.int 0) ∧
    now.globals = globals ∧ now.world = world ∧ now.objects = made.set out (.list (digits limbs))
/-- Before each row: the product of the rows so far. -/
def Rows (xs ys : List Nat) (a b out : Nat) (globals : List (String × Value)) (world : Host.World) (made : List Object) (done : Nat) (now : State) : Prop :=
  ∃ limbs, Multiplying (xs.length + ys.length) a b out globals world made limbs (done + ys.length) now ∧ worth limbs = worth (xs.take done) * worth ys
/-- Before each limb of a row: with the carry, the rows so far and what this one has. -/
def Columns (xs ys : List Nat) (a b out : Nat) (globals : List (String × Value)) (world : Host.World) (made : List Object) (row : Nat) (outer : State) (done : Nat) (now : State) : Prop :=
  ∃ limbs carry, Multiplying (xs.length + ys.length) a b out globals world made limbs (row + ys.length) now ∧ carry < 1000000000 ∧
    worth limbs + 1000000000 ^ (row + done) * carry = worth (xs.take row) * worth ys + 1000000000 ^ row * (xs.getD row 0 * worth (ys.take done)) ∧
    now.read (variable% "i" ∈ "product (Magnitude, Magnitude) -> Magnitude") = some (.int row) ∧ now.read (variable% "carry" ∈ "product (Magnitude, Magnitude) -> Magnitude") = some (.int carry) ∧ now.read (variable% "first·" 2 ∈ "product (Magnitude, Magnitude) -> Magnitude") = some (.int 0) ∧
    now.read (variable% "at·" 1 ∈ "product (Magnitude, Magnitude) -> Magnitude") = some (.int (row + 1)) ∧ now.read (limitOf (variable% "at·" 1 ∈ "product (Magnitude, Magnitude) -> Magnitude")) = outer.read (limitOf (variable% "at·" 1 ∈ "product (Magnitude, Magnitude) -> Magnitude"))
set_option maxHeartbeats 2000000 in
/-- The product of two sizes, row by row. -/
theorem product_is {x y : Nat} {one two : Value} {state : State} (first : Whole state.objects x one) (second : Whole state.objects y two) (xfits : Fits x) (yfits : Fits y) :
    Calls inWords (key% "product (Magnitude, Magnitude) -> Magnitude") [one, two] state (Gets state (x * y)) := by
  obtain ⟨xs, xsized, rfl, xbounded, xtopped⟩ := first
  obtain ⟨ys, ysized, rfl, ybounded, ytopped⟩ := second
  have xfew := fits_few xtopped xfits
  have yfew := fits_few ytopped yfits
  have xshort : xs.length < 2 ^ 31 := by omega
  have yshort : ys.length < 2 ^ 31 := by omega
  obtain ⟨a, as, rfl, arecord, ahere, _⟩ := id xsized
  obtain ⟨b, bs, rfl, brecord, bhere, _⟩ := id ysized
  unfold Listed at ahere bhere
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  limbs_do [State.part, Object.fields, arecord, ahere, brecord, bhere, ↓limbs_count xs xshort, ↓limbs_count ys yshort, ↓range_does]
  refine (range_listed (first := 0) (last := xs.length + ys.length - 1) (count := xs.length + ys.length) (by simp) (by omega) (by omega) (by omega) (by omega)).new ?_
  rintro _ more ⟨places, rfl, _, listed⟩
  have zero (now : State) (item : Int) (post : Post) : Calls inWords (key% "λ (fn λ, int) -> int" ∈ "product (Magnitude, Magnitude) -> Magnitude") [.int item] now post [] ↔ post (.value (.int 0)) now := by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    limbs_do []
  limbs_do []
  refine (mapped (fun _ => 0) listed (by simp [onward]; omega) (by simp [onward]; intro place _; exact small) (fun item _ more now post _ => zero now item post)).new ?_
  rintro _ rest ⟨out, rfl, after, made⟩
  rw [replicated] at made
  have grown : ∃ all, all = state.objects ++ ([.record "Range" [("from", .int 0), ("last", .int (xs.length + ys.length - 1))]] ++ more ++ rest) := ⟨_, rfl⟩
  obtain ⟨all, grown⟩ := grown
  simp only [List.append_assoc] at made after grown ⊢
  rw [← grown] at made ⊢
  have late : state.objects.length ≤ out := by simp at after; omega
  have within := (List.getElem?_eq_some_iff.mp made).1
  -- what the two numbers are made of stands whatever the new list holds
  have stands {place : Nat} {object : Object} {now : State} {limbs : List Nat} (there : state.objects[place]? = some object) (is : now.objects = all.set out (.list (digits limbs))) : now.objects[place]? = some object := by
    have := (List.getElem?_eq_some_iff.mp there).1
    rw [is, List.getElem?_set_ne (by omega), grown]; exact kept _ there
  have arecord' : all[a]? = _ := grown ▸ kept _ arecord
  have ahere' : all[as]? = _ := grown ▸ kept _ ahere
  limbs_do [State.part, Object.fields, arecord', ahere', ↓limbs_count xs xshort]
  refine Meets.count (Rows xs ys a b out state.globals state.world all) xs.length (by omega) (by omega) ?_ ?_ ?_
  · rintro row outer below ⟨limbs, ⟨length, bounded, above, a_is, b_is, limbs_is, first_is, globals, world, objects⟩, same⟩
    have record := stands brecord objects
    have read := stands bhere objects
    limbs_do [State.part, Object.fields, a_is, b_is, first_is, record, read, ↓limbs_count ys yshort]
    refine Meets.count (Columns xs ys a b out state.globals state.world all row outer) ys.length (by omega) (by omega) ?_ ?_ ?_
    · rintro column now inside ⟨limbs, carry, ⟨length, bounded, above, a_is, b_is, limbs_is, first_is, globals, world, objects⟩, low, same, i_is, carry_is, second_is, at_is, limit_is⟩
      have arecord := stands arecord objects
      have ahere := stands ahere objects
      have brecord := stands brecord objects
      have bhere := stands bhere objects
      have there : now.objects[out]? = some (.list (digits limbs)) := by rw [objects]; exact List.getElem?_set_self within
      have short : limbs.length < 2 ^ 30 := by omega
      have place : row + column < limbs.length := by omega
      have one := xbounded _ (List.getElem_mem below)
      have two := ybounded _ (List.getElem_mem inside)
      have three := bounded _ (List.getElem_mem place)
      have most := limbs_product one two
      have most' : (xs[row] : Int) * ys[column] ≤ 999999998000000001 := by rw [← Int.natCast_mul]; omega
      have index : ((row : Int) + column).toNat = row + column := by omega
      have least : (0 : Int) ≤ (xs[row] : Int) * ys[column] := by exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      limbs_do [State.part, Object.fields, a_is, b_is, limbs_is, i_is, carry_is, second_is, arecord, ahere, brecord, bhere, there, index, ↓limb_does xs xbounded xshort, ↓limb_does ys ybounded yshort, ↓limb_does limbs bounded (Nat.lt_trans short (by decide)), ↓set_does limbs short]
      have next := column_step (before := worth (xs.take row) * worth ys) (y := ys[column]) (w := worth (ys.take column)) (x := xs[row]) place rfl (by rw [same]; simp [List.getElem?_eq_getElem below])
      refine ⟨⟨limbs.set (row + column) ((xs[row] * ys[column] + limbs[row + column] + carry) % 1000000000), (xs[row] * ys[column] + limbs[row + column] + carry) / 1000000000,
        ⟨by simp [length], bounded.set _ (Nat.mod_lt _ (by decide)), ?_, by reads [a_is], by reads [b_is], by reads [limbs_is], by reads [first_is], globals, world, ?_⟩, by omega, ?_, by reads [i_is], by reads, by reads [second_is], by reads [at_is], by reads; simpa [limitOf] using limit_is⟩, by reads, by reads⟩
      · intro place there less
        rw [List.getElem_set_ne (by omega)]; exact above place (by simpa using there) less
      · rw [write_objects, objects, List.set_set]
        congr
      · rw [worth_next ys column]
        simpa [List.getElem?_eq_getElem below, List.getElem?_eq_getElem inside, Nat.add_assoc] using next
    · refine ⟨limbs, 0, ⟨length, bounded, fun place within less => above place within (by omega), by reads [State.counting, a_is], by reads [State.counting, b_is], by reads [State.counting, limbs_is], by reads [State.counting, first_is], globals, world, objects⟩, by omega, by simp [same, worth], by reads [State.counting], by reads [State.counting], by reads [State.counting], by reads [State.counting], by reads [State.counting]⟩
    · rintro now ⟨limbs, carry, ⟨length, bounded, above, a_is, b_is, limbs_is, first_is, globals, world, objects⟩, low, same, i_is, carry_is, second_is, at_is, limit_is⟩
      have brecord := stands brecord objects
      have bhere := stands bhere objects
      have there : now.objects[out]? = some (.list (digits limbs)) := by rw [objects]; exact List.getElem?_set_self within
      have short : limbs.length < 2 ^ 30 := by omega
      have place : row + ys.length < limbs.length := by omega
      have index : ((row : Int) + ys.length).toNat = row + ys.length := by omega
      limbs_do [State.part, Object.fields, b_is, limbs_is, i_is, carry_is, brecord, bhere, there, index, ↓limbs_count ys yshort, ↓set_does limbs short]
      rw [List.take_of_length_le (Nat.le_refl _)] at same
      refine ⟨⟨limbs.set (row + ys.length) carry, ⟨by simp [length], bounded.set _ low, ?_, by reads [a_is], by reads [b_is], by reads [limbs_is], by reads [first_is], globals, world, ?_⟩, ?_⟩, by reads [at_is], by reads; simpa [limitOf] using limit_is⟩
      · intro place there less
        rw [List.getElem_set_ne (by omega)]; exact above place (by simpa using there) (by omega)
      · simp [objects]
      · rw [worth_next xs row]
        exact row_end place (above _ place (Nat.le_refl _)) rfl same
  · refine ⟨List.replicate (xs.length + ys.length) 0, ⟨by simp, by simp [Bounded], by simp, by reads [State.counting], by reads [State.counting], by reads [State.counting], by reads [State.counting], rfl, rfl, ?_⟩, by simp [worth, worth_zeros]⟩
    exact (set_same made).symm
  · rintro now ⟨limbs, ⟨length, bounded, above, a_is, b_is, limbs_is, first_is, globals, world, objects⟩, same⟩
    rw [List.take_of_length_le (Nat.le_refl _)] at same
    have there : now.objects[out]? = some (.list (digits limbs)) := by rw [objects]; exact List.getElem?_set_self within
    limbs_do [limbs_is]
    refine (trimmed_is (limbs := limbs) there bounded (by omega)).new ?_
    rintro _ last whole
    rw [same] at whole
    obtain ⟨added, now_is⟩ : ∃ added, now.objects = state.objects ++ added := ⟨_, by rw [objects, grown, List.set_append_right _ _ late]⟩
    refine ⟨nofun, _, added ++ last, rfl, by simp only [now_is, List.append_assoc, globals, world], whole.among fun _ _ after => by simp [now_is] at after; omega⟩
rests_on product_is
end Language.Kernel.Runtime
