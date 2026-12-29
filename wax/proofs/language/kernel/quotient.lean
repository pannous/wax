/- Long division of the library's big sizes (wax/kernel/magnitude.wax), in the machine's words alone. -/
import dividing
namespace Language.Kernel.Runtime
open Language.Forms
set_option maxRecDepth 100000

/-- The one variable of `divided` with this name. -/
macro "divided% " name:str : term => `(variable% $name ∈ "divided (Magnitude, Magnitude) -> Division")
open Lean Elab Term in
/-- The key of the one variable of this name that every function shares. -/
elab "shared% " name:str : term => do
  let keys := (← exportedProgram).statements.filterMap fun | .share key _ => if withoutPlaces key == name.getString then some key else none | _ => none
  let [key] := keys | throwError "no one shared variable {name}: {keys}"
  return mkStrLit key
/-- A Division of wax. -/
def Parted (objects : List Object) (quotient rest : Nat) (value : Value) (among : Nat → Prop := fun _ => True) : Prop :=
  ∃ address one two, value = .object address ∧ objects[address]? = some (.record "Division" [("quotient", one), ("rest", two)]) ∧ Whole objects quotient one among ∧ Whole objects rest two among

theorem parted_made {one two : Value} {state : State} {post : Post} : Calls inWords (key% "Division (Magnitude, Magnitude) -> Division") [one, two] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Division" [("quotient", one), ("rest", two)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does

/-- Before each limb of the quotient: with the rest, the limbs so far give what was read of the number divided. -/
def Dividing (divisor : Nat) (one two by_ : Value) (top out turned : Nat) (zs : List Nat) (state : State) (made : List Object) (done : Nat) (now : State) : Prop :=
  ∃ quotients rest r more, now.objects = made.set out (.list (digits quotients)) ++ more ∧ quotients.length = done ∧ Bounded quotients ∧
    Whole now.objects r rest (· ≠ out) ∧ r < divisor ∧ worth quotients.reverse * divisor + r = worth (zs.reverse.take done).reverse ∧
    now.read (divided% "a") = some one ∧ now.read (divided% "b") = some two ∧ now.read (divided% "divisor") = some by_ ∧ now.read (divided% "top") = some (.int top) ∧
    now.read (divided% "limbs") = some (.object out) ∧ now.read (divided% "rest") = some rest ∧ now.read (divided% "held·") = some (.object turned) ∧
    now.globals = state.globals ∧ now.world = state.world
/-- Before each comparison of a guess with the rest: only the guess was written since the state `start`. -/
def Guessing (least : Nat) (key : String) (start : State) (guess : Nat) (now : State) : Prop :=
  ∃ more, least ≤ guess ∧ guess < 1000000000 ∧ (∀ other, other ≠ key → now.read other = start.read other) ∧ now.read key = some (.int guess) ∧ now.globals = start.globals ∧ now.world = start.world ∧ now.objects = start.objects ++ more
set_option maxHeartbeats 4000000 in
/-- Long division: the quotient and what is left. -/
theorem divided_is {x y : Nat} {one two : Value} {state : State} (first : Whole state.objects x one) (second : Whole state.objects y two) (some_y : 0 < y)
    (xfits : Fits (x * 1000000000)) (yfits : Fits (y * 1000000000 * 1000000000)) :
    Calls inWords (key% "divided (Magnitude, Magnitude) -> Division") [one, two] state (New state fun objects value => Parted objects (x / y) (x % y) value (state.objects.length ≤ ·)) := by
  obtain ⟨ys, ysized, yworth, ybounded, ytopped⟩ := id second
  have yfew := fits_few ytopped (by rw [yworth]; exact yfits.less (by omega))
  have some_limb : 0 < ys.length := by
    apply Nat.pos_of_ne_zero; intro none; rw [List.length_eq_zero_iff.mp none] at yworth; simp [worth] at yworth; omega
  obtain ⟨b, bs, rfl, brecord, bhere, _⟩ := id ysized
  unfold Listed at bhere
  have last_is : ys[ys.length - 1]? = some ys[ys.length - 1] := List.getElem?_eq_getElem (by omega)
  have yl := ybounded _ (List.getElem_mem (show ys.length - 1 < ys.length by omega))
  have some_top : ys[ys.length - 1] ≠ 0 := ytopped _ (by rw [List.getLast?_eq_getElem?, last_is])
  obtain ⟨scale, scale_is⟩ : ∃ scale : Nat, (1000000000 : Int) / (ys[ys.length - 1] + 1) = scale ∧ 0 < scale ∧ scale ≤ 500000000 :=
    ⟨1000000000 / (ys[ys.length - 1] + 1), by simp, Nat.div_pos (by omega) (by omega), Nat.div_le_div_left (c := 2) (by omega) (by decide)⟩
  obtain ⟨scale_is, some_scale, small_scale⟩ := scale_is
  have scale_fits : Fits scale := (fits_limb (n := 999999999) (by decide)).less (by omega)
  have dfits : Fits (y * scale * 1000000000) := yfits.less (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_trans small_scale (by decide))))
  have walked (address : Nat) (state : State) (post : Post) : Calls inWords (key% "walked (list<int>) -> list<int>") [.object address] state post ↔ post (.value (.object address)) state := by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    limbs_do []
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  limbs_do [State.part, Object.fields, brecord, bhere, ↓zero_does ys (by omega), ↓last_does ys ybounded (by omega) some_limb, last_is, ↓share_does, show ¬ ys.length = 0 by omega]
  rw [scale_is]
  refine (magnitude_is (n := scale) (by omega)).new ?_
  rintro _ m1 scaled
  simp only [Int.natAbs_natCast] at scaled
  limbs_do []
  refine (product_is (second.later _) scaled.anywhere (yfits.less (by omega)) scale_fits).new ?_
  rintro _ m2 ⟨ds, ⟨d, dl, rfl, drecord, dhere, dnew⟩, dworth, dbounded, dtopped⟩
  have dfew := fits_few dtopped (by rw [dworth]; exact dfits.less (by omega))
  unfold Listed at dhere
  simp only [write_objects] at drecord dhere dnew
  limbs_do [State.part, Object.fields, drecord, dhere, ↓limbs_count ds (by omega), ↓sized_in]
  refine Calls.new (product_is (x := x) (y := scale) (by exact ((((first.later _).later _).later _).later _).later _) (by exact ((((scaled.later _).later _).later _).later _).anywhere) (xfits.less (by omega)) scale_fits) ?_
  rintro _ m3 ⟨zs, ⟨z, zl, rfl, zrecord, zhere, znew⟩, zworth, zbounded, ztopped⟩
  have zfew := fits_few ztopped (by rw [zworth]; exact xfits.less (Nat.mul_le_mul_left _ (Nat.le_trans small_scale (by decide))))
  unfold Listed at zhere
  simp only [write_objects] at zrecord zhere znew
  limbs_do [State.part, Object.fields, zrecord]
  refine (turned zhere zbounded (by omega)).new ?_
  rintro _ m4 ⟨t, rfl, tnew, there⟩
  simp only at tnew there
  obtain ⟨out, out_is⟩ : ∃ out, out = state.objects.length + m1.length + m2.length := ⟨_, rfl⟩
  obtain ⟨made, made_is⟩ : ∃ made, made = state.objects ++ m1 ++ m2 ++ [.list []] ++ [.list []] ++ [.record "Magnitude" [("limbs", .object (state.objects.length + m1.length + m2.length + 1))]] ++ m3 ++ m4 := ⟨_, rfl⟩
  have since : ∃ added, made = state.objects ++ added := ⟨_, by rw [made_is]; simp only [List.append_assoc]; rfl⟩
  have out_there : made[out]? = some (.list (digits [])) := by
    rw [made_is, out_is]; exact kept _ (kept _ (kept _ (kept _ (by rw [List.getElem?_append_right (by simp; omega)]; simp [digits, Nat.add_assoc]))))
  have old {n : Nat} {value : Value} (h : Whole state.objects n value) : Whole made n value (· ≠ out) := by
    obtain ⟨added, is⟩ := since
    rw [is]; exact (h.among fun list less _ => by omega).later _
  have awhole := old first
  have bwhole := old second
  have zero_whole : Whole made 0 (.object (out + 1 + 1)) (· ≠ out) := by
    refine ⟨[], ⟨_, out + 1, rfl, ?_, ?_, by omega⟩, by simp [worth], by simp [Bounded], by simp [Topped]⟩ <;> rw [made_is, out_is]
    · exact kept _ (kept _ (by rw [List.getElem?_append_right (by simp; omega)]; simp [← Nat.add_assoc]))
    · exact kept _ (kept _ (kept _ (by unfold digits; rw [List.getElem?_append_right (by simp; omega)]; simp [← Nat.add_assoc])))
  have drecord' : made[d]? = some (.record "Magnitude" [("limbs", .object dl)]) := by rw [made_is]; exact kept _ (kept _ (kept _ (kept _ (kept _ drecord))))
  have dhere' : made[dl]? = some (.list (digits ds)) := by rw [made_is]; exact kept _ (kept _ (kept _ (kept _ (kept _ dhere))))
  have dapart : dl ≠ out := by have := (List.getElem?_eq_some_iff.mp dhere).1; simp at this; omega
  have dwhole : Whole made (y * scale) (.object d) (· ≠ out) := ⟨ds, ⟨d, dl, rfl, drecord', dhere', dapart⟩, dworth, dbounded, dtopped⟩
  have tapart : t ≠ out := by simp at tnew; omega
  rw [← made_is] at there
  have inside := (List.getElem?_eq_some_iff.mp out_there).1
  -- what stood before the loop stands in each round
  have stands {n : Nat} {value : Value} {quotients : List Nat} {more : List Object} {now : State} (h : Whole made n value (· ≠ out)) (objects : now.objects = made.set out (.list (digits quotients)) ++ more) : Whole now.objects n value (· ≠ out) := by
    rw [objects]; exact (h.beside out_there fun _ apart => apart).later _
  have some_divisor : 0 < y * scale := Nat.mul_pos some_y some_scale
  have zcount : zs.reverse.length = zs.length := List.length_reverse
  have zbounded' : Bounded zs.reverse := fun limb is => zbounded limb (List.mem_reverse.mp is)
  limbs_do [↓walked, ↓limbs_count zs.reverse (by omega), made_is ▸ there]
  rw [← made_is, ← out_is]
  refine Meets.count (Dividing (y * scale) one (.object b) (.object d) ds.length out t zs state made) zs.length (by omega) (by omega) ?_ ?_ ?_
  · rintro done now within ⟨quotients, rest, r, more, objects, length, bounded, ⟨rs, ⟨ra, rl, rfl, rrecord, rhere, rapart⟩, rworth, rbounded, rtopped⟩, less, same, a_is, b_is, d_is, top_is, limbs_is, rest_is, held_is, globals, world⟩
    have still {place : Nat} {object : Object} (there : made[place]? = some object) (apart : place ≠ out) : now.objects[place]? = some object := by
      rw [objects]; exact kept _ (by rw [List.getElem?_set_ne apart.symm]; exact there)
    have there_now := still there tapart
    have drecord_now := still drecord' (by intro same; subst same; rw [out_there] at drecord'; simp at drecord')
    have dhere_now := still dhere' dapart
    have rfew := fits_few rtopped (by rw [rworth]; exact dfits.less (by omega))
    have order_few : zs.reverse.length < 2 ^ 31 := by omega
    have within : done < zs.reverse.length := by omega
    clear there zcount
    generalize order_is : zs.reverse = order at *
    obtain ⟨next, next_is⟩ : ∃ next, order[done] = next := ⟨_, rfl⟩
    have next_low : next < 1000000000 := next_is ▸ zbounded' _ (List.getElem_mem within)
    have rrecord' := kept [.list [.int next]] rrecord
    limbs_do [State.part, Object.fields, held_is, rest_is, ↓limb_does order zbounded' order_few, there_now, rrecord, List.getElem?_eq_getElem within, next_is, rrecord']
    refine Calls.new (joined (first := [.int next]) (second := digits rs) (by simp) (by exact kept _ rhere) (by simp [digits_count]; omega) (digits_numbers rbounded)) ?_
    rintro _ n1 ⟨joint, rfl, _, joint_there⟩
    limbs_do []
    refine Calls.new (trimmed_is (limbs := next :: rs) (by unfold Listed; exact joint_there) (by simp [Bounded]; exact ⟨next_low, rbounded⟩) (by simp; omega)) ?_
    rintro _ n2 ⟨ls, lsized, lworth, lbounded, ltopped⟩
    obtain ⟨la, ll, rfl, lrecord, lhere, lnew⟩ := id lsized
    have lworth : worth ls = next + 1000000000 * r := by rw [lworth, ← rworth]; simp [worth]
    have lplain : Sized _ ls (.object la) := ⟨la, ll, rfl, lrecord, lhere, trivial⟩
    have lfits : Fits (worth ls) := dfits.less (by rw [lworth]; omega)
    have lfew := fits_few ltopped lfits
    have lshort : ls.length < 2 ^ 31 := by omega
    have some_ds : 0 < ds.length := by
      apply Nat.pos_of_ne_zero; intro none; rw [List.length_eq_zero_iff.mp none] at dworth; simp [worth] at dworth; omega
    obtain ⟨w, w_same⟩ : ∃ w, ds[ds.length - 1] = w := ⟨_, rfl⟩
    have w_is : ds[ds.length - 1]? = some w := by rw [← w_same]; exact List.getElem?_eq_getElem (by omega)
    have w_low : w < 1000000000 := dbounded _ (List.mem_of_getElem? w_is)
    have some_w : 0 < w := Nat.pos_of_ne_zero (dtopped _ (by rw [List.getLast?_eq_getElem?, w_is]))
    obtain ⟨u, u_is⟩ : ∃ u, ls[ds.length]?.getD 0 = u := ⟨_, rfl⟩
    obtain ⟨v, v_is⟩ : ∃ v, ls[ds.length - 1]?.getD 0 = v := ⟨_, rfl⟩
    have u_low : u < 1000000000 := by simpa [u_is] using limb_below lbounded ds.length
    have v_low : v < 1000000000 := by simpa [v_is] using limb_below lbounded (ds.length - 1)
    have before : ((ds.length : Int) - 1).toNat = ds.length - 1 := by omega
    have drecord_new := kept n2 (kept n1 (kept [.list [.int next]] drecord_now))
    have dhere_new := kept n2 (kept n1 (kept [.list [.int next]] dhere_now))
    obtain ⟨share, g, share_int, share_low, g_int, g_low, g_enough⟩ := guessed next_low (dworth ▸ less) lworth dbounded lbounded ltopped some_ds some_w u_low v_low w_is u_is v_is
    rw [dworth] at g_enough
    limbs_do [State.part, Object.fields, top_is, d_is, ↓limb_of ls lbounded lshort lplain, before, u_is, v_is, w_same, drecord_new, ↓last_does ds dbounded (by omega) some_ds, dhere_new, ↓share_does, share_int, ↓least_does, g_int]
    generalize ends_is : (Post.onValue _ _ : Post) = ends
    generalize mid_is : State.write (State.write _ _ _) _ _ = mid
    have mid_objects : mid.objects = now.objects ++ [.list [.int next]] ++ n1 ++ n2 := by rw [← mid_is]; rfl
    have mid_globals : mid.globals = state.globals := by rw [← mid_is]; exact globals
    have mid_output : mid.world = state.world := by rw [← mid_is]; exact world
    have mid_d : mid.read (divided% "divisor") = some (.object d) := by rw [← mid_is]; reads [d_is]
    have mid_rest : mid.read (divided% "rest") = some (.object la) := by rw [← mid_is]; reads
    have mid_guess : mid.read (divided% "guess") = some (.int g) := by rw [← mid_is]; reads
    have product_fits (guess : Nat) (low : guess < 1000000000) : Fits (y * scale * guess) := dfits.less (Nat.mul_le_mul_left _ (by omega))
    refine Meets.loop (Guessing (worth ls / (y * scale)) (divided% "guess") mid) ?_ g _ ⟨[], g_enough, g_low, fun _ _ => rfl, mid_guess, rfl, rfl, by simp⟩
    rintro guess here ⟨more', enough, low, others, guess_is, globals', world', objects'⟩
    have dwhole' : Whole here.objects (y * scale) (.object d) (· ≠ out) := by rw [objects', mid_objects]; exact ((((stands dwhole objects).later _).later _).later _).later _
    have out_now : out < now.objects.length := by rw [objects]; simp; omega
    have lapart : ll ≠ out := by simp at lnew; omega
    have lwhole' : Whole here.objects (worth ls) (.object la) (· ≠ out) := by rw [objects', mid_objects]; exact Whole.later _ ⟨ls, ⟨la, ll, rfl, lrecord, lhere, lapart⟩, rfl, lbounded, ltopped⟩
    have here_d := (others (divided% "divisor") (by decide)).trans mid_d
    have here_rest := (others (divided% "rest") (by decide)).trans mid_rest
    limbs_do [here_d, guess_is]
    refine Calls.new (magnitude_is (n := guess) (by omega)) ?_
    rintro _ h1 gwhole
    simp only [Int.natAbs_natCast] at gwhole
    limbs_do []
    refine Calls.new (product_is (x := y * scale) (y := guess) (by exact dwhole'.anywhere.later _) gwhole.anywhere (dfits.less (by omega)) (fits_limb low)) ?_
    rintro _ h2 pwhole
    limbs_do [here_rest]
    refine (sizes_compared pwhole.anywhere (by exact (lwhole'.anywhere.later _).later _) (product_fits guess low) lfits _).mpr ?_
    by_cases over : worth ls < y * scale * guess
    · rw [show standing (y * scale * guess) (worth ls) = 1 by unfold standing; rw [ite_eq_right (by omega), ite_eq_right (by omega)]]
      limbs_do [guess_is]
      have less' : worth ls / (y * scale) < guess := (Nat.div_lt_iff_lt_mul some_divisor).mpr (by rw [Nat.mul_comm]; exact over)
      have some_guess : 0 < guess := Nat.zero_lt_of_lt less'
      refine ⟨guess - 1, by omega, more' ++ h1 ++ h2, Nat.le_sub_one_of_lt less', by omega, fun other apart => ?_, ?_, globals', world', ?_⟩
      · rw [← others other apart]; reads [Ne.symm apart, apart]
      · reads; omega
      · simp only [write_objects, objects', List.append_assoc]
    · obtain ⟨stand, stand_is, least, most⟩ : ∃ stand, standing (y * scale * guess) (worth ls) = stand ∧ -1 ≤ stand ∧ stand ≤ 0 := by
        refine ⟨_, rfl, ?_⟩; unfold standing; split
        · decide
        · rw [ite_eq_left (by omega)]; decide
      rw [stand_is]
      limbs_do [show ¬ stand > 0 by omega, show ¬ 0 < stand by omega]
      subst ends_is
      have here_limbs := (others (divided% "limbs") (by decide)).trans (show mid.read _ = some (.object out) by rw [← mid_is]; reads [limbs_is])
      have mid_there : now.objects[out]? = some (.list (digits quotients)) := by rw [objects]; exact kept _ (List.getElem?_set_self inside)
      have here_there : here.objects[out]? = some (.list (digits quotients)) := by rw [objects', mid_objects]; exact kept _ (kept _ (kept _ (kept _ mid_there)))
      have here_there := kept h2 (kept h1 here_there)
      have added := fun item before there post => add_words (address := out) (items := digits quotients) (by rw [digits_count]; omega) item before there post
      limbs_do [here_limbs, guess_is, ↓added, here_there, here_rest]
      have lwhole2 := ((lwhole'.later h1).later h2).beside (new := digits quotients ++ [.int guess]) here_there fun _ apart => apart
      have dwhole2 := ((dwhole'.later h1).later h2).beside (new := digits quotients ++ [.int guess]) here_there fun _ apart => apart
      rw [here_d]
      limbs_do [here_d, guess_is]
      refine Calls.new (magnitude_is (n := guess) (by omega)) ?_
      rintro _ k1 gwhole2
      simp only [Int.natAbs_natCast] at gwhole2
      limbs_do []
      refine Calls.new (product_is (x := y * scale) (y := guess) (by exact dwhole2.anywhere.later _) gwhole2.anywhere (dfits.less (by omega)) (fits_limb low)) ?_
      rintro _ k2 pwhole2
      limbs_do []
      refine Calls.new (difference_is (x := worth ls) (y := y * scale * guess) (by exact (lwhole2.anywhere.later _).later _) pwhole2.anywhere lfits (by omega)) ?_
      rintro left k3 rwhole2
      limbs_do []
      have exactly : guess = worth ls / (y * scale) := Nat.le_antisymm ((Nat.le_div_iff_mul_le some_divisor).mpr (by rw [Nat.mul_comm]; omega)) enough
      have left_is : worth ls - y * scale * guess = worth ls % (y * scale) := by rw [exactly]; have := Nat.div_add_mod (worth ls) (y * scale); omega
      rw [left_is] at rwhole2
      have step := quotient_step (whole := worth (order.take done).reverse) same lworth
      have objects2 : ((here.objects ++ h1 ++ h2).set out (.list (digits quotients ++ [.int guess]))) = made.set out (.list (digits (quotients ++ [guess]))) ++ (more ++ [.list [.int next]] ++ n1 ++ n2 ++ more' ++ h1 ++ h2) := by
        rw [objects', mid_objects, objects]
        simp only [List.append_assoc]
        rw [List.set_append_left _ _ (by simpa using inside), List.set_set]
        simp [digits]
      have reads_on (all : List Object) (key : String) (apart : key ≠ divided% "guess") (apart' : key ≠ divided% "rest") : (State.write { here with objects := all } (divided% "rest") left).read key = mid.read key := by
        rw [← others key apart]; reads [apart', apart'.symm]
      refine ⟨⟨quotients ++ [guess], left, worth ls % (y * scale), more ++ [.list [.int next]] ++ n1 ++ n2 ++ more' ++ h1 ++ h2 ++ k1 ++ k2 ++ k3, ?_, by simp [length], bounded.more low, ?_, Nat.mod_lt _ some_divisor, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, globals'.trans mid_globals, world'.trans mid_output⟩, ?_, ?_⟩
      · simp only [write_objects]
        rw [objects2]; simp only [List.append_assoc]
      · refine rwhole2.among fun list _ late => ?_
        simp [objects', mid_objects] at late; omega
      · rw [order_is, List.take_succ_eq_append_getElem within, next_is, List.reverse_append, List.reverse_append, exactly]
        simpa [worth] using step
      iterate 5 exact (reads_on _ _ (by decide) (by decide)).trans (by rw [← mid_is]; reads [a_is, b_is, d_is, top_is, limbs_is])
      · reads
      · exact (reads_on _ _ (by decide) (by decide)).trans (by rw [← mid_is]; reads [held_is])
      · exact (reads_on _ _ (by decide) (by decide)).trans (by rw [← mid_is]; reads)
      · exact (reads_on _ _ (by decide) (by decide)).trans (by rw [← mid_is]; reads)
  · refine ⟨[], .object (out + 1 + 1), 0, [], by simp [set_same out_there, State.counting, write_objects], rfl, by simp [Bounded], zero_whole, some_divisor, by simp [worth], ?_⟩
    exact ⟨by reads [State.counting], by reads [State.counting], by reads [State.counting], by reads [State.counting], by reads [State.counting], by reads [State.counting], by reads [State.counting], rfl, rfl⟩
  · rintro now ⟨quotients, rest, r, more, objects, length, bounded, rwhole, less, same, a_is, b_is, d_is, top_is, limbs_is, rest_is, held_is, globals, world⟩
    rw [← zcount, List.take_length, List.reverse_reverse, zworth] at same
    have quotient_is := quotient_scaled some_scale same less
    have there_out : now.objects[out]? = some (.list (digits quotients)) := by rw [objects]; exact kept _ (List.getElem?_set_self inside)
    have a_there := stands awhole objects
    have b_there := stands bwhole objects
    have below : x / y * y ≤ x := Nat.div_mul_le_self x y
    have xfits' : Fits x := xfits.less (by omega)
    limbs_do [limbs_is]
    refine Calls.new (turned there_out bounded (by omega)) ?_
    rintro _ e1 ⟨back, rfl, _, back_there⟩
    limbs_do []
    refine Calls.new (trimmed_is (limbs := quotients.reverse) back_there (fun limb is => bounded limb (List.mem_reverse.mp is)) (by simp; omega)) ?_
    rintro whole e2 qwhole
    rw [quotient_is] at qwhole
    limbs_do [a_is, b_is]
    refine Calls.new (product_is (x := x / y) (y := y) qwhole.anywhere (by exact ((b_there.later _).later _).anywhere) (xfits'.less (Nat.div_le_self x y)) (yfits.less (by omega))) ?_
    rintro _ e3 pwhole
    limbs_do []
    refine Calls.new (difference_is (x := x) (y := x / y * y) (by exact (((a_there.later _).later _).later _).anywhere) pwhole.anywhere xfits' below) ?_
    rintro over e4 left
    limbs_do [↓parted_made]
    rw [show x - x / y * y = x % y by have := Nat.div_add_mod' x y; omega] at left
    obtain ⟨grown, now_is⟩ : ∃ grown, now.objects = state.objects ++ grown := by
      obtain ⟨added, is⟩ := since
      have : state.objects.length ≤ out := by omega
      exact ⟨_, by rw [objects, is, List.set_append_right _ _ this, List.append_assoc]⟩
    refine ⟨_, grown ++ e1 ++ e2 ++ e3 ++ e4 ++ [.record "Division" [("quotient", whole), ("rest", over)]], rfl, by simp only [now_is, globals, world, List.append_assoc], _, whole, over, rfl, ?_, ?_, ?_⟩
    · simpa only [List.length_append] using List.getElem?_concat_length (l := now.objects ++ e1 ++ e2 ++ e3 ++ e4) (a := Object.record "Division" [("quotient", whole), ("rest", over)])
    · exact ((((qwhole.among fun list _ late => by simp [now_is] at late ⊢; omega).later _).later _).later _)
    · exact (left.among fun list _ late => by simp [now_is] at late ⊢; omega).later _
rests_on divided_is
end Language.Kernel.Runtime
