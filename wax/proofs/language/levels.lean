/- The checker theorem for universe levels: what wax/kernel/levels.wax computes agrees with the number a level stands
   for once its parameters are given. The functions are the ones `wax verify --lean levels.wax` exports from the
   kernel's own source; `value` below is their meaning (notes/coc-plan.md 6.2), stated here in Lean. -/
namespace Language.Levels

abbrev Level := wax "Level"
abbrev Answer := wax "bool"
abbrev Text := String
noncomputable abbrev isZero : Level → Answer := wax "is_zero (Level) -> bool"
noncomputable abbrev neverZero : Level → Answer := wax "never_zero (Level) -> bool"
noncomputable abbrev simplified : Level → Level := wax "simplified (Level) -> Level"
noncomputable abbrev imaxDecided : Level → Level → Level := wax "imax_decided (Level, Level) -> Level"
noncomputable abbrev imaxLevel : Level → Level → Level := wax "imax_level (Level, Level) -> Level"

/-- The larger of two numbers, 0 where the second is 0. -/
def imax (left right : Nat) : Nat := if right = 0 then 0 else max left right

/-- The number a level stands for, its parameters given. -/
noncomputable def value (given : Text → Nat) (level : Level) : Nat := by
  induction level with
  | «Zero» => exact 0
  | «Successor» _ of => exact of + 1
  | «Max» _ _ left right => exact max left right
  | «Imax» _ _ left right => exact imax left right
  | «Parameter» name => exact given name

/-- wax's `and`, `or` and `if`, as the exported bodies hold them. -/
theorem yes_or_no (answer : Answer) : answer = .«yes» ∨ answer = .«no» := by cases answer <;> simp

theorem isZero_sound (given : Text → Nat) (level : Level) (h : isZero level = .«yes») : value given level = 0 := by
  induction level with
  | «Zero» => rfl
  | «Successor» of _ => cases h
  | «Max» left right hl hr =>
    rcases yes_or_no (isZero left) with l | l
    · have r : isZero right = .«yes» := by
        rcases yes_or_no (isZero right) with r | r
        · exact r
        · have e : isZero (.«Max» left right) = @«Wax».«bool».rec (fun _ => Answer) .«no» (isZero right) (isZero left) := rfl
          rw [e, l] at h; exact h
      show max (value given left) (value given right) = 0
      rw [hl l, hr r]; rfl
    · have e : isZero (.«Max» left right) = @«Wax».«bool».rec (fun _ => Answer) .«no» (isZero right) (isZero left) := rfl
      rw [e, l] at h; cases h
  | «Imax» left right _ hr =>
    show imax (value given left) (value given right) = 0
    rw [hr h]; rfl
  | «Parameter» name => cases h

theorem neverZero_sound (given : Text → Nat) (level : Level) (h : neverZero level = .«yes») : value given level ≠ 0 := by
  induction level with
  | «Zero» => cases h
  | «Successor» of _ => exact Nat.succ_ne_zero _
  | «Max» left right hl hr =>
    have e : neverZero (.«Max» left right) = @«Wax».«bool».rec (fun _ => Answer) (neverZero right) .«yes» (neverZero left) := rfl
    show max (value given left) (value given right) ≠ 0
    rcases yes_or_no (neverZero left) with l | l
    · have := hl l; omega
    · rw [e, l] at h; have := hr h; omega
  | «Imax» left right _ hr =>
    have := hr h
    show imax (value given left) (value given right) ≠ 0
    unfold imax; split <;> omega
  | «Parameter» name => cases h

theorem imaxDecided_value (given : Text → Nat) (left right : Level) :
    value given (imaxDecided left right) = imax (value given left) (value given right) := by
  have e : imaxDecided left right = @«Wax».«bool».rec (fun _ => Level)
      (@«Wax».«bool».rec (fun _ => Level) (.«Imax» left right) (.«Max» left right) (neverZero right))
      .«Zero» (isZero right) := rfl
  rcases yes_or_no (isZero right) with z | z
  · rw [e, z, isZero_sound given right z]; rfl
  · rcases yes_or_no (neverZero right) with n | n
    · rw [e, z, n]
      have := neverZero_sound given right n
      show max (value given left) (value given right) = imax _ _
      simp [imax, this]
    · rw [e, z, n]; rfl

/-- Simplifying a level keeps the number it stands for, whatever its parameters are given. -/
theorem simplified_value (given : Text → Nat) (level : Level) : value given (simplified level) = value given level := by
  induction level with
  | «Zero» => rfl
  | «Successor» of h => exact congrArg (· + 1) h
  | «Max» left right hl hr =>
    show max (value given (simplified left)) (value given (simplified right)) = max (value given left) (value given right)
    rw [hl, hr]
  | «Imax» left right hl hr =>
    show value given (imaxDecided (simplified left) (simplified right)) = imax (value given left) (value given right)
    rw [imaxDecided_value, hl, hr]
  | «Parameter» name => rfl

/-- The level the kernel gives a function type is the imax of its domain's and its result's. -/
theorem imaxLevel_value (given : Text → Nat) (domain result : Level) :
    value given (imaxLevel domain result) = imax (value given domain) (value given result) := by
  show value given (imaxDecided (simplified domain) (simplified result)) = _
  rw [imaxDecided_value, simplified_value, simplified_value]

/-! ### Comparing two levels: the largest of their parts -/

abbrev Part := wax "LevelPart"
abbrev Parts := @Wax.«list» Part
abbrev Count := wax "int"
noncomputable abbrev deciding : Level → @Wax.«?» Text := wax "deciding (Level) -> text?"
noncomputable abbrev undecided : Level → @Wax.«?» Text := wax "undecided (Level) -> text?"
noncomputable abbrev levelParts : Level → Count → Parts := wax "level_parts (Level, int) -> list<LevelPart>"
noncomputable abbrev partCovered : Part → Parts → Answer := wax "part_covered (LevelPart, list<LevelPart>) -> bool"
noncomputable abbrev plainAtMost : Level → Level → Answer := wax "plain_at_most (Level, Level) -> bool"
noncomputable abbrev joined : Parts → Parts → Parts :=
  wax "+ (list<LevelPart>, list<LevelPart>) -> list<LevelPart>"
noncomputable abbrev indexWhere : Parts → (Part → Answer) → Count :=
  wax "index_where (list<LevelPart>, (LevelPart) -> bool) -> position"

/-- The items of a wax list, in order. -/
noncomputable def items (parts : Parts) : List Part := by
  induction parts with
  | «empty» => exact []
  | «item» first _ others => exact first :: others

/-- Whether an answer is yes. -/
noncomputable def holds (answer : Answer) : Bool := by cases answer; exact false; exact true
theorem holds_iff (answer : Answer) : holds answer = true ↔ answer = .«yes» := by
  cases answer <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨nofun, nofun⟩

noncomputable abbrev matcherCalled : (Part → Answer) → Part → Answer := wax "λ (fn λ<LevelPart>, LevelPart) -> bool"

/-- What the comparison takes from wax's list library, whose loops the export holds by name only: `+` puts one list
    after the other, and `index_where` gives the place, from 1, of the first item that fits, 0 where none does. A call
    of the function `part_covered` names inside itself, held by name only too, is its value there. -/
structure ListLibrary : Prop where
  joined_items : ∀ left right, items (joined left right) = items left ++ items right
  first_fitting : ∀ parts fits, indexWhere parts fits =
    .«natural» (match (items parts).findIdx? (fun part => holds (fits part)) with | none => 0 | some place => place + 1)
  matcher_called : ∀ matcher part, matcherCalled matcher part = matcher part

theorem add_eq (a b : Nat) : Wax.«·add» a b = a + b := by
  induction b with
  | zero => rfl
  | succ b h => show Nat.succ (Wax.«·add» a b) = _; rw [h]; rfl

theorem predecessor_eq (a : Nat) : Wax.«·predecessor» a = a - 1 := by cases a <;> rfl

theorem subtract_eq (a b : Nat) : Wax.«·subtract» a b = a - b := by
  induction b with
  | zero => rfl
  | succ b h => show Wax.«·predecessor» (Wax.«·subtract» a b) = _; rw [h, predecessor_eq]; omega

theorem difference_sign (a b : Nat) :
    @«Wax».«int».rec (fun _ => Answer) (fun _ => .«yes») (fun _ => .«no») (Wax.«·counts_subtracted» a b) = .«yes» ↔ b ≤ a := by
  have e : Wax.«·counts_subtracted» a b =
      @Nat.rec (fun _ => Count) (.«natural» (Wax.«·subtract» a b)) (fun n _ => .«negative» n) (Wax.«·subtract» b a) := rfl
  rw [e, subtract_eq, subtract_eq]
  cases h : b - a with
  | zero => exact ⟨fun _ => by omega, fun _ => rfl⟩
  | succ n => exact ⟨nofun, fun _ => by omega⟩

theorem notAbove_iff (a b : Nat) : Wax.«·not_above» (.«natural» a) (.«natural» b) = .«yes» ↔ a ≤ b := by
  cases a with
  | zero => exact ⟨fun _ => Nat.zero_le b, fun _ => rfl⟩
  | succ a => exact difference_sign b (a + 1)

theorem equalCounts_zero (n : Nat) :
    (wax "== (int, int) -> bool" : Count → Count → Answer) (.«natural» n) (.«natural» 0) = .«yes» → n = 0 := by
  cases n with
  | zero => intro; rfl
  | succ n => intro h; cases h

/-- `all` holds only where every item fits. -/
theorem all_items (library : ListLibrary) (parts : Parts) (fits : Part → Answer)
    (h : (wax "all (list<LevelPart>, (LevelPart) -> bool) -> bool" : Parts → (Part → Answer) → Answer) parts fits = .«yes») :
    ∀ part ∈ items parts, fits part = .«yes» := by
  change (wax "== (int, int) -> bool" : Count → Count → Answer) (indexWhere parts fun part => (wax "not (bool) -> bool" : Answer → Answer) (fits part)) (.«natural» 0) = .«yes» at h
  rw [library.first_fitting] at h
  have none_fits := equalCounts_zero _ h
  split at none_fits
  · next found =>
    intro part member
    have refused := List.findIdx?_eq_none_iff.mp found part member
    rcases yes_or_no (fits part) with y | n
    · exact y
    · rw [n] at refused; cases refused
  · omega

/-- `any` holds only where some item fits. -/
theorem any_items (library : ListLibrary) (parts : Parts) (fits : Part → Answer)
    (h : (wax "any (list<LevelPart>, (LevelPart) -> bool) -> bool" : Parts → (Part → Answer) → Answer) parts fits = .«yes») :
    ∃ part ∈ items parts, fits part = .«yes» := by
  change Wax.«·not_above» (Wax.«·sum» (.«natural» 0) (.«natural» 1)) (indexWhere parts fits) = .«yes» at h
  rw [library.first_fitting] at h
  have positive := (notAbove_iff _ _).mp h
  split at positive
  · next found => exact absurd positive (by decide)
  · next place found =>
    obtain ⟨inside, fitting, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    exact ⟨_, List.getElem_mem inside, (holds_iff _).mp fitting⟩

/-- The number a part's added count stands for. -/
noncomputable def number (count : Count) : Nat := by
  cases count with
  | «natural» n => exact n
  | «negative» _ => exact 0

noncomputable def partValue (given : Text → Nat) (part : Part) : Nat := given part.1 + number part.2

/-- Every part of a level counts from the number the level's parts started with. -/
theorem parts_natural (library : ListLibrary) (level : Level) : ∀ added, ∀ part ∈ items (levelParts level (.«natural» added)),
    ∃ n, part.2 = .«natural» n := by
  induction level with
  | «Zero» => intro added part member; cases List.mem_singleton.mp member; exact ⟨added, rfl⟩
  | «Successor» of h => intro added part member; exact h (Wax.«·add» added 1) part member
  | «Max» left right hl hr =>
    intro added part member
    change part ∈ items (joined (levelParts left _) (levelParts right _)) at member
    rw [library.joined_items] at member
    rcases List.mem_append.mp member with m | m
    · exact hl added part m
    · exact hr added part m
  | «Imax» left right hl hr =>
    intro added part member
    change part ∈ items (joined (levelParts left _) (levelParts right _)) at member
    rw [library.joined_items] at member
    rcases List.mem_append.mp member with m | m
    · exact hl added part m
    · exact hr added part m
  | «Parameter» name => intro added part member; cases List.mem_singleton.mp member; exact ⟨added, rfl⟩

/-- A level never exceeds a number none of its parts exceeds. -/
theorem value_below (library : ListLibrary) (given : Text → Nat) (bound : Nat) (level : Level) :
    ∀ added, (∀ part ∈ items (levelParts level (.«natural» added)), partValue given part ≤ bound) → value given level + added ≤ bound := by
  induction level with
  | «Zero» =>
    intro added h
    have : given "" + added ≤ bound := h ⟨"", .«natural» added⟩ (List.mem_singleton.mpr rfl)
    show 0 + added ≤ bound; omega
  | «Successor» of ih =>
    intro added h
    have := ih (Wax.«·add» added 1) h
    rw [add_eq] at this
    show value given of + 1 + added ≤ bound; omega
  | «Max» left right hl hr =>
    intro added h
    change ∀ part ∈ items (joined (levelParts left _) (levelParts right _)), _ at h
    rw [library.joined_items] at h
    have l := hl added fun part m => h part (List.mem_append_left _ m)
    have r := hr added fun part m => h part (List.mem_append_right _ m)
    show max (value given left) (value given right) + added ≤ bound; omega
  | «Imax» left right hl hr =>
    intro added h
    change ∀ part ∈ items (joined (levelParts left _) (levelParts right _)), _ at h
    rw [library.joined_items] at h
    have l := hl added fun part m => h part (List.mem_append_left _ m)
    have r := hr added fun part m => h part (List.mem_append_right _ m)
    show imax (value given left) (value given right) + added ≤ bound; unfold imax; split <;> omega
  | «Parameter» name =>
    intro added h
    exact h ⟨name, .«natural» added⟩ (List.mem_singleton.mpr rfl)

/-- A level without an Imax. -/
def Plain (level : Level) : Prop := by
  induction level with
  | «Zero» => exact True
  | «Successor» _ of => exact of
  | «Max» _ _ left right => exact left ∧ right
  | «Imax» _ _ _ _ => exact False
  | «Parameter» _ => exact True

/-- No part of a level without Imax exceeds the level; a plain number's part is read by the name "", given 0. -/
theorem parts_below (library : ListLibrary) (given : Text → Nat) (unnamed : given "" = 0) (level : Level) (plain : Plain level) :
    ∀ added, ∀ part ∈ items (levelParts level (.«natural» added)), partValue given part ≤ value given level + added := by
  induction level with
  | «Zero» =>
    intro added part member; cases List.mem_singleton.mp member
    show given "" + added ≤ 0 + added; omega
  | «Successor» of ih =>
    intro added part member
    have := ih plain (Wax.«·add» added 1) part member
    rw [add_eq] at this
    show _ ≤ value given of + 1 + added; omega
  | «Max» left right hl hr =>
    intro added part member
    change part ∈ items (joined (levelParts left _) (levelParts right _)) at member
    rw [library.joined_items] at member
    show _ ≤ max (value given left) (value given right) + added
    rcases List.mem_append.mp member with m | m
    · have := hl plain.1 added part m; omega
    · have := hr plain.2 added part m; omega
  | «Imax» left right _ _ => exact plain.elim
  | «Parameter» name => intro added part member; cases List.mem_singleton.mp member; exact Nat.le_refl _

theorem equalTexts (a b : Text) : (wax "== (text, text) -> bool" : Text → Text → Answer) a b = .«yes» ↔ a = b := by
  change (if a = b then Wax.«bool».«yes» else Wax.«bool».«no») = _ ↔ _
  split <;> simp_all

/-- A covered part never exceeds one of the others. -/
theorem covered_below (library : ListLibrary) (given : Text → Nat) (unnamed : given "" = 0) (part : Part) (others : Parts)
    (natural : ∃ n, part.2 = .«natural» n) (naturals : ∀ other ∈ items others, ∃ n, other.2 = .«natural» n)
    (h : partCovered part others = .«yes») : ∃ other ∈ items others, partValue given part ≤ partValue given other := by
  obtain ⟨other, member, fits⟩ := any_items library others _ h
  refine ⟨other, member, ?_⟩
  obtain ⟨n, hn⟩ := natural
  obtain ⟨m, hm⟩ := naturals other member
  let least := Wax.«·not_above» part.2 other.2
  let unnamedPart := (wax "== (text, text) -> bool" : Text → Text → Answer) part.1 ""
  let alike := (wax "== (text, text) -> bool" : Text → Text → Answer) other.1 part.1
  change @«Wax».«bool».rec (fun _ => Answer) .«no» (matcherCalled _ other) least = .«yes» at fits
  rw [library.matcher_called] at fits
  change @«Wax».«bool».rec (fun _ => Answer) .«no» (@«Wax».«bool».rec (fun _ => Answer) alike unnamedPart unnamedPart) least = .«yes» at fits
  rcases yes_or_no least with l | l
  · rw [l] at fits
    have atMost : n ≤ m := by
      have : Wax.«·not_above» part.2 other.2 = .«yes» := l
      rw [hn, hm] at this; exact (notAbove_iff n m).mp this
    unfold partValue number
    rw [hn, hm]
    show given part.1 + n ≤ given other.1 + m
    rcases yes_or_no unnamedPart with u | u
    · have : part.1 = "" := (equalTexts _ _).mp u
      rw [this, unnamed]; omega
    · rw [u] at fits
      have : other.1 = part.1 := (equalTexts _ _).mp fits
      rw [this]; omega
  · rw [l] at fits; cases fits

/-- Where the kernel compares two levels part by part and answers yes, the first is at most the second, whatever numbers
    the parameters are given: the second has no Imax and no parameter is named "". -/
theorem plainAtMost_sound (library : ListLibrary) (given : Text → Nat) (unnamed : given "" = 0) (a b : Level) (plain : Plain b)
    (h : plainAtMost a b = .«yes») : value given a ≤ value given b := by
  have covered := all_items library (levelParts a (.«natural» 0)) _ h
  refine value_below library given _ a 0 fun part member => ?_
  obtain ⟨other, inside, below⟩ := covered_below library given unnamed part _ (parts_natural library a 0 part member)
    (parts_natural library b 0) (covered part member)
  exact Nat.le_trans below (parts_below library given unnamed b plain 0 other inside)

/-! ### A simplified level that no parameter decides has no Imax -/

/-- wax's `a ?? b` on optional texts, as the exported bodies hold it. -/
noncomputable def orElse (first second : @Wax.«?» Text) : @Wax.«?» Text :=
  @Wax.«?».rec Text (fun _ => @Wax.«?» Text) second (fun name => .«some» name) first

theorem orElse_none {first second : @Wax.«?» Text} (h : orElse first second = .«none») :
    first = .«none» ∧ second = .«none» := by
  cases first with
  | «none» => exact ⟨rfl, h⟩
  | «some» name => cases h

/-- Every Imax inside has a right side whose parameters decide whether it is zero. -/
def Settled (level : Level) : Prop := by
  induction level with
  | «Zero» => exact True
  | «Successor» _ of => exact of
  | «Max» _ _ left right => exact left ∧ right
  | «Imax» _ result left right => exact (left ∧ right) ∧ isZero result = .«no» ∧ neverZero result = .«no»
  | «Parameter» _ => exact True

theorem imaxDecided_settled (left right : Level) (l : Settled left) (r : Settled right) : Settled (imaxDecided left right) := by
  have e : imaxDecided left right = @«Wax».«bool».rec (fun _ => Level)
      (@«Wax».«bool».rec (fun _ => Level) (.«Imax» left right) (.«Max» left right) (neverZero right))
      .«Zero» (isZero right) := rfl
  rcases yes_or_no (isZero right) with z | z
  · rw [e, z]; exact trivial
  · rcases yes_or_no (neverZero right) with n | n
    · rw [e, z, n]; exact ⟨l, r⟩
    · rw [e, z, n]; exact ⟨⟨l, r⟩, z, n⟩

theorem simplified_settled (level : Level) : Settled (simplified level) := by
  induction level with
  | «Zero» => exact trivial
  | «Successor» of h => exact h
  | «Max» left right hl hr => exact ⟨hl, hr⟩
  | «Imax» left right hl hr => exact imaxDecided_settled _ _ hl hr
  | «Parameter» name => exact trivial

theorem deciding_some (level : Level) (z : isZero level = .«no») (n : neverZero level = .«no») : deciding level ≠ .«none» := by
  induction level with
  | «Zero» => cases z
  | «Successor» of _ => cases n
  | «Max» left right hl hr =>
    intro h
    obtain ⟨l, r⟩ := orElse_none (first := deciding left) (second := deciding right) h
    change @«Wax».«bool».rec (fun _ => Answer) .«no» (isZero right) (isZero left) = _ at z
    change @«Wax».«bool».rec (fun _ => Answer) (neverZero right) .«yes» (neverZero left) = _ at n
    rcases yes_or_no (neverZero left) with nl | nl
    · rw [nl] at n; cases n
    · rw [nl] at n
      rcases yes_or_no (isZero left) with zl | zl
      · rw [zl] at z; exact hr z n r
      · exact hl zl nl l
  | «Imax» left right _ hr => exact hr z n
  | «Parameter» name => exact nofun

theorem settled_plain (level : Level) (settled : Settled level) (h : undecided level = .«none») : Plain level := by
  induction level with
  | «Zero» => exact trivial
  | «Successor» of ih => exact ih settled h
  | «Max» left right hl hr =>
    obtain ⟨l, r⟩ := orElse_none (first := undecided left) (second := undecided right) h
    exact ⟨hl settled.1 l, hr settled.2 r⟩
  | «Imax» left right _ _ =>
    obtain ⟨d, _⟩ := orElse_none (first := deciding right) (second := orElse (undecided left) (undecided right)) h
    exact absurd d (deciding_some right settled.2.1 settled.2.2)
  | «Parameter» name => exact trivial

/-- The last step of the kernel's `level_at_most`: two levels simplified, no parameter left that decides an Imax of the
    second, compared part by part. A yes means the first level is at most the second for all numbers of the parameters. -/
theorem lastStep_sound (library : ListLibrary) (given : Text → Nat) (unnamed : given "" = 0) (a b : Level)
    (decided : undecided (simplified b) = .«none») (h : plainAtMost (simplified a) (simplified b) = .«yes») :
    value given a ≤ value given b := by
  have := plainAtMost_sound library given unnamed _ _ (settled_plain _ (simplified_settled b) decided) h
  rwa [simplified_value, simplified_value] at this

/-! ### The whole comparison: a parameter that decides an Imax is split into zero and one more -/

abbrev Names := @Wax.«list» Text
abbrev Levels := @Wax.«list» Level
noncomputable abbrev indexOf : Names → Text → Count := wax "index_of (list<text>, text) -> position"
noncomputable abbrev nameAt : Names → Count → Text := wax "# (list<text>, int) -> text"
noncomputable abbrev levelAt : Levels → Count → Level := wax "# (list<Level>, int) -> Level"
noncomputable abbrev levelWith : Level → Names → Levels → Level := wax "level_with (Level, list<text>, list<Level>) -> Level"
noncomputable abbrev levelAtMost : Level → Level → Answer := wax "level_at_most (Level, Level) -> bool"
noncomputable abbrev levelsEqual : Level → Level → Answer := wax "levels_equal (Level, Level) -> bool"
noncomputable abbrev levelSame : Level → Level → Answer := wax "level_same (Level, Level) -> bool"
/-- `level_at_most`'s body, its calls of itself answered by the function given. -/
noncomputable abbrev atMostStep : (Level → Level → Answer) → Level → Level → Answer :=
  wax "level_at_most (Level, Level) -> bool·step"

/-- What the comparison takes from wax's lists besides: the item at place 1 is the first. -/
structure FirstItem : Prop where
  name_first : ∀ name names, nameAt (.«item» name names) (.«natural» 1) = name
  level_first : ∀ level levels, levelAt (.«item» level levels) (.«natural» 1) = level

theorem indexOf_one (first : FirstItem) (split name : Text) :
    indexOf (.«item» split .«empty») name = .«natural» (if split = name then 1 else 0) := by
  have e : indexOf (.«item» split .«empty») name = @«Wax».«bool».rec (fun _ => Count) (.«natural» 0) (.«natural» 1)
      ((wax "== (text, text) -> bool" : Text → Text → Answer) (nameAt (.«item» split .«empty») (.«natural» 1)) name) := rfl
  rw [e, first.name_first]
  by_cases same : split = name
  · rw [(equalTexts _ _).mpr same, if_pos same]
  · rcases yes_or_no ((wax "== (text, text) -> bool" : Text → Text → Answer) split name) with y | n
    · exact absurd ((equalTexts _ _).mp y) same
    · rw [n, if_neg same]

/-- The numbers given, one parameter given another. -/
def regiven (given : Text → Nat) (split : Text) (number : Nat) : Text → Nat := fun name => if split = name then number else given name

/-- A level with one parameter replaced stands for the level's number where the parameter is given the replacement's. -/
theorem levelWith_value (first : FirstItem) (given : Text → Nat) (split : Text) (replacement level : Level) :
    value given (levelWith level (.«item» split .«empty») (.«item» replacement .«empty»)) =
      value (regiven given split (value given replacement)) level := by
  induction level with
  | «Zero» => rfl
  | «Successor» of h => exact congrArg (· + 1) h
  | «Max» left right hl hr =>
    show max (value given (levelWith left _ _)) (value given (levelWith right _ _)) = max (value _ left) (value _ right)
    rw [hl, hr]
  | «Imax» left right hl hr =>
    show imax (value given (levelWith left _ _)) (value given (levelWith right _ _)) = imax (value _ left) (value _ right)
    rw [hl, hr]
  | «Parameter» name =>
    have e : levelWith (.«Parameter» name) (.«item» split .«empty») (.«item» replacement .«empty») =
        @«Wax».«bool».rec (fun _ => Level) (.«Parameter» name)
          (levelAt (.«item» replacement .«empty») (indexOf (.«item» split .«empty») name))
          ((wax "> (int, int) -> bool" : Count → Count → Answer) (indexOf (.«item» split .«empty») name) (.«natural» 0)) := rfl
    rw [e, indexOf_one first]
    show _ = regiven given split _ name
    unfold regiven
    by_cases same : split = name
    · rw [if_pos same, if_pos same]
      show value given (levelAt _ (.«natural» 1)) = _
      rw [first.level_first]
    · rw [if_neg same, if_neg same]; rfl

/-- A yes means the first level is at most the second for all numbers of the parameters, the name "" given 0. -/
def Sound (compare : Level → Level → Answer) : Prop :=
  ∀ a b, compare a b = .«yes» → ∀ given : Text → Nat, given "" = 0 → value given a ≤ value given b

/-- The two calls a split makes: yes to both gives the bound for every number of the parameter split. -/
theorem split_sound (first : FirstItem) (compare : Level → Level → Answer) (sound : Sound compare) (split : Text) (a b : Level)
    (at_zero : compare (levelWith a (.«item» split .«empty») (.«item» .«Zero» .«empty»))
      (levelWith b (.«item» split .«empty») (.«item» .«Zero» .«empty»)) = .«yes»)
    (above : compare (levelWith a (.«item» split .«empty») (.«item» (.«Successor» (.«Parameter» split)) .«empty»))
      (levelWith b (.«item» split .«empty») (.«item» (.«Successor» (.«Parameter» split)) .«empty»)) = .«yes»)
    (given : Text → Nat) (unnamed : given "" = 0) : value given a ≤ value given b := by
  cases held : given split with
  | zero =>
    have h := sound _ _ at_zero given unnamed
    rw [levelWith_value first, levelWith_value first] at h
    have same : regiven given split (value given .«Zero») = given := by
      funext name; unfold regiven; split
      · next e => rw [← e, held]; rfl
      · rfl
    rwa [same] at h
  | succ below =>
    have other : split ≠ "" := fun e => by rw [e, unnamed] at held; cases held
    have h := sound _ _ above (regiven given split below) (by unfold regiven; rw [if_neg other, unnamed])
    rw [levelWith_value first, levelWith_value first] at h
    have same : regiven (regiven given split below) split
        (value (regiven given split below) (.«Successor» (.«Parameter» split))) = given := by
      funext name
      show (if split = name then regiven given split below split + 1 else regiven given split below name) = given name
      unfold regiven
      by_cases e : split = name
      · rw [if_pos e, if_pos rfl, ← e, held]
      · rw [if_neg e, if_neg e]
    rwa [same] at h

/-- What the body answers once a parameter is chosen to split: no, or what the second call gives. -/
noncomputable def splitAnswer (compare : Level → Level → Answer) (split : Text) (a b : Level) : Answer :=
  @«Wax».«bool».rec (fun _ => Answer)
    (compare (levelWith a (.«item» split .«empty») (.«item» (.«Successor» (.«Parameter» split)) .«empty»))
      (levelWith b (.«item» split .«empty») (.«item» (.«Successor» (.«Parameter» split)) .«empty»)))
    .«no»
    ((wax "not (bool) -> bool" : Answer → Answer) (compare (levelWith a (.«item» split .«empty») (.«item» .«Zero» .«empty»))
      (levelWith b (.«item» split .«empty») (.«item» .«Zero» .«empty»))))

theorem splitAnswer_sound (first : FirstItem) (compare : Level → Level → Answer) (sound : Sound compare) (split : Text) (a b : Level)
    (h : splitAnswer compare split a b = .«yes») (given : Text → Nat) (unnamed : given "" = 0) : value given a ≤ value given b := by
  unfold splitAnswer at h
  rcases yes_or_no (compare (levelWith a (.«item» split .«empty») (.«item» .«Zero» .«empty»))
      (levelWith b (.«item» split .«empty») (.«item» .«Zero» .«empty»))) with z | z
  · rw [z] at h; exact split_sound first compare sound split a b z h given unnamed
  · rw [z] at h; cases h

/-- The body chooses a parameter that decides an Imax of the first level, else of the second, else compares part by part. -/
noncomputable def splitOn (compare : Level → Level → Answer) (found : @Wax.«?» Text) (a b : Level) (otherwise : Answer) : Answer :=
  @«Wax».«bool».rec (fun _ => Answer) otherwise
    (splitAnswer compare (@Wax.«?».rec Text (fun _ => Text) (Wax.«Fail» Text) (fun name => name) found) a b)
    ((wax "present (text?) -> bool" : @Wax.«?» Text → Answer) found)

theorem atMostStep_body (compare : Level → Level → Answer) (a b : Level) :
    atMostStep compare a b = splitOn compare (undecided (simplified a)) (simplified a) (simplified b)
      (splitOn compare (undecided (simplified b)) (simplified a) (simplified b) (plainAtMost (simplified a) (simplified b))) := rfl

/-- The body of `level_at_most` keeps soundness: answered soundly where it calls itself, it answers soundly. -/
theorem atMostStep_sound (library : ListLibrary) (first : FirstItem) (compare : Level → Level → Answer) (sound : Sound compare) :
    Sound (atMostStep compare) := by
  intro a b h given unnamed
  rw [← simplified_value given a, ← simplified_value given b]
  rw [atMostStep_body] at h
  cases left : undecided (simplified a) with
  | «some» split => rw [left] at h; exact splitAnswer_sound first compare sound split _ _ h given unnamed
  | «none» =>
    rw [left] at h
    cases right : undecided (simplified b) with
    | «some» split => rw [right] at h; exact splitAnswer_sound first compare sound split _ _ h given unnamed
    | «none» =>
      rw [right] at h
      exact plainAtMost_sound library given unnamed _ _ (settled_plain _ (simplified_settled b) right) h

/-- `level_at_most` run to a depth: its calls of itself deeper than that answer no. -/
noncomputable def atMostRun : Nat → Level → Level → Answer
  | 0 => fun _ _ => .«no»
  | depth + 1 => atMostStep (atMostRun depth)

theorem atMostRun_sound (library : ListLibrary) (first : FirstItem) (depth : Nat) : Sound (atMostRun depth) := by
  induction depth with
  | zero => intro _ _ h; cases h
  | succ depth ih => exact atMostStep_sound library first _ ih

/-- What a yes of the running function means: some depth of its own body gives it. -/
def EndingRuns : Prop := ∀ a b, levelAtMost a b = .«yes» → ∃ depth, atMostRun depth a b = .«yes»

theorem levelAtMost_sound (library : ListLibrary) (first : FirstItem) (runs : EndingRuns) : Sound levelAtMost := fun a b h =>
  have ⟨depth, yes⟩ := runs a b h
  atMostRun_sound library first depth a b yes

/-- wax's `a and b` as the exported bodies hold it. -/
theorem both_yes {a b : Answer} (h : @«Wax».«bool».rec (fun _ => Answer) .«no» b a = .«yes») : a = .«yes» ∧ b = .«yes» := by
  rcases yes_or_no a with y | n
  · rw [y] at h; exact ⟨y, h⟩
  · rw [n] at h; cases h

/-- Levels written alike are one level. -/
theorem levelSame_sound (a : Level) : ∀ b, levelSame a b = .«yes» → a = b := by
  induction a with
  | «Zero» => intro b h; cases b <;> first | rfl | cases h
  | «Successor» of ih => intro b h; cases b <;> first | exact congrArg _ (ih _ h) | cases h
  | «Max» left right hl hr =>
    intro b h
    cases b with
    | «Max» l r => obtain ⟨x, y⟩ := both_yes (a := levelSame left l) (b := levelSame right r) h; rw [hl l x, hr r y]
    | _ => cases h
  | «Imax» left right hl hr =>
    intro b h
    cases b with
    | «Imax» l r => obtain ⟨x, y⟩ := both_yes (a := levelSame left l) (b := levelSame right r) h; rw [hl l x, hr r y]
    | _ => cases h
  | «Parameter» name => intro b h; cases b <;> first | exact congrArg _ ((equalTexts _ _).mp h) | cases h

/-- Two levels the kernel finds equal stand for the same number whatever numbers their parameters are given. -/
theorem levelsEqual_sound (library : ListLibrary) (first : FirstItem) (runs : EndingRuns) (a b : Level) (h : levelsEqual a b = .«yes»)
    (given : Text → Nat) (unnamed : given "" = 0) : value given a = value given b := by
  change @«Wax».«bool».rec (fun _ => Answer) (@«Wax».«bool».rec (fun _ => Answer) .«no» (levelAtMost b a) (levelAtMost a b))
    (levelSame a b) (levelSame a b) = .«yes» at h
  rcases yes_or_no (levelSame a b) with y | n
  · rw [levelSame_sound a b y]
  · rw [n] at h
    obtain ⟨below, above⟩ := both_yes h
    exact Nat.le_antisymm (levelAtMost_sound library first runs a b below given unnamed)
      (levelAtMost_sound library first runs b a above given unnamed)

rests_on isZero_sound
rests_on neverZero_sound
rests_on simplified_value
rests_on imaxLevel_value
rests_on lastStep_sound
rests_on levelAtMost_sound
rests_on levelsEqual_sound
end Language.Levels
