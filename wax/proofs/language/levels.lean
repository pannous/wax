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

abbrev Count := wax "int"
abbrev Named := @Wax.«?» Text
noncomputable abbrev undecided : Level → Named := wax "undecided (Level) -> text?"
noncomputable abbrev atLeast : Level → Named → Count → Answer := wax "at_least (Level, text?, int) -> bool"
noncomputable abbrev plainAtMost : Level → Count → Level → Answer := wax "plain_at_most (Level, int, Level) -> bool"

/-- wax's `a and b` and `a or b` as the exported bodies hold them. -/
theorem both_yes {a b : Answer} (h : @«Wax».«bool».rec (fun _ => Answer) .«no» b a = .«yes») : a = .«yes» ∧ b = .«yes» := by
  rcases yes_or_no a with y | n
  · rw [y] at h; exact ⟨y, h⟩
  · rw [n] at h; cases h
theorem either_yes {a b : Answer} (h : @«Wax».«bool».rec (fun _ => Answer) b .«yes» a = .«yes») : a = .«yes» ∨ b = .«yes» := by
  rcases yes_or_no a with y | n
  · exact .inl y
  · rw [n] at h; exact .inr h
theorem equalTexts (a b : Text) : (wax "== (text, text) -> bool" : Text → Text → Answer) a b = .«yes» ↔ a = b := by
  change (if a = b then Wax.«bool».«yes» else Wax.«bool».«no») = _ ↔ _
  split <;> simp_all
theorem atMost_ints {a b : Count} (h : (wax "<= (int, int) -> bool" : Count → Count → Answer) a b = .«yes») : Wax.toInt a ≤ Wax.toInt b := by
  have is := Wax.not_above_is a b
  rw [show Wax.«·not_above» a b = .«yes» from h] at is
  exact of_decide_eq_true is.symm

theorem none_above {a : Count} (h : (wax "<= (int, int) -> bool" : Count → Count → Answer) a (.«natural» 0) = .«yes») : Wax.toInt a ≤ 0 := atMost_ints h

/-- The number of a named parameter, 0 where none is named. -/
noncomputable def named (given : Text → Nat) (parameter : Named) : Nat := by
  cases parameter with
  | «none» => exact 0
  | «some» name => exact given name

/-- Where the kernel finds a parameter with a number added in a level, the level is at least that. -/
theorem atLeast_sound (given : Text → Nat) (parameter : Named) (level : Level) :
    ∀ added, atLeast level parameter added = .«yes» → named given parameter + Wax.toInt added ≤ value given level := by
  induction level with
  | «Zero» =>
    intro added h
    obtain ⟨alone, least⟩ := both_yes h
    have := none_above least
    cases parameter with
    | «none» => show ((0 : Nat) : Int) + _ ≤ ((0 : Nat) : Int); simpa using this
    | «some» name => cases alone
  | «Successor» of ih =>
    intro added h
    have := ih _ h
    rw [show Wax.toInt ((wax "- (int, int) -> int" : Count → Count → Count) added (.«natural» 1)) = _ from Wax.subtracted_is added (.«natural» 1)] at this
    show _ ≤ ((value given of + 1 : Nat) : Int)
    have one : Wax.toInt (.«natural» 1) = 1 := rfl
    omega
  | «Max» left right hl hr =>
    intro added h
    show _ ≤ ((max (value given left) (value given right) : Nat) : Int)
    rcases either_yes h with h | h
    · have := hl _ h; omega
    · have := hr _ h; omega
  | «Imax» left right _ _ => intro added h; cases h
  | «Parameter» name =>
    intro added h
    obtain ⟨least, same⟩ := both_yes h
    have := none_above least
    show _ ≤ ((given name : Nat) : Int)
    cases parameter with
    | «none» => show ((0 : Nat) : Int) + _ ≤ _; omega
    | «some» wanted =>
      have : name = wanted := (equalTexts _ _).mp same
      subst this
      show ((given name : Nat) : Int) + _ ≤ _; omega

/-- Where the kernel compares two levels part by part and answers yes, the first is at most the second, whatever numbers
    the parameters are given. -/
theorem plainAtMost_sound (given : Text → Nat) (b a : Level) :
    ∀ added, plainAtMost a added b = .«yes» → (value given a : Int) + Wax.toInt added ≤ value given b := by
  induction a with
  | «Zero» => intro added h; exact atLeast_sound given .«none» b added h
  | «Successor» of ih =>
    intro added h
    have := ih _ h
    rw [show Wax.toInt ((wax "+ (int, int) -> int" : Count → Count → Count) added (.«natural» 1)) = _ from Wax.sum_is added (.«natural» 1)] at this
    show ((value given of + 1 : Nat) : Int) + _ ≤ _
    have one : Wax.toInt (.«natural» 1) = 1 := rfl
    omega
  | «Max» left right hl hr =>
    intro added h
    obtain ⟨l, r⟩ := both_yes h
    have := hl _ l; have := hr _ r
    show ((max (value given left) (value given right) : Nat) : Int) + _ ≤ _; omega
  | «Imax» left right _ _ => intro added h; cases h
  | «Parameter» name => intro added h; exact atLeast_sound given (.«some» name) b added h

/-- The last step of the kernel's `level_at_most`: two levels simplified and compared part by part. A yes means the first
    level is at most the second for all numbers of the parameters. -/
theorem lastStep_sound (given : Text → Nat) (a b : Level) (h : plainAtMost (simplified a) (.«natural» 0) (simplified b) = .«yes») :
    value given a ≤ value given b := by
  have := plainAtMost_sound given _ _ _ h
  rw [simplified_value, simplified_value, show Wax.toInt (.«natural» 0) = 0 from rfl] at this
  omega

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

/-- A yes means the first level is at most the second for all numbers of the parameters. -/
def Sound (compare : Level → Level → Answer) : Prop :=
  ∀ a b, compare a b = .«yes» → ∀ given : Text → Nat, value given a ≤ value given b

/-- The two calls a split makes: yes to both gives the bound for every number of the parameter split. -/
theorem split_sound (first : FirstItem) (compare : Level → Level → Answer) (sound : Sound compare) (split : Text) (a b : Level)
    (at_zero : compare (levelWith a (.«item» split .«empty») (.«item» .«Zero» .«empty»))
      (levelWith b (.«item» split .«empty») (.«item» .«Zero» .«empty»)) = .«yes»)
    (above : compare (levelWith a (.«item» split .«empty») (.«item» (.«Successor» (.«Parameter» split)) .«empty»))
      (levelWith b (.«item» split .«empty») (.«item» (.«Successor» (.«Parameter» split)) .«empty»)) = .«yes»)
    (given : Text → Nat) : value given a ≤ value given b := by
  cases held : given split with
  | zero =>
    have h := sound _ _ at_zero given
    rw [levelWith_value first, levelWith_value first] at h
    have same : regiven given split (value given .«Zero») = given := by
      funext name; unfold regiven; split
      · next e => rw [← e, held]; rfl
      · rfl
    rwa [same] at h
  | succ below =>
    have h := sound _ _ above (regiven given split below)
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
    (h : splitAnswer compare split a b = .«yes») (given : Text → Nat) : value given a ≤ value given b := by
  unfold splitAnswer at h
  rcases yes_or_no (compare (levelWith a (.«item» split .«empty») (.«item» .«Zero» .«empty»))
      (levelWith b (.«item» split .«empty») (.«item» .«Zero» .«empty»))) with z | z
  · rw [z] at h; exact split_sound first compare sound split a b z h given
  · rw [z] at h; cases h

/-- The body chooses a parameter that decides an Imax of the first level, else of the second, else compares part by part. -/
noncomputable def splitOn (compare : Level → Level → Answer) (found : @Wax.«?» Text) (a b : Level) (otherwise : Answer) : Answer :=
  @«Wax».«bool».rec (fun _ => Answer) otherwise
    (splitAnswer compare (@Wax.«?».rec Text (fun _ => Text) (Wax.«Fail» Text) (fun name => name) found) a b)
    ((wax "present (text?) -> bool" : @Wax.«?» Text → Answer) found)

theorem atMostStep_body (compare : Level → Level → Answer) (a b : Level) :
    atMostStep compare a b = splitOn compare (undecided (simplified a)) (simplified a) (simplified b)
      (splitOn compare (undecided (simplified b)) (simplified a) (simplified b) (plainAtMost (simplified a) (.«natural» 0) (simplified b))) := rfl

/-- The body of `level_at_most` keeps soundness: answered soundly where it calls itself, it answers soundly. -/
theorem atMostStep_sound (first : FirstItem) (compare : Level → Level → Answer) (sound : Sound compare) :
    Sound (atMostStep compare) := by
  intro a b h given
  rw [← simplified_value given a, ← simplified_value given b]
  rw [atMostStep_body] at h
  cases left : undecided (simplified a) with
  | «some» split => rw [left] at h; exact splitAnswer_sound first compare sound split _ _ h given
  | «none» =>
    rw [left] at h
    cases right : undecided (simplified b) with
    | «some» split => rw [right] at h; exact splitAnswer_sound first compare sound split _ _ h given
    | «none» =>
      rw [right] at h
      rw [simplified_value, simplified_value]; exact lastStep_sound given a b h

/-- `level_at_most` run to a depth: its calls of itself deeper than that answer no. -/
noncomputable def atMostRun : Nat → Level → Level → Answer
  | 0 => fun _ _ => .«no»
  | depth + 1 => atMostStep (atMostRun depth)

theorem atMostRun_sound (first : FirstItem) (depth : Nat) : Sound (atMostRun depth) := by
  induction depth with
  | zero => intro _ _ h; cases h
  | succ depth ih => exact atMostStep_sound first _ ih

/-- What a yes of the running function means: some depth of its own body gives it. -/
def EndingRuns : Prop := ∀ a b, levelAtMost a b = .«yes» → ∃ depth, atMostRun depth a b = .«yes»

theorem levelAtMost_sound (first : FirstItem) (runs : EndingRuns) : Sound levelAtMost := fun a b h =>
  have ⟨depth, yes⟩ := runs a b h
  atMostRun_sound first depth a b yes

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
theorem levelsEqual_sound (first : FirstItem) (runs : EndingRuns) (a b : Level) (h : levelsEqual a b = .«yes»)
    (given : Text → Nat) : value given a = value given b := by
  change @«Wax».«bool».rec (fun _ => Answer) (@«Wax».«bool».rec (fun _ => Answer) .«no» (levelAtMost b a) (levelAtMost a b))
    (levelSame a b) (levelSame a b) = .«yes» at h
  rcases yes_or_no (levelSame a b) with y | n
  · rw [levelSame_sound a b y]
  · rw [n] at h
    obtain ⟨below, above⟩ := both_yes h
    exact Nat.le_antisymm (levelAtMost_sound first runs a b below given)
      (levelAtMost_sound first runs b a above given)

rests_on isZero_sound
rests_on neverZero_sound
rests_on simplified_value
rests_on imaxLevel_value
rests_on lastStep_sound
rests_on levelAtMost_sound
rests_on levelsEqual_sound
end Language.Levels
