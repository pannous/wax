/- A world with declarations made together: it is whole again where each fits it, and each type's block has its cases among them. -/
import growing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
variable {world : World}

/-- What a declaration adds to a world: what it declares, and its block where it is a type's. -/
abbrev Entry := Declared × Option Block
/-- The world with these, one after another. -/
def World.grown (world : World) (added : List (Int × Entry)) : World := added.foldl (fun world one => world.with one.1 one.2.1 one.2.2) world
theorem World.grown_one (added : List (Int × Entry)) (one : Int × Entry) : world.grown (added ++ [one]) = (world.grown added).with one.1 one.2.1 one.2.2 := by simp [World.grown]
theorem World.Within.here : world.Within world := ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, id, id, id, id, id⟩
theorem World.Within.then {next last : World} (one : world.Within next) (two : next.Within last) : world.Within last where
  declared is := by
    obtain ⟨now, there, kind⟩ := one.declared is
    obtain ⟨later, there', kind'⟩ := two.declared there
    refine ⟨later, there', ?_⟩
    rcases kind with is | rfl
    · exact .inl is
    · exact kind'
  block is := two.block (one.block is)
  shortcut is := two.shortcut (one.shortcut is)
  counting is := two.counting (one.counting is)
  signs is := two.signs (one.signs is)
  text is := two.text (one.text is)
  truths is := two.truths (one.truths is)
  made is := two.made (one.made is)
/-- Each of these takes an id that is free, or waits for it, in the world with those before it. -/
def World.Opens (world : World) (added : List (Int × Entry)) : Prop := ∀ (place : Nat) one, added[place]? = some one → one.1 ≠ 0 ∧ (world.grown (added.take place)).Free one.1 one.2.1
theorem World.Opens.within {added : List (Int × Entry)} (opens : world.Opens added) : world.Within (world.grown added) := by
  have each : ∀ n, n ≤ added.length → world.Within (world.grown (added.take n)) := by
    intro n
    induction n with
    | zero => intro _; simpa [World.grown] using World.Within.here
    | succ n ih =>
      intro low
      have at_ := List.getElem?_eq_getElem (show n < added.length by omega)
      rw [List.take_add_one, at_, Option.toList_some, World.grown_one]
      exact (ih (by omega)).then (World.with_within (opens n _ at_).2)
  simpa using each added.length (Nat.le_refl _)

/-- What is supposed under this id is a type without parameters. -/
def World.Word (world : World) (id : Int) : Prop := ∃ kind, world.declared id = some ⟨[], .sort (.successor .zero), kind⟩
theorem World.Word.within {larger : World} {id : Int} (h : world.Word id) (within : world.Within larger) : larger.Word id :=
  let ⟨_, known⟩ := h; let ⟨now, there, _⟩ := within.declared known; ⟨now, there⟩
/-- What takes the id of such a type is one itself. -/
theorem World.Opens.word {added : List (Int × Entry)} (opens : world.Opens added) {place : Nat} {one : Int × Entry} (is : added[place]? = some one) (word : world.Word one.1) : one.2.1.type = .sort (.successor .zero) := by
  have low := (List.getElem?_eq_some_iff.mp is).1
  have before : world.Opens (added.take place) := fun at_ other is => by
    have near : at_ < place := by have := (List.getElem?_eq_some_iff.mp is).1; simp at this; omega
    rw [List.getElem?_take_of_lt near] at is
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt near)]; exact opens at_ other is
  obtain ⟨_, known⟩ := word.within before.within
  exact (congrArg Declared.type ((opens place one is).2.1 _ known).1).symm

/-! ### What the larger world has -/

/-- A declaration no promise is: a type with its block, or what computes. -/
def Entry.Firm (one : Entry) : Prop := one.1.kind = .postulate → ∃ block, one.2 = some block
/-- Each of these is in the larger world under its id, which is its alone; all else is as it was. -/
structure World.Added (world : World) (added : List (Int × Entry)) (larger : World) : Prop where
  apart : (added.map (·.1)).Nodup
  nonzero : ∀ one ∈ added, one.1 ≠ 0
  fresh : ∀ one ∈ added, world.block one.1 = none ∧ ∀ before, world.declared one.1 = some before → before.kind = .postulate
  here : ∀ one ∈ added, larger.declared one.1 = some one.2.1 ∧ larger.block one.1 = one.2.2
  still : ∀ id, (∀ one ∈ added, one.1 ≠ id) → larger.declared id = world.declared id ∧ larger.block id = world.block id
  counting : larger.counting = world.counting
  signs : larger.signs = world.signs
  text : larger.text = world.text
  truths : larger.truths = world.truths
theorem World.Opens.added {added : List (Int × Entry)} (firm : ∀ one ∈ added, one.2.Firm) (opens : world.Opens added) : world.Added added (world.grown added) := by
  generalize long : added.length = count
  induction count generalizing added with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero long
    exact ⟨by simp, by simp, by simp, by simp, fun _ _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  | succ count ih =>
    rcases List.eq_nil_or_concat added with rfl | ⟨front, last, rfl⟩
    · simp at long
    rw [List.concat_eq_append] at *
    have front_long : front.length = count := by simpa using long
    have before := ih (added := front) (fun one among => firm one (by simp [among])) (fun place one is => by
      have := opens place one (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp is).1]; exact is)
      rwa [List.take_append_of_le_length (Nat.le_of_lt (List.getElem?_eq_some_iff.mp is).1)] at this) front_long
    obtain ⟨nonzero, free⟩ := opens front.length last (by simp)
    rw [List.take_left] at free
    have new : ∀ one ∈ front, one.1 ≠ last.1 := fun one among same => by
      obtain ⟨known, block⟩ := before.here one among
      rw [same] at known block
      have := (free.1 _ known).1
      obtain ⟨_, is⟩ := firm one (by simp [among]) (by rw [this])
      rw [free.2, is] at block; cases block
    obtain ⟨known, block⟩ := before.still last.1 new
    rw [World.grown_one]
    refine ⟨?_, ?_, ?_, ?_, ?_, before.counting, before.signs, before.text, before.truths⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨before.apart, by simp, fun id listed other is => ?_⟩
      obtain ⟨one, among, rfl⟩ := List.mem_map.mp listed
      obtain rfl : other = last.1 := by simpa using is
      exact new one among
    · intro one among
      rcases List.mem_append.mp among with among | among
      · exact before.nonzero one among
      · obtain rfl := List.mem_singleton.mp among; exact nonzero
    · intro one among
      rcases List.mem_append.mp among with among | among
      · exact before.fresh one among
      · obtain rfl := List.mem_singleton.mp among
        exact ⟨block ▸ free.2, fun was is => by rw [(free.1 was (known.trans is)).1]⟩
    · intro one among
      rcases List.mem_append.mp among with among | among
      · rw [World.with_apart (new one among), World.with_block_apart (new one among)]; exact before.here one among
      · obtain rfl := List.mem_singleton.mp among
        refine ⟨World.with_here, ?_⟩
        cases is : one.2.2 with
        | none => exact free.2
        | some block => exact World.with_block
    · intro id other
      have here := other last (by simp)
      rw [World.with_apart (Ne.symm here), World.with_block_apart (Ne.symm here)]
      exact before.still id fun one among => other one (by simp [among])
rests_on World.Opens.added
theorem World.Added.declared {added : List (Int × Entry)} {larger : World} (h : world.Added added larger) {id : Int} {declared : Declared} (is : larger.declared id = some declared) :
    (∃ block, (id, declared, block) ∈ added) ∨ world.declared id = some declared := by
  by_cases there : ∃ one ∈ added, one.1 = id
  · obtain ⟨⟨_, now, block⟩, among, rfl⟩ := there
    have := (h.here _ among).1
    rw [is] at this; cases this
    exact .inl ⟨block, among⟩
  · rw [(h.still id fun one among same => there ⟨one, among, same⟩).1] at is; exact .inr is
theorem World.Added.block {added : List (Int × Entry)} {larger : World} (h : world.Added added larger) {id : Int} {block : Block} (is : larger.block id = some block) :
    (∃ declared, (id, declared, some block) ∈ added) ∨ world.block id = some block := by
  by_cases there : ∃ one ∈ added, one.1 = id
  · obtain ⟨⟨_, now, block'⟩, among, rfl⟩ := there
    have := (h.here _ among).2
    rw [is] at this; cases this
    exact .inl ⟨now, among⟩
  · rw [(h.still id fun one among same => there ⟨one, among, same⟩).2] at is; exact .inr is
/-- What had a block has the same. -/
theorem World.Added.block_kept {added : List (Int × Entry)} {larger : World} (h : world.Added added larger) {id : Int} {block : Block} (is : world.block id = some block) : larger.block id = some block := by
  rw [(h.still id fun one among same => by have := (h.fresh one among).1; rw [same, is] at this; cases this).2, is]

/-! ### The larger world is as settled -/

theorem Block.single_is {block : Block} {id : Int} {single : Single} (is : block.single id = some single) : ∃ family case, family ∈ block.families ∧ family.id = id ∧ family.cases = [case] ∧ single = ⟨block.parameters, case.id, case.fields, block.levels, case.type, block.plain⟩ := by
  unfold Block.single at is
  split at is
  · next family_id case found =>
    have among := List.mem_of_find?_eq_some found
    have same := List.find?_some found
    refine ⟨_, case, among, by simpa using same, rfl, (Option.some.inj is).symm⟩
  · cases is
/-- What a recursor's facts must be for the world with it to be whole. -/
structure Recursor.Belongs (world : World) (facts : Recursor) : Prop where
  owner : ∃ owner, world.declared facts.of = some owner ∧ ∀ case ∈ facts.cases, case ≠ 0 ∧ ∃ made, world.declared case = some made ∧ made.levels.length = owner.levels.length
  block : ∃ block, world.block facts.of = some block
  rules : ∀ rule ∈ facts.rules, Fit world [] 0 rule ∧ rule.Among world []
  single : ∀ single, world.single facts.of = some single → facts.cases = [single.case] ∧ facts.fields = [single.fields] ∧ facts.indices = 0
/-- What declarations made together must be for the world with them to be whole: each type fits that world, as does each case, which is among them, and a type's block has it. -/
structure Belongs (names : List String) (added : List (Int × Entry)) (larger : World) : Prop where
  firm : ∀ one ∈ added, one.2.Firm
  levels : ∀ one ∈ added, one.2.1.levels = names
  types : ∀ one ∈ added, Fit larger [] 0 one.2.1.type ∧ one.2.1.type.Founded larger
  kinds : ∀ one ∈ added, one.2.1.kind = .postulate ∨ (∃ of fields declared block, one.2.1.kind = .case of fields ∧ (of, declared, some block) ∈ added ∧ ∀ single, block.single of = some single → single.case = one.1 ∧ single.fields = fields) ∨ ∃ facts, one.2.1.kind = .recursor facts ∧ facts.Belongs larger
  blocks : ∀ id declared block, (id, declared, some block) ∈ added → block.levels = names ∧ (block.plain = true → ∃ family case, block.families = [family] ∧ family.indices = 0 ∧ family.cases = [case]) ∧ (∃ family ∈ block.families, family.id = id) ∧
    ∀ family ∈ block.families, ∀ case ∈ family.cases, ∃ declared, (case.id, declared, none) ∈ added ∧ declared.type = case.type
theorem World.Settled.grown (settled : world.Settled) {names : List String} {added : List (Int × Entry)} (opens : world.Opens added) (belongs : Belongs names added (world.grown added)) : (world.grown added).Settled := by
  have within := opens.within
  have h := opens.added belongs.firm
  generalize world.grown added = larger at *
  have whole := settled.whole
  have unnamed : larger.declared 0 = none := by rw [(h.still 0 fun one among => h.nonzero one among).1]; exact whole.unnamed
  have fits : ∀ {term : Term}, Fit world [] 0 term → term.Founded world → Fit larger [] 0 term := fun fit found => fit.wider within found
  have kept : ∀ {other before}, world.declared other = some before → ∃ now, larger.declared other = some now ∧ now.levels = before.levels := fun {other before} is => let ⟨_, there, _⟩ := within.declared (names := before.levels) (type := before.type) (kind := before.kind) is; ⟨_, there, rfl⟩
  have single_old : ∀ {id block single}, world.block id = some block → larger.single id = some single → world.single id = some single := fun {id block single} was is => by
    simpa only [World.single, h.block_kept was, was] using is
  have recursor : ∀ {one : Int × Entry} {facts}, one ∈ added → one.2.1.kind = .recursor facts → facts.Belongs larger := fun {one facts} among is => by
    rcases belongs.kinds one among with a | ⟨_, _, _, _, a, _⟩ | ⟨_, a, right⟩ <;> rw [is] at a <;> cases a
    exact right
  have not_value : ∀ {one : Int × Entry} {value}, one ∈ added → one.2.1.kind ≠ .value value := fun {one value} among is => by
    rcases belongs.kinds one among with a | ⟨_, _, _, _, a, _⟩ | ⟨_, a, _⟩ <;> rw [is] at a <;> cases a
  have structure_ : ∀ {id single}, larger.single id = some single → (∃ declared, (id, declared) ∈ added.map (fun one => (one.1, one.2.1)) ∧ ∃ case, single.type = case ∧ single.levels = names ∧ Fit larger [] 0 case ∧ case.Founded larger) ∨ world.single id = some single := fun {id single} is => by
    obtain ⟨block, block_is, single_is⟩ := Option.bind_eq_some_iff.mp is
    rcases h.block block_is with ⟨declared, among⟩ | was
    · obtain ⟨family, case, family_in, _, cases_are, rfl⟩ := Block.single_is single_is
      obtain ⟨levels, _, _, all⟩ := belongs.blocks _ _ _ among
      obtain ⟨made, made_in, type_is⟩ := all family family_in case (by simp [cases_are])
      obtain ⟨fit, founded⟩ := belongs.types _ made_in
      simp only [type_is] at fit founded
      exact .inl ⟨declared, List.mem_map.mpr ⟨_, among, rfl⟩, case.type, rfl, levels, fit, founded⟩
    · exact .inr (single_old was is)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(h.still 0 fun one among => h.nonzero one among).1]; exact whole.unnamed
  · intro other now is
    rcases h.declared is with ⟨_, among⟩ | is
    · exact (belongs.types _ among).1
    · exact fits (whole.types _ _ is) (settled.types _ _ is)
  · intro other now value is value_is
    rcases h.declared is with ⟨_, among⟩ | is
    · exact absurd value_is (not_value among)
    · exact fits (whole.values _ _ _ is value_is) (settled.values _ _ _ is value_is)
  · intro other now facts is facts_is rule among_
    rcases h.declared is with ⟨_, among⟩ | is
    · exact ((recursor among facts_is).rules rule among_).1
    · exact (whole.rules _ _ _ is facts_is _ among_).among within unnamed ((settled.rules _ _ _ is facts_is).1 _ among_)
  · intro other now facts is facts_is
    rcases h.declared is with ⟨_, among⟩ | is
    · obtain ⟨owner, known, each⟩ := (recursor among facts_is).owner
      exact ⟨owner, known, fun case among => ⟨(each case among).1, fun made made_is => let ⟨_, is, long⟩ := (each case among).2; by cases is.symm.trans made_is; exact long⟩⟩
    · obtain ⟨owner, known, each⟩ := whole.cases _ _ _ is facts_is
      obtain ⟨owner', known', same⟩ := kept known
      refine ⟨owner', known', fun case among => ⟨(each case among).1, fun made made_is => ?_⟩⟩
      obtain ⟨before, before_is⟩ := (settled.rules _ _ _ is facts_is).2 case among
      obtain ⟨now', now_is, same'⟩ := kept before_is
      rw [now_is] at made_is
      obtain rfl := Option.some.inj made_is
      rw [same', same, (each case among).2 _ before_is]
  · intro other now facts single is facts_is single_is
    rcases h.declared is with ⟨_, among⟩ | is
    · exact (recursor among facts_is).single single single_is
    · obtain ⟨_, was⟩ := (settled.owners _ _ is).1 _ facts_is
      exact whole.singles _ _ _ _ is facts_is (single_old was single_is)
  · intro other now of fields single is case_is single_is
    rcases h.declared is with ⟨_, among⟩ | is
    · rcases belongs.kinds _ among with a | ⟨of', fields', declared, block, a, owner_in, right⟩ | ⟨_, a, _⟩
      · rw [case_is] at a; cases a
      · obtain ⟨rfl, rfl⟩ : of = of' ∧ fields = fields' := by rw [case_is] at a; cases a; exact ⟨rfl, rfl⟩
        exact right single (by simpa only [World.single, (h.here _ owner_in).2, Option.bind_some] using single_is)
      · rw [case_is] at a; cases a
    · obtain ⟨_, was⟩ := (settled.owners _ _ is).2 _ _ case_is
      exact whole.made _ _ _ _ _ is case_is (single_old was single_is)
  · intro other block is plain
    rcases h.block is with ⟨_, among⟩ | is
    · exact (belongs.blocks _ _ _ among).2.1 plain
    · exact whole.plain _ _ is plain
  · intro yes no is
    rw [h.truths] at is
    exact ⟨fits (whole.truths _ _ is).1 (settled.truths _ _ is).1, fits (whole.truths _ _ is).2 (settled.truths _ _ is).2⟩
  · intro counting is term among
    rw [h.counting] at is
    exact fits (whole.counting _ is _ among) (settled.counting _ is _ among)
  · intro natural negative is
    rw [h.signs] at is
    exact ⟨fits (whole.signs _ _ is).1 (settled.signs _ _ is).1, fits (whole.signs _ _ is).2 (settled.signs _ _ is).2⟩
  · intro other single is
    rcases structure_ is with ⟨declared, listed, _, rfl, levels, fit, _⟩ | is
    · obtain ⟨one, among, same⟩ := List.mem_map.mp listed
      cases same
      exact ⟨fit, _, (h.here _ among).1, by rw [belongs.levels _ among, levels]⟩
    · obtain ⟨fit, owner, known, long⟩ := whole.structures _ _ is
      obtain ⟨now, now_is, same⟩ := kept known
      exact ⟨fits fit (settled.structures _ _ is), now, now_is, by rw [same, long]⟩
  · intro type is
    rw [h.text] at is
    exact fits (whole.literals _ is) (settled.literals _ is)
  · intro counting is term among
    rw [h.counting] at is
    obtain ⟨other, before, rfl, nonzero, known, none⟩ := whole.bare _ is _ among
    obtain ⟨now, now_is, same⟩ := kept known
    exact ⟨other, now, rfl, nonzero, now_is, by rw [same, none]⟩
  · intro other block family case is among own case_among
    rcases h.block is with ⟨declared, there⟩ | is
    · obtain ⟨made, made_in, _⟩ := (belongs.blocks _ _ _ there).2.2.2 family among case case_among
      exact ⟨_, _, (h.here _ there).1, (h.here _ made_in).1, by rw [belongs.levels _ there, belongs.levels _ made_in]⟩
    · obtain ⟨owner, made, owner_is, made_is, long⟩ := whole.families other block family case is among own case_among
      obtain ⟨owner', owner_now, same⟩ := kept owner_is
      obtain ⟨made', made_now, same'⟩ := kept made_is
      exact ⟨owner', made', owner_now, made_now, by rw [same, same', long]⟩
  · intro other now is
    rcases h.declared is with ⟨_, among⟩ | is
    · exact (belongs.types _ among).2
    · exact (settled.types _ _ is).wider within
  · intro other now value is value_is
    rcases h.declared is with ⟨_, among⟩ | is
    · exact absurd value_is (not_value among)
    · exact (settled.values _ _ _ is value_is).wider within
  · intro other now facts is facts_is
    rcases h.declared is with ⟨_, among⟩ | is
    · exact ⟨fun rule inside => ((recursor among facts_is).rules rule inside).2, fun case inside => let ⟨_, _, each⟩ := (recursor among facts_is).owner; let ⟨made, is, _⟩ := (each case inside).2; ⟨made, is⟩⟩
    · obtain ⟨rules, cases⟩ := settled.rules _ _ _ is facts_is
      exact ⟨fun rule among => (rules rule among).wider within, fun case among => let ⟨_, known⟩ := cases case among; let ⟨now, now_is, _⟩ := kept known; ⟨now, now_is⟩⟩
  · intro yes no is
    rw [h.truths] at is
    exact ⟨(settled.truths _ _ is).1.wider within, (settled.truths _ _ is).2.wider within⟩
  · intro counting is term among
    rw [h.counting] at is
    exact (settled.counting _ is _ among).wider within
  · intro natural negative is
    rw [h.signs] at is
    exact ⟨(settled.signs _ _ is).1.wider within, (settled.signs _ _ is).2.wider within⟩
  · intro other single is
    rcases structure_ is with ⟨_, _, _, rfl, _, _, founded⟩ | is
    · exact founded
    · exact (settled.structures _ _ is).wider within
  · intro type is
    rw [h.text] at is
    exact (settled.literals _ is).wider within
  · intro other block is
    rcases h.block is with ⟨_, among⟩ | is
    · exact (belongs.blocks _ _ _ among).2.2.1
    · exact settled.owned _ _ is
  · intro other now is
    rcases h.declared is with ⟨_, among⟩ | is
    · refine ⟨fun _ facts_is => (recursor among facts_is).block, fun of fields case_is => ?_⟩
      rcases belongs.kinds _ among with a | ⟨_, _, _, block, a, owner_in, _⟩ | ⟨_, a, _⟩
      · rw [case_is] at a; cases a
      · rw [case_is] at a; cases a; exact ⟨block, (h.here _ owner_in).2⟩
      · rw [case_is] at a; cases a
    · have old := settled.owners _ _ is
      exact ⟨fun facts facts_is => let ⟨block, was⟩ := old.1 facts facts_is; ⟨block, h.block_kept was⟩, fun of fields case_is => let ⟨block, was⟩ := old.2 of fields case_is; ⟨block, h.block_kept was⟩⟩
rests_on World.Settled.grown
end Language.Kernel
