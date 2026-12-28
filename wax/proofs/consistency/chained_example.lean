/- A world that holds the truths: what `consistent_linked` asks is met. -/
import chained
namespace Language.Kernel
/-! ### A world grown by more declarations at once -/

theorem grown_apart : ∀ {added : List (Int × Entry)} {world : World} {id : Int}, id ∉ added.map (·.1) → (world.grown added).declared id = world.declared id ∧ (world.grown added).block id = world.block id
  | [], _, _, _ => ⟨rfl, rfl⟩
  | one :: added, world, id, apart => by
    simp only [List.map_cons, List.mem_cons, not_or] at apart
    obtain ⟨a, b⟩ := grown_apart (world := world.with one.1 one.2.1 one.2.2) apart.2
    exact ⟨a.trans (World.with_apart apart.1), b.trans (World.with_block_apart apart.1)⟩
theorem grown_here : ∀ {added : List (Int × Entry)} {world : World}, (added.map (·.1)).Nodup → ∀ one ∈ added, (world.grown added).declared one.1 = some one.2.1 ∧ (world.grown added).block one.1 = (match one.2.2 with | none => world.block one.1 | some block => some block)
  | first :: added, world, distinct, one, among => by
    simp only [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp among with rfl | among
    · obtain ⟨a, b⟩ := grown_apart (world := world.with one.1 one.2.1 one.2.2) distinct.1
      exact ⟨a.trans World.with_here, b.trans (by cases is : one.2.2 <;> simp [World.with])⟩
    · obtain ⟨a, b⟩ := grown_here (world := world.with first.1 first.2.1 first.2.2) distinct.2 one among
      have apart : one.1 ≠ first.1 := fun same => distinct.1 (same ▸ List.mem_map_of_mem among)
      exact ⟨a, b.trans (by rw [World.with_block_apart apart])⟩
theorem grown_rest : ∀ {added : List (Int × Entry)} {world : World}, (world.grown added).counting = world.counting ∧ (world.grown added).text = world.text ∧ (world.grown added).truths = world.truths ∧ (world.grown added).signs = world.signs ∧ (world.grown added).shortcut = world.shortcut ∧ (world.grown added).made = world.made
  | [], _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | one :: added, world => grown_rest (added := added) (world := world.with one.1 one.2.1 one.2.2)
/-! ### The two truths -/

/-- Two cases that hold nothing, taken apart into every level. -/
def truth : Links := ⟨[], .successor .zero, 1, [(2, false), (3, false)], 4, true, false, false⟩
theorem truth_right : truth.Right where
  distinct := by decide
  apart := by decide
  own := by simp [truth, Level.parameters]
  anywhere := fun _ => .inl fun _ => by simp [truth, Level.value]
  plain := by simp [truth]
  k := by simp [truth]
  single := by simp [truth]
def truthful : World := World.empty.grown truth.added
theorem truthful_declared {id : Int} {declared : Declared} (is : truthful.declared id = some declared) : (id, declared) ∈ truth.added.map fun one => (one.1, one.2.1) := by
  by_cases among : id ∈ truth.added.map (·.1)
  · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
    cases (grown_here (world := World.empty) truth_right.apart one inside).1.symm.trans is
    exact List.mem_map.mpr ⟨one, inside, rfl⟩
  · rw [truthful, (grown_apart among).1] at is; cases is
theorem truthful_block {id : Int} {block : Block} (is : truthful.block id = some block) : id = 1 ∧ block = truth.block := by
  by_cases among : id ∈ truth.added.map (·.1)
  · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
    have := (grown_here (world := World.empty) truth_right.apart one inside).2.symm.trans is
    simp only [Links.added, truth, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl
    · exact ⟨rfl, (Option.some.inj this).symm⟩
    all_goals cases this
  · rw [truthful, (grown_apart among).2] at is; cases is
theorem truthful_settled : truthful.Settled := by
  have rest := grown_rest (added := truth.added) (world := World.empty)
  have single : ∀ id, truthful.single id = none := fun id => by
    cases is : truthful.block id with
    | none => simp [World.single, is]
    | some block => obtain ⟨rfl, rfl⟩ := truthful_block is; simp only [World.single, is]; rfl
  have here := fun one inside => (grown_here (world := World.empty) truth_right.apart one inside).1
  have d1 : truthful.declared 1 = _ := here (1, _, _) List.mem_cons_self
  have d2 : truthful.declared 2 = _ := here (2, _, none) (.tail _ (.head _))
  have d3 : truthful.declared 3 = _ := here (3, _, none) (.tail _ (.tail _ (.head _)))
  have b1 : truthful.block 1 = some truth.block := (grown_here (world := World.empty) truth_right.apart (1, _, _) List.mem_cons_self).2
  have cases_ {id : Int} {declared : Declared} (is : truthful.declared id = some declared) : (id = 1 ∧ declared = ⟨[], Term.sort truth.level, .postulate⟩) ∨ ((id = 2 ∨ id = 3) ∧ declared = ⟨[], truth.word 1, .case 1 0⟩) ∨ id = 4 ∧ declared = ⟨truth.levels, truth.recursor_type, .recursor truth.facts⟩ := by
    have := truthful_declared is
    simp only [Links.added, truth, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨.inl rfl, rfl⟩)
    · exact .inr (.inl ⟨.inr rfl, rfl⟩)
    · exact .inr (.inr ⟨rfl, rfl⟩)
  have constant {id : Int} (is : id = 1 ∨ id = 2 ∨ id = 3) : ∀ declared, truthful.declared id = some declared → 0 = declared.levels.length := by
    rcases is with rfl | rfl | rfl <;> intro declared is <;> rcases cases_ is with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> first | rfl | (simp at a)
  have fit_type : Fit truthful [] 0 truth.recursor_type := by
    simp [truth, Links.recursor_type, Links.over, Links.motive, Links.minor, Links.word, Links.into, List.range_succ, Fit]
    exact ⟨constant (.inl rfl), constant (.inr (.inl rfl)), constant (.inr (.inr rfl)), constant (.inl rfl)⟩
  have fit_rules : ∀ rule ∈ truth.facts.rules, Fit truthful [] 0 rule := by
    simp [truth, Links.facts, Links.rule, Links.over, Links.motive, Links.minor, Links.word, Links.into, List.range_succ, Fit]
    exact ⟨constant (.inl rfl), constant (.inr (.inl rfl)), constant (.inr (.inr rfl))⟩
  have type_founded : truth.recursor_type.Founded truthful := by
    simp [truth, Links.recursor_type, Links.over, Links.motive, Links.minor, Links.word, Links.into, List.range_succ, Term.Founded, Term.named, d1, d2, d3]
  have rules_founded : ∀ rule ∈ truth.facts.rules, rule.Among truthful [] := by
    simp [truth, Links.facts, Links.rule, Links.over, Links.motive, Links.minor, Links.word, Links.into, List.range_succ, Term.Among, Term.named]
    rintro a _ (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact .inr ⟨_, d1⟩
    · exact .inr ⟨_, d2⟩
    · exact .inr ⟨_, d3⟩
  have none_ : truthful.counting = none ∧ truthful.text = none ∧ truthful.truths = none ∧ truthful.signs = none := ⟨rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1⟩
  have facts_ {id : Int} {declared : Declared} {facts : Recursor} (is : truthful.declared id = some declared) (kind : declared.kind = .recursor facts) : facts = truth.facts ∧ declared.levels = truth.levels := by
    rcases cases_ is with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases kind; exact ⟨rfl, rfl⟩
  have value_ {id : Int} {declared : Declared} {value : Term} (is : truthful.declared id = some declared) (kind : declared.kind = .value value) : False := by
    rcases cases_ is with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases kind
  refine {
    whole := {
      unnamed := (grown_apart (world := World.empty) (added := truth.added) (by simp [Links.added, truth])).1
      types := fun id declared is => by
        rcases cases_ is with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact trivial
        · exact constant (.inl rfl)
        · exact fit_type
      values := fun _ _ _ is kind => (value_ is kind).elim
      rules := fun _ _ _ is kind => (facts_ is kind).1 ▸ fit_rules
      cases := fun _ _ _ is kind => by
        obtain rfl := (facts_ is kind).1
        refine ⟨_, d1, fun case among => ?_⟩
        have : case = 2 ∨ case = 3 := by simpa [Links.facts, truth] using among
        exact ⟨by rcases this with rfl | rfl <;> decide, fun made is => (constant (.inr this) _ is).symm⟩
      singles := fun _ _ _ _ _ _ known => by rw [single] at known; cases known
      made := fun _ _ _ _ _ _ _ known => by rw [single] at known; cases known
      plain := fun _ _ known plain => by obtain ⟨_, rfl⟩ := truthful_block known; cases plain
      truths := by simp [none_]
      counting := by simp [none_]
      signs := by simp [none_]
      structures := by simp [single]
      literals := by simp [none_]
      bare := by simp [none_]
      families := fun id block family case known among same inside => by
        obtain ⟨rfl, rfl⟩ := truthful_block known
        obtain rfl := List.mem_singleton.mp among
        have : case.id = 2 ∨ case.id = 3 := by
          simp [truth] at inside
          rcases inside with rfl | rfl <;> simp
        rcases this with is | is
        · exact ⟨_, ⟨[], truth.word 1, .case 1 0⟩, d1, by rw [is]; exact d2, rfl⟩
        · exact ⟨_, ⟨[], truth.word 1, .case 1 0⟩, d1, by rw [is]; exact d3, rfl⟩ }
    types := fun id declared is => by
      rcases cases_ is with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · simp [Term.Founded, Term.named]
      · simp [Term.Founded, Term.named, Links.word, d1]
      · exact type_founded
    values := fun _ _ _ is kind => (value_ is kind).elim
    rules := fun _ _ _ is kind => by
      obtain rfl := (facts_ is kind).1
      refine ⟨?_, fun case among => ?_⟩
      · exact rules_founded
      · have : case = 2 ∨ case = 3 := by simpa [Links.facts, truth] using among
        rcases this with rfl | rfl
        · exact ⟨_, d2⟩
        · exact ⟨_, d3⟩
    truths := by simp [none_]
    counting := by simp [none_]
    signs := by simp [none_]
    structures := by simp [single]
    literals := by simp [none_]
    owned := fun id block known => by obtain ⟨rfl, rfl⟩ := truthful_block known; exact ⟨_, List.mem_singleton_self _, rfl⟩
    owners := fun id declared is => ⟨fun facts kind => by obtain rfl := (facts_ is kind).1; exact ⟨_, b1⟩, fun of fields kind => by
      rcases cases_ is with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases kind
      exact ⟨_, b1⟩⟩ }
/-- It is as `consistent_linked` asks. -/
theorem truthful_linked : truthful.Linked [truth] [] [] where
  stand := fun links among => by
    cases List.mem_singleton.mp among
    exact ⟨truth_right, fun one inside => (grown_here truth_right.apart one inside).1, (grown_here truth_right.apart (1, _, _) List.mem_cons_self).2⟩
  apart := by simp
  blocks := fun id known => by obtain ⟨_, known⟩ := Option.ne_none_iff_exists'.mp known; exact .inl ⟨_, List.mem_singleton_self _, (truthful_block known).1⟩
  patterned := nofun
  distinct := .nil
  between := nofun
  equated := nofun
  equalities_apart := .nil
  beside := nofun
  signs := grown_rest.2.2.2.1
  shortcuts := fun _ _ is => by rw [truthful, grown_rest.2.2.2.2.1] at is; exact is
  settled := truthful_settled
  counts := fun _ is => by rw [truthful, grown_rest.1] at is; cases is
  texts := fun _ is => by rw [truthful, grown_rest.2.1] at is; cases is
  truths := fun _ _ is => by rw [truthful, grown_rest.2.2.1] at is; cases is
theorem truthful_stepped : truthful.Stepped (fun _ => none) (grounds [truth] [] []) where
  each := fun id declared is => .inl (.inl ⟨truth, List.mem_singleton_self _, by obtain ⟨one, inside, same⟩ := List.mem_map.mp (truthful_declared is); cases same; exact List.mem_map_of_mem inside⟩)
  founded := ⟨fun _ => ⟨_, fun _ ⟨_, is, _⟩ => by cases is⟩⟩
theorem truthful_proves_no_falsehood : ¬ ∃ proof, Typed truthful .none proof falsehood :=
  consistent_linked_plain truthful_linked truthful_stepped fun id declared is kind => by
    have := truthful_declared is
    simp only [Links.added, truth, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; rw [show truthful.block 1 = some truth.block from (grown_here (world := World.empty) truth_right.apart (1, _, _) List.mem_cons_self).2]; nofun
    all_goals cases kind
#print axioms truthful_proves_no_falsehood
end Language.Kernel
