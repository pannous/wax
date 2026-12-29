/- A world that holds the equality, `Equal(T, a, b)`, with its recursor: what `consistent_world` asks is met. -/
import chained_example
namespace Language.Kernel

def equality : Equating := ⟨"u", 1, 2, 3⟩
theorem equality_right : equality.Right := by unfold Equating.Right; decide
theorem equality_apart : (equality.added.map (·.1)).Nodup := equality_right
def equal_world : World := World.empty.grown equality.added
theorem equal_declared {id : Int} {declared : Declared} (is : equal_world.declared id = some declared) : (id = 1 ∧ declared = ⟨["u"], equality.header, .postulate⟩) ∨ (id = 2 ∧ declared = ⟨["u"], equality.case_type, .case 1 0⟩) ∨ id = 3 ∧ declared = ⟨equality.levels, equality.recursor_type, .recursor equality.facts⟩ := by
  by_cases among : id ∈ equality.added.map (·.1)
  · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
    cases (grown_here (world := World.empty) equality_apart one inside).1.symm.trans is
    simp only [Equating.added, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr ⟨rfl, rfl⟩)
  · rw [equal_world, (grown_apart among).1] at is; cases is
theorem equal_block {id : Int} {block : Block} (is : equal_world.block id = some block) : id = 1 ∧ block = equality.block := by
  by_cases among : id ∈ equality.added.map (·.1)
  · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
    have := (grown_here (world := World.empty) equality_apart one inside).2.symm.trans is
    simp only [Equating.added, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · exact ⟨rfl, (Option.some.inj this).symm⟩
    all_goals cases this
  · rw [equal_world, (grown_apart among).2] at is; cases is
theorem equal_here : equality.Declared equal_world := ⟨fun one inside => (grown_here equality_apart one inside).1, (grown_here (world := World.empty) equality_apart (1, _, some equality.block) List.mem_cons_self).2⟩
theorem equal_settled : equal_world.Settled := by
  have rest := grown_rest (added := equality.added) (world := World.empty)
  have single : ∀ id, equal_world.single id = none := fun id => by
    cases is : equal_world.block id with
    | none => simp [World.single, is]
    | some block => obtain ⟨rfl, rfl⟩ := equal_block is; simp only [World.single, is]; rfl
  have d1 : equal_world.declared 1 = _ := equal_here.type_is
  have d2 : equal_world.declared 2 = _ := equal_here.case_is
  have none_ : equal_world.counting = none ∧ equal_world.text = none ∧ equal_world.truths = none ∧ equal_world.signs = none := ⟨rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1⟩
  have facts_ {id : Int} {declared : Declared} {facts : Recursor} (is : equal_world.declared id = some declared) (kind : declared.kind = .recursor facts) : facts = equality.facts := by
    rcases equal_declared is with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases kind; rfl
  have value_ {id : Int} {declared : Declared} {value : Term} (is : equal_world.declared id = some declared) (kind : declared.kind = .value value) : False := by
    rcases equal_declared is with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases kind
  have one_level {id : Int} (is : id = 1 ∨ id = 2) : ∀ declared, equal_world.declared id = some declared → 1 = declared.levels.length := by
    rcases is with rfl | rfl <;> intro declared is <;> [cases d1.symm.trans is; cases d2.symm.trans is] <;> rfl
  have fit : Fit equal_world [] 0 equality.header ∧ Fit equal_world [] 0 equality.case_type ∧ Fit equal_world [] 0 equality.recursor_type ∧ Fit equal_world [] 0 equality.rule := by
    have a := one_level (.inl rfl); have b := one_level (.inr rfl)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Equating.header, Equating.case_type, Equating.recursor_type, Equating.rule, Equating.shared, Equating.over, Equating.motive, Equating.minor, Equating.equal, Equating.itself, Equating.word, Term.applied, Fit] <;> (repeat' constructor) <;> first | exact a | exact b
  have named : ∀ term ∈ [equality.header, equality.case_type, equality.recursor_type, equality.rule], ∀ part ∈ term.named, part.1 = 1 ∨ part.1 = 2 := by
    simp [Equating.header, Equating.case_type, Equating.recursor_type, Equating.rule, Equating.shared, Equating.over, Equating.motive, Equating.minor, Equating.equal, Equating.itself, Equating.word, Term.applied, Term.named, equality]
    and_intros <;> intros <;> omega
  have known {id : Int} (is : id = 1 ∨ id = 2) : ∃ declared, equal_world.declared id = some declared := by rcases is with rfl | rfl <;> exact ⟨_, by assumption⟩
  exact {
    whole := {
      unnamed := (grown_apart (world := World.empty) (added := equality.added) (by simp [Equating.added, equality])).1
      types := fun id declared is => by rcases equal_declared is with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact fit.1; exact fit.2.1; exact fit.2.2.1]
      values := fun _ _ _ is kind => (value_ is kind).elim
      rules := fun _ _ _ is kind rule among => by obtain rfl := facts_ is kind; cases List.mem_singleton.mp among; exact fit.2.2.2
      cases := fun _ _ _ is kind => by
        obtain rfl := facts_ is kind
        refine ⟨_, d1, fun case among => ?_⟩
        cases List.mem_singleton.mp among
        exact ⟨by decide, fun made is => (one_level (.inr rfl) _ is).symm⟩
      singles := fun _ _ _ _ _ _ known => by rw [single] at known; cases known
      made := fun _ _ _ _ _ _ _ known => by rw [single] at known; cases known
      plain := fun _ _ known plain => by obtain ⟨_, rfl⟩ := equal_block known; cases plain
      truths := by simp [none_]
      counting := by simp [none_]
      signs := by simp [none_]
      structures := by simp [single]
      literals := by simp [none_]
      bare := by simp [none_]
      families := fun id block family case known among same inside => by
        obtain ⟨rfl, rfl⟩ := equal_block known
        obtain rfl := List.mem_singleton.mp among
        obtain rfl := List.mem_singleton.mp inside
        exact ⟨_, _, d1, d2, rfl⟩ }
    types := fun id declared is part among => known (by rcases equal_declared is with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact named _ (by simp) part among)
    values := fun _ _ _ is kind => (value_ is kind).elim
    rules := fun _ _ _ is kind => by
      obtain rfl := facts_ is kind
      refine ⟨fun rule among part inside => .inr (.inr ?_), fun case among => ?_⟩
      · cases List.mem_singleton.mp among; exact known (named _ (by simp) part inside)
      · cases List.mem_singleton.mp among; exact ⟨_, d2⟩
    truths := by simp [none_]
    counting := by simp [none_]
    signs := by simp [none_]
    structures := by simp [single]
    literals := by simp [none_]
    owned := fun id block known => by obtain ⟨rfl, rfl⟩ := equal_block known; exact ⟨_, List.mem_singleton_self _, rfl⟩
    owners := fun id declared is => ⟨fun facts kind => by obtain rfl := facts_ is kind; exact ⟨_, equal_here.block⟩, fun of fields kind => by
      rcases equal_declared is with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases kind
      exact ⟨_, equal_here.block⟩⟩ }
/-- It is as `consistent_world` asks. -/
theorem equal_linked : equal_world.Linked [] [] [equality] where
  stand := nofun
  apart := .nil
  blocks := fun id known => by obtain ⟨_, known⟩ := Option.ne_none_iff_exists'.mp known; exact .inr (.inr ⟨_, List.mem_singleton_self _, (equal_block known).1⟩)
  patterned := nofun
  distinct := .nil
  between := nofun
  equated := fun equating among => by cases List.mem_singleton.mp among; exact ⟨equality_right, equal_here⟩
  equalities_apart := by simp
  beside := fun _ _ _ _ is => by simp at is
  signs := grown_rest.2.2.2.1
  shortcuts := fun _ _ is => by rw [equal_world, grown_rest.2.2.2.2.1] at is; exact is
  settled := equal_settled
  counts := fun _ is => by rw [equal_world, grown_rest.1] at is; cases is
  texts := fun _ is => by rw [equal_world, grown_rest.2.1] at is; cases is
  truths := fun _ _ is => by rw [equal_world, grown_rest.2.2.1] at is; cases is
theorem equal_grew : equal_world.Grew (equal_world.ground [] [] [equality]) (fun _ => none) (fun _ => none) := .start fun id declared is =>
  .inl (.inr (.inr ⟨equality, List.mem_singleton_self _, by rcases equal_declared is with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide⟩))
theorem equal_proves_no_falsehood : ¬ ∃ proof, Typed equal_world .none proof falsehood :=
  consistent_world_plain equal_linked equal_grew fun id declared is kind => by
    rcases equal_declared is with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; rw [show equal_world.block 1 = some equality.block from equal_here.block]; nofun
    all_goals cases kind
#print axioms equal_proves_no_falsehood
end Language.Kernel
