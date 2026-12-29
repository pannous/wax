/- A world that supposes a type without naming a value: what `consistent_world` asks is met, and `Prop` vouches for it. -/
import world_consistent
namespace Language.Kernel
/-- `T: Type`. -/
def word : Declared := ⟨[], .sort (.successor .zero), .postulate⟩
def worded : World := World.empty.with 1 word
theorem worded_declared {id : Int} {declared : Declared} (is : worded.declared id = some declared) : id = 1 ∧ declared = word := by
  by_cases same : id = 1
  · subst same; exact ⟨rfl, (Option.some.inj (World.with_here.symm.trans is)).symm⟩
  · rw [worded, World.with_apart same] at is; cases is
theorem worded_settled : worded.Settled := by
  have plain {declared : Declared} {id : Int} (is : worded.declared id = some declared) : declared.kind = .postulate ∧ declared.type = .sort (.successor .zero) := by obtain ⟨_, rfl⟩ := worded_declared is; exact ⟨rfl, rfl⟩
  have blockless : ∀ id, worded.block id = none := fun _ => rfl
  have single : ∀ id, worded.single id = none := fun id => by simp [World.single, blockless]
  have never {declared : Declared} {id : Int} {kind : Kind} {Any : Prop} (is : worded.declared id = some declared) (kind_ : declared.kind = kind) (not : kind ≠ .postulate) : Any := absurd (kind_.symm.trans (plain is).1) not
  have none_ : worded.counting = none ∧ worded.text = none ∧ worded.truths = none ∧ worded.signs = none := ⟨rfl, rfl, rfl, rfl⟩
  constructor
  · constructor
    case unnamed => exact World.with_apart (by decide)
    case types => intro _ _ is; rw [(plain is).2]; exact trivial
    case values => intro _ _ _ is kind; exact never is kind nofun
    case rules => intro _ _ _ is kind; exact never is kind nofun
    case cases => intro _ _ _ is kind; exact never is kind nofun
    case singles => intro _ _ _ _ _ _ known; rw [single] at known; cases known
    case made => intro _ _ _ _ _ _ _ known; rw [single] at known; cases known
    case plain => intro _ _ known; rw [blockless] at known; cases known
    case structures => intro _ _ known; rw [single] at known; cases known
    case families => intro _ _ _ _ known; rw [blockless] at known; cases known
    all_goals exact fun _ => by simp [none_]
  case types => intro _ _ is; rw [(plain is).2]; simp [Term.Founded, Term.named]
  case values => intro _ _ _ is kind; exact never is kind nofun
  case rules => intro _ _ _ is kind; exact never is kind nofun
  case structures => intro _ _ known; rw [single] at known; cases known
  case owned => intro _ _ known; rw [blockless] at known; cases known
  case owners => intro _ _ is; exact ⟨fun _ kind => never is kind nofun, fun _ _ kind => never is kind nofun⟩
  all_goals exact fun _ => by simp [none_]
theorem word_licensed {world : World} {offered : Option Term} (is : offered = none ∨ offered = some (.sort .zero)) : Licensed world .none word false offered where
  owns := by rcases is with rfl | rfl <;> simp [word, Term.Owns, Term.parameters, Level.parameters]
  typed := ⟨_, _, .sort, .here _, nofun⟩
  valued := fun value same => by rcases is with rfl | rfl <;> cases same; exact ⟨_, .sort, .here _⟩
  row := nofun
theorem worded_proves_no_falsehood : ¬ ∃ proof, Typed worded .none proof falsehood := by
  have linked : worded.Linked [] [] [] := {
    stand := nofun, apart := .nil, equated := nofun, equalities_apart := .nil, unlike := nofun, laid := .none, blocks := fun _ known => absurd rfl known
    signs := nofun, shortcuts := fun _ _ => id, settled := worded_settled, counts := nofun, texts := nofun, truths := nofun }
  have grew : worded.Grew (worded.basis [] [] [] none) _ _ := .declares (own := False) (.start nofun) (fun is => by simp [World.basis, World.ground, grounds, worded, World.with, World.empty] at is) ⟨nofun, rfl⟩ (fun _ is => absurd rfl is) .supposed (word_licensed (.inl rfl)) fun _ ⟨_, among, uses⟩ => by cases List.mem_singleton.mp among; cases uses
  refine consistent_world (vouching := fun _ => some (.sort .zero)) (World.unbound_same fun _ _ => id) (fun _ _ _ => False.elim) linked World.undivided grew ⟨fun _ _ is _ => ?_, ?_⟩
  · obtain ⟨_, rfl⟩ := worded_declared is; exact .inr ⟨_, rfl, word_licensed (.inr rfl)⟩
  · have none_ : ∀ used id, ¬ ((Dependences.with (fun _ => none) 1 ⟨Uses (word.type :: (none : Option Term).toList), False⟩).Names id used ∨ ∃ value, some (Term.sort .zero) = some value ∧ value.uses used) := by
      rintro used id (⟨_, is, names⟩ | ⟨_, is, uses⟩)
      · simp only [Dependences.with] at is
        split at is
        · cases is; obtain ⟨_, among, uses⟩ := names; cases List.mem_singleton.mp among; cases uses
        · cases is
      · cases is; cases uses
    exact ⟨fun id => ⟨_, fun used is => absurd is (none_ used id)⟩⟩
#print axioms worded_proves_no_falsehood
end Language.Kernel
