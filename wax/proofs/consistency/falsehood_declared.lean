/- The rules let in two worlds that suppose nothing and prove `∀ A: Prop, A`. Each names a premise that `Licensed` or `Kind.By` leaves out.
   This is said of `World.Came` itself, so it is checked beside the drafts of the checker theorem: check_falsehoods.py. -/
import history
namespace Language.Kernel

def Term.prop : Term := .sort .zero
def Term.type : Term := .sort (.successor .zero)

theorem empty_settled : World.empty.Settled := by
  constructor <;> (try constructor) <;> simp [World.empty, World.single]

variable {world : World} {hypotheses : Hypotheses}
theorem falsehood_typed : Typed world hypotheses falsehood .prop :=
  .pi (key := 1) .sort (.here _) ⟨by
    intro term among other reached
    have bare : term.frees = [] := by simp at among; rcases among with rfl | rfl <;> rfl
    exact absurd reached (unreached bare other)⟩ (.free (by simp [Hypotheses.with]; rfl)) (.here _) fun _ => rfl
where
  unreached {hypotheses : Hypotheses} {term : Term} (bare : term.frees = []) (other : Int) : ¬ Reached hypotheses term other := fun reached => by
    induction reached with
    | named is => simp [bare] at is
    | typed _ _ _ ih => exact ih
/-- Any variable is fresh for closed terms. -/
theorem fresh_closed {key : Int} {domain : Term} {terms : List Term} (bare : ∀ term ∈ domain :: terms, term.frees = []) : Fresh hypotheses key domain terms :=
  ⟨fun term among other reached => absurd reached (falsehood_typed.unreached (bare term among) other)⟩
/-- One more declaration, the step of `World.Came` written short. -/
theorem World.Became.declared {all : Dependences} {id : Int} {declared : Declared} {law : Bool} {offered : Option Term} (came : world.Came all) (settled : world.Settled) (named : id ≠ 0) (new : world.declared id = none) (blockless : world.block id = none)
    (by_ : declared.kind.By law offered) (licensed : Licensed world .none declared.type law offered) (apart : ∀ used, Uses (declared.type :: offered.toList) used → ¬ all.Reaches used id)
    (type : Fit world [] 0 declared.type ∧ declared.type.Founded world) (kind : Direct (fun value => Fit world [] 0 value ∧ value.Founded world) declared.kind) :
    (world.with id declared).Came (all.with id ⟨Uses (declared.type :: offered.toList), False⟩) ∧ (world.with id declared).Settled :=
  have free : world.Free id declared := ⟨fun _ is => (by rw [new] at is; cases is), blockless⟩
  have now := settled.with named free type.1 type.2 kind
  ⟨.declares came free by_ licensed apart now, now⟩

/-! ### An operation on texts, of any type -/

/-- `Kind.By.texts` asks nothing of the type: the joining of two texts may be declared as a proof of falsehood, and is no postulate. -/
def joined : Declared := ⟨[], falsehood, .texts .joined⟩
theorem joined_came : ∃ all, (World.empty.with 1 joined).Came all :=
  ⟨_, (World.Became.declared (law := false) (offered := none) .same empty_settled (by decide) rfl rfl (.texts _) ⟨⟨_, _, falsehood_typed, .here _, nofun⟩, nofun⟩
    (by rintro used ⟨term, among, uses⟩; simp at among; subst among; simp [joined, falsehood, Term.uses] at uses) ⟨by simp [joined, falsehood, Fit], by simp [joined, falsehood, Term.Founded, Term.named]⟩ .texts).1⟩
theorem joined_supposes_nothing : (World.empty.with 1 joined).Supposes_nothing := by
  intro id declared is postulate
  simp only [World.with, World.empty] at is
  split at is
  · cases is; cases postulate
  · cases is
theorem joined_proves : Typed (World.empty.with 1 joined) .none (.constant 1 []) falsehood := .constant (names := []) (kind := .texts .joined) (type := falsehood) rfl rfl

/-- The goal theorem is false of the rules as they are stated. -/
theorem inconsistent : ¬ ∀ (world : World) (all : Dependences), world.Came all → world.Supposes_nothing → ¬ ∃ proof, Typed world .none proof falsehood := fun h =>
  let ⟨all, came⟩ := joined_came; h _ all came joined_supposes_nothing ⟨_, joined_proves⟩

/-! ### A level parameter that is not the declaration's own

   `Licensed` does not ask that every level parameter named is among the declaration's. So a constant without parameters may be `Sort(w)`, and stays so
   while a function that has `w` as its own is given another level for it. -/

def w : Level := .parameter "w"
/-- `any := Sort(w)`, of no level parameter. -/
def any : Declared := ⟨[], .sort (.successor w), .value (.sort w)⟩
def Any : Term := .constant 1 []
/-- `into(A: Sort(w)) := A`, a value of `any`, and `out(A: any) := A`, a value of `Sort(w)`: both with the parameter w. -/
def into : Declared := ⟨["w"], .pi (.sort w) Any, .value (.lambda (.sort w) (.bound 0))⟩
def out : Declared := ⟨["w"], .pi Any (.sort w), .value (.lambda Any (.bound 0))⟩
def world_1 : World := World.empty.with 1 any
def world_2 : World := world_1.with 2 into
def world_3 : World := world_2.with 3 out

theorem any_typed (known : world.declared 1 = some any) : Typed world hypotheses Any (.sort (.successor w)) := .constant (names := []) known rfl
theorem any_is (known : world.declared 1 = some any) : Equal world hypotheses Any (.sort w) := .computed (next := .sort w) (by simp [Term.frees]) (.delta (names := []) (levels := []) known rfl) (.here _)
theorem known_1 : world_1.declared 1 = some any := rfl
theorem known_2 : world_2.declared 1 = some any := rfl
/-- The identity on a closed type. -/
theorem same_typed {domain sort : Term} {level : Level} (bare : domain.frees = []) (typed : Typed world hypotheses domain sort) (is : Becomes world hypotheses sort (.sort level)) (whole : domain.enclosed 1 false 0 = domain) :
    Typed world hypotheses (.lambda domain (.bound 0)) (.pi domain domain) := by
  have := Typed.lambda (world := world) (hypotheses := hypotheses) (key := 1) (body := .bound 0) (type := domain) typed is (fresh_closed (by simp [bare, Term.frees])) (.free (by simp [Hypotheses.with]))
  rwa [whole] at this
theorem no_uses {all : Dependences} {id : Int} {terms : List Term} (only : ∀ used, Uses terms used → all used = none ∧ used ≠ id) : ∀ used, Uses terms used → ¬ all.Reaches used id := fun used uses reaches => by
  obtain ⟨unknown, apart⟩ := only used uses
  cases reaches with
  | here => exact apart rfl
  | through names _ => obtain ⟨one, is, _⟩ := names; rw [unknown] at is; cases is
def names_1 : Dependences := Dependences.with (fun _ => none) 1 ⟨Uses (any.type :: (some (.sort w)).toList), False⟩
def names_2 : Dependences := names_1.with 2 ⟨Uses (into.type :: (some (.lambda (.sort w) (.bound 0))).toList), False⟩
def names_3 : Dependences := names_2.with 3 ⟨Uses (out.type :: (some (.lambda Any (.bound 0))).toList), False⟩
/-- `any` names nothing, so nothing after it is come to from it. -/
theorem any_apart {all : Dependences} {id : Int} (is : all 1 = names_1 1) (apart : id ≠ 1) : ¬ all.Reaches 1 id := fun reaches => by
  cases reaches with
  | here => exact apart rfl
  | through names _ =>
    obtain ⟨one, known, uses⟩ := names
    rw [is] at known; simp [names_1, Dependences.with] at known; subst known
    obtain ⟨term, among, uses⟩ := uses
    simp [any] at among; rcases among with rfl | rfl <;> simp [Term.uses] at uses

theorem came_1 : world_1.Came names_1 ∧ world_1.Settled :=
  World.Became.declared (law := false) (offered := some (.sort w)) .same empty_settled (by decide) rfl rfl (.value _ _)
    ⟨⟨_, _, .sort, .here _, nofun⟩, fun value is => by cases is; exact ⟨_, .sort, .here _⟩⟩
    (by rintro used ⟨term, among, uses⟩; simp [any] at among; rcases among with rfl | rfl <;> simp [Term.uses] at uses)
    ⟨by simp [any, Fit], by simp [any, Term.Founded, Term.named]⟩ (.value ⟨by simp [Fit], by simp [Term.Founded, Term.named]⟩)
theorem came_2 : world_2.Came names_2 ∧ world_2.Settled :=
  World.Became.declared (law := false) (offered := some (.lambda (.sort w) (.bound 0))) came_1.1 came_1.2 (by decide) rfl rfl (.value _ _)
    ⟨⟨_, .successor w, .pi (key := 1) .sort (.here _) (fresh_closed (by simp [Any, Term.frees])) (any_typed known_1) (.here _) (fun _ => by simp [Level.value]), .here _, nofun⟩,
      fun value is => by cases is; exact ⟨_, same_typed rfl .sort (.here _) rfl, .pi (key := 1) (.here _) (fresh_closed (by simp [Any, Term.frees])) (.turned (any_is known_1))⟩⟩
    (by rintro used ⟨term, among, uses⟩; simp [into] at among; rcases among with rfl | rfl <;> simp [Term.uses, Any] at uses; subst uses; exact any_apart rfl (by decide))
    ⟨by simp [into, Any, Fit, world_1, World.with, any], by simp [into, Any, Term.Founded, Term.named, world_1, World.with]⟩ (.value ⟨by simp [Fit], by simp [Term.Founded, Term.named]⟩)
theorem came_3 : world_3.Came names_3 ∧ world_3.Settled :=
  World.Became.declared (law := false) (offered := some (.lambda Any (.bound 0))) came_2.1 came_2.2 (by decide) rfl rfl (.value _ _)
    ⟨⟨_, .successor w, .pi (key := 1) (any_typed known_2) (.here _) (fresh_closed (by simp [Any, Term.frees])) .sort (.here _) (fun _ => by simp [Level.value]), .here _, nofun⟩,
      fun value is => by cases is; exact ⟨_, same_typed rfl (any_typed known_2) (.here _) rfl, .pi (key := 1) (.here _) (fresh_closed (by simp [Any, Term.frees])) (any_is known_2)⟩⟩
    (by rintro used ⟨term, among, uses⟩; simp [out] at among; rcases among with rfl | rfl <;> simp [Term.uses, Any] at uses <;> (subst uses; exact any_apart rfl (by decide)))
    ⟨by simp [out, Any, Fit, world_2, world_1, World.with, any], by simp [out, Any, Term.Founded, Term.named, world_2, world_1, World.with]⟩
    (.value ⟨by simp [Any, Fit, world_2, world_1, World.with, any], by simp [Any, Term.Founded, Term.named, world_2, world_1, World.with]⟩)
theorem world_3_supposes_nothing : world_3.Supposes_nothing := by
  intro id declared is postulate
  simp only [world_3, world_2, world_1, World.with, World.empty] at is
  repeat (split at is; · cases is; cases postulate)
  cases is

/-- `out(into(Prop))` with the levels 0 and 1: a proposition, as `out` says, which computes to `Prop`. -/
def props : Term := .apply (.constant 3 [.zero]) (.apply (.constant 2 [.successor .zero]) .prop)
theorem props_bare : props.frees = [] := rfl
theorem props_typed : Typed world_3 hypotheses props .prop :=
  .apply (domain := Any) (body := .prop) (.constant (names := ["w"]) (type := out.type) (kind := out.kind) rfl rfl) (.here _) (fun _ => .named)
    (.apply (domain := .type) (body := Any) (.constant (names := ["w"]) (type := into.type) (kind := into.kind) rfl rfl) (.here _) (fun _ => .named) .sort (.here _)) (.here _)
theorem props_is : Becomes world_3 hypotheses props .prop :=
  .past (next := .apply (.lambda Any (.bound 0)) (.apply (.lambda .type (.bound 0)) .prop)) (by simp [Any, Term.type, Term.prop, Term.frees])
    (.apply (.delta (names := ["w"]) (type := out.type) (value := .lambda Any (.bound 0)) rfl rfl) (.apply (.delta (names := ["w"]) (type := into.type) (value := .lambda (.sort w) (.bound 0)) rfl rfl) (.here _)))
    (.past (next := .apply (.lambda .type (.bound 0)) .prop) (by simp [Term.type, Term.prop, Term.frees]) .beta .beta)
theorem props_equal : Equal world_3 hypotheses props .prop := .computed (by simp [Term.prop, Term.frees]) props_is (.here _)
theorem props_proposition : Proposition world_3 hypotheses props := .is props_typed (.here _) fun _ => rfl

/-- `∀ A: Prop, A → A`, and its proof. -/
def truth : Term := .pi .prop (.pi (.bound 0) (.bound 1))
def truth_proof : Term := .lambda .prop (.lambda (.bound 0) (.bound 0))
/-- Falsehood as a proof of the proposition `props`. -/
def shown : Term := .apply (.lambda props (.bound 0)) falsehood
theorem shown_typed : Typed world_3 hypotheses shown props :=
  .apply (domain := props) (body := props) (same_typed props_bare props_typed (.here _) rfl) (.here _) (fun _ => .named) falsehood_typed (.turned props_equal)
theorem fresh_named {key : Int} {domain : Term} {terms : List Term} (known : ∀ other type, hypotheses other = some type → type.frees = []) (names : ∀ term ∈ domain :: terms, ∀ other ∈ term.frees, other ≠ key ∧ hypotheses other ≠ none) : Fresh hypotheses key domain terms :=
  ⟨fun term among other reached => by
    have : other ∈ term.frees := by
      cases reached with
      | named is => exact is
      | typed _ is inside => rw [known _ _ is] at inside; cases inside
    exact ⟨(names term among other this).1, Option.ne_none_iff_exists'.mp (names term among other this).2⟩⟩
theorem truth_typed : Typed world_3 .none truth .prop :=
  .pi (key := 1) .sort (.here _) (fresh_closed (by simp [Term.prop, Term.frees]))
    (.pi (key := 2) (level'' := .zero) (.free rfl) (.here _) (fresh_named opened (by simp [Term.placed, Term.frees, Hypotheses.with])) (.free rfl) (.here _) fun _ => rfl) (.here _) fun _ => rfl
where
  opened : ∀ other type, (Hypotheses.none.with 1 .prop) other = some type → type.frees = [] := by
    intro other type is; simp only [Hypotheses.with] at is; split at is <;> cases is; rfl
theorem truth_proven : Typed world_3 .none truth_proof truth :=
  .lambda (key := 1) (type := .pi (.free 1) (.free 1)) .sort (.here _) (fresh_closed (by simp [Term.prop, Term.frees]))
    (.lambda (key := 2) (type := .free 1) (.free rfl) (.here _) (fresh_named truth_typed.opened (by simp [Term.placed, Term.frees, Hypotheses.with])) (.free rfl))
/-- Two proofs of one proposition. -/
theorem truth_shown : Equal world_3 .none truth shown := .turned (.proofs props_proposition shown_typed truth_typed props_equal)
/-- `(λ(h: falsehood). h)((λ(h: shown). h)(truth_proof))`. -/
def proof : Term := .apply (.lambda falsehood (.bound 0)) (.apply (.lambda shown (.bound 0)) truth_proof)
theorem world_3_proves : Typed world_3 .none proof falsehood :=
  .apply (domain := falsehood) (body := falsehood) (same_typed rfl falsehood_typed (.here _) rfl) (.here _) (fun _ => .named)
    (.apply (domain := shown) (body := shown) (same_typed rfl shown_typed props_is rfl) (.here _) (fun _ => .named) truth_proven truth_shown) (.computed (next := falsehood) (by simp [falsehood, Term.frees]) .beta (.here _))
/-- Definitions alone, each licensed and none supposed, prove a falsehood. -/
theorem definitions_prove_falsehood : ∃ world all, World.Came world all ∧ world.Supposes_nothing ∧ (∀ id declared, world.declared id = some declared → ∃ value, declared.kind = .value value) ∧ ∃ proof, Typed world .none proof falsehood :=
  ⟨world_3, names_3, came_3.1, world_3_supposes_nothing, all_values, _, world_3_proves⟩
where
  all_values : ∀ id declared, world_3.declared id = some declared → ∃ value, declared.kind = .value value := by
    intro id declared is
    simp only [world_3, world_2, world_1, World.with, World.empty] at is
    repeat (split at is; · cases is; exact ⟨_, rfl⟩)
    cases is
#print axioms inconsistent
#print axioms definitions_prove_falsehood
end Language.Kernel
