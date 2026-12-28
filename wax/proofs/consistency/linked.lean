/- What a world keeps of the steps it came by, however they went: each declaration licensed as the world is now, and which of its constants are types with cases, texts, truths and counts. -/
import links
import patterns
import equality
namespace Language.Kernel

variable {world : World}
theorem Licensed.wider {larger : World} (within : world.Within larger) {declared : Declared} {law : Bool} {offered : Option Term} (h : Licensed world .none declared law offered) : Licensed larger .none declared law offered where
  owns := h.owns
  typed := let ⟨sort, level, typed, is, zero⟩ := h.typed; ⟨sort, level, typed.wider within, is.wider within, zero⟩
  valued := fun value is => let ⟨given', typed, same⟩ := h.valued value is; ⟨given', typed.wider within, same.wider within⟩
  row := fun operation is => let ⟨text, truth, known, ⟨id, no, _, truths, there⟩, same⟩ := h.row operation is; let ⟨now, there, _⟩ := within.declared there; ⟨text, truth, within.text known, ⟨id, no, now, within.truths truths, there⟩, same.wider within⟩
/-- What a world keeps of each declaration, whatever steps it came by: some constants are its ground, and each other one was let in by itself, licensed as the world is now. -/
structure World.Stepped (world : World) (all : Dependences) (ground : Int → Prop) : Prop where
  each : ∀ id declared, world.declared id = some declared → ground id ∨ ∃ law offered, declared.kind.By law offered ∧ Licensed world .none declared law offered ∧ ∀ used, Uses (declared.type :: offered.toList) used → all.Names id used
  /-- no declaration comes back to itself -/
  founded : WellFounded fun used id => all.Names id used
/-- The same declarations with more told of them, and more ground. -/
theorem World.Stepped.wider {world larger : World} {all : Dependences} {ground more : Int → Prop} (stepped : world.Stepped all ground) (within : world.Within larger) (still : larger.declared = world.declared) (grown : ∀ id, ground id → more id) : larger.Stepped all more where
  each := fun id declared known => (stepped.each id declared (still ▸ known)).imp (grown id) fun ⟨law, offered, by_, licensed, names⟩ => ⟨law, offered, by_, licensed.wider within, names⟩
  founded := stepped.founded
/-- A declaration none of whose names comes to it leaves no circle. -/
theorem Dependences.founded_with {all : Dependences} {id : Int} {one : Dependence} (founded : WellFounded fun used id => all.Names id used) (apart : ∀ used, one.names used → ¬ all.Reaches used id) : WellFounded fun used other => (all.with id one).Names other used := by
  have still {other used : Int} (not : other ≠ id) (names : (all.with id one).Names other used) : all.Names other used := by simpa [Dependences.Names, Dependences.with, not] using names
  have away : ∀ other, ¬ all.Reaches other id → Acc (fun used other => (all.with id one).Names other used) other := fun other => by
    induction founded.apply other with
    | intro other _ ih =>
      intro never
      have not : other ≠ id := fun same => never (same ▸ .here)
      exact ⟨_, fun used names => ih used (still not names) fun reaches => never (.through (still not names) reaches)⟩
  have here : Acc (fun used other => (all.with id one).Names other used) id := ⟨_, fun used names => away used (apart used (by simpa [Dependences.Names, Dependences.with] using names))⟩
  refine ⟨fun other => ?_⟩
  induction founded.apply other with
  | intro other _ ih =>
    by_cases same : other = id
    · exact same ▸ here
    · exact ⟨_, fun used names => ih used (still same names)⟩

/-- The order the declarations came in: each that is no ground was let in, with this value where it has one, by what was there before it, which is ground or came earlier. So no declaration has taken the place of a promise after something else was let in by that promise. -/
structure World.Timed (world : World) (ground : Int → Prop) (values : Int → Option Term) (before : Int → Int → Prop) : Prop where
  founded : WellFounded before
  each : ∀ id declared, world.declared id = some declared → ground id ∨ ∃ smaller law, smaller.Within world ∧ (∀ other, smaller.declared other ≠ none → ground other ∨ before other id) ∧ declared.kind.By law (values id) ∧ Licensed smaller .none declared law (values id) ∧
    (∀ used, Uses (declared.type :: (values id).toList) used → smaller.declared used ≠ none) ∧ ∀ other, smaller.single other ≠ none → smaller.declared other ≠ none

/-- A world as it came, one declaration of no ground after the other, each let in by the world as it was then: a new one, or one in the place of what was only supposed, which nothing it names comes back to. Beside it stand what each names, and the value it was let in with, where it has one. The ground, whatever steps that took, is not told of. -/
inductive World.Grew (ground : Int → Prop) : World → Dependences → (Int → Option Term) → Prop
  | start {world : World} : (∀ id declared, world.declared id = some declared → ground id) → world.Grew ground (fun _ => none) (fun _ => none)
  | declares {world : World} {all : Dependences} {values : Int → Option Term} {id : Int} {declared : Declared} {own : Prop} {law : Bool} {offered : Option Term} : world.Grew ground all values → ¬ ground id → world.Free id declared → (∀ other, world.single other ≠ none → world.declared other ≠ none) →
      declared.kind.By law offered → Licensed world .none declared law offered → (∀ used, Uses (declared.type :: offered.toList) used → ¬ all.Reaches used id) → (world.with id declared).Grew ground (all.with id ⟨Uses (declared.type :: offered.toList), own⟩) (fun other => if other = id then offered else values other)
  | wider {world larger : World} {all : Dependences} {values : Int → Option Term} : world.Grew ground all values → world.Within larger → (∀ id declared, larger.declared id = some declared → ground id ∨ world.declared id = some declared) → larger.Grew ground all values
/-- The same with more ground. -/
theorem World.Timed.wider {ground more : Int → Prop} {values : Int → Option Term} {before : Int → Int → Prop} (timed : world.Timed ground values before) (grown : ∀ id, ground id → more id) : world.Timed more values before where
  founded := timed.founded
  each := fun id declared known => (timed.each id declared known).imp (grown id) fun ⟨smaller, law, within, earlier, rest⟩ => ⟨smaller, law, within, fun other is => (earlier other is).imp_left (grown other), rest⟩
/-- Each declaration of no ground was let in by itself, and what it says names no level parameter but its own. -/
def World.Lets (world : World) (ground : Int → Prop) : Prop := ∀ id declared, world.declared id = some declared → ground id ∨ ∃ law offered, declared.kind.By law offered ∧ ∀ term ∈ declared.type :: offered.toList, term.Owns declared.levels
theorem World.Stepped.lets {all : Dependences} {ground : Int → Prop} (stepped : world.Stepped all ground) : world.Lets ground := fun id declared known => (stepped.each id declared known).imp_right fun ⟨law, offered, by_, licensed, _⟩ => ⟨law, offered, by_, licensed.owns⟩
theorem World.Timed.lets {ground : Int → Prop} {values : Int → Option Term} {before : Int → Int → Prop} (timed : world.Timed ground values before) : world.Lets ground := fun id declared known => (timed.each id declared known).imp_right fun ⟨_, law, _, _, by_, licensed, _⟩ => ⟨law, _, by_, licensed.owns⟩

/-! ### The types with cases a world holds, and what is told of them -/

/-- The constants of these types, those without parameters, those with, and the equalities. -/
def grounds (chains : List Links) (patterns : List Pattern) (equalities : List Equating) (id : Int) : Prop := (∃ links ∈ chains, id ∈ links.ids) ∨ (∃ pattern ∈ patterns, id ∈ pattern.ids) ∨ ∃ equating ∈ equalities, id ∈ equating.ids
/-- These are all types with cases a world has, no two of them sharing an id; and nothing in it computes at once, nor are there an int's cases. -/
structure World.Listed (world : World) (chains : List Links) (patterns : List Pattern) (equalities : List Equating) : Prop where
  stand : ∀ links ∈ chains, links.Right ∧ links.Declared world
  apart : chains.Pairwise fun one other => ∀ id ∈ one.ids, id ∉ other.ids
  patterned : ∀ pattern ∈ patterns, pattern.Right ∧ pattern.Declared world ∧ 0 < pattern.params
  distinct : patterns.Pairwise fun one other => ∀ id ∈ one.ids, id ∉ other.ids
  between : ∀ links ∈ chains, ∀ pattern ∈ patterns, ∀ id ∈ links.ids, id ∉ pattern.ids
  equated : ∀ equating ∈ equalities, equating.Right ∧ equating.Declared world
  equalities_apart : equalities.Pairwise fun one other => ∀ id ∈ one.ids, id ∉ other.ids
  beside : ∀ equating ∈ equalities, ∀ id ∈ equating.ids, ¬ ((∃ links ∈ chains, id ∈ links.ids) ∨ ∃ pattern ∈ patterns, id ∈ pattern.ids)
  blocks : ∀ id, world.block id ≠ none → (∃ links ∈ chains, id = links.type) ∨ (∃ pattern ∈ patterns, id = pattern.type) ∨ ∃ equating ∈ equalities, id = equating.type
  signs : world.signs = none
  shortcuts : ∀ id kind, ¬ world.shortcut id kind
/-- What such a world is told of: the truths are the two cases of one of these types, the counts another, and the texts are of a type without cases. -/
structure World.Linked (world : World) (chains : List Links) (patterns : List Pattern) (equalities : List Equating) : Prop extends world.Listed chains patterns equalities where
  settled : world.Settled
  counts : ∀ counting, world.counting = some counting → ∃ links ∈ chains, ∃ zero successor : Fin links.cases.length, links.names = [] ∧ links.cases[zero].2 = false ∧ links.cases[successor].2 = true ∧
    counting.number = .constant links.type [] ∧ counting.zero = .constant links.cases[zero].1 [] ∧ counting.successor = .constant links.cases[successor].1 [] ∧ world.truths = some (counting.yes, counting.no)
  texts : ∀ type, world.text = some type → ∃ id, type = .constant id [] ∧ world.declared id = some ⟨[], .sort (.successor .zero), .postulate⟩ ∧ world.block id = none
  truths : ∀ yes no, world.truths = some (yes, no) → ∃ links ∈ chains, ∃ one two : Fin links.cases.length, links.names = [] ∧ links.cases[one].2 = false ∧ links.cases[two].2 = false ∧ yes = .constant links.cases[one].1 [] ∧ no = .constant links.cases[two].1 []
/-- A type of two cases without level parameters is one of these types, with these cases. -/
theorem World.Listed.two {chains : List Links} {patterns : List Pattern} {equalities : List Equating} (listed : world.Listed chains patterns equalities) {type one two : Int} {fields fields' : Nat} {of of' : Term} {plain : Bool} (is : world.block type = some ⟨[], 0, [⟨type, 0, [⟨one, fields, of⟩, ⟨two, fields', of'⟩]⟩], plain⟩) :
    ∃ links ∈ chains, type = links.type ∧ links.names = [] ∧ ∃ holds holds', links.cases = [(one, holds), (two, holds')] ∧ fields = holds.toNat ∧ fields' = holds'.toNat := by
  obtain ⟨links, among, rfl⟩ : ∃ links ∈ chains, type = links.type := (listed.blocks _ (by rw [is]; nofun)).resolve_right fun other => by
    rcases other with ⟨pattern, among, same⟩ | ⟨equating, among, same⟩
    · obtain ⟨_, declared, some_⟩ := listed.patterned _ among
      have := congrArg Block.parameters (Option.some.inj ((same ▸ declared.block).symm.trans is))
      exact absurd this (Nat.ne_of_gt some_)
    · exact absurd (congrArg Block.parameters (Option.some.inj ((same ▸ (listed.equated _ among).2.block).symm.trans is))) (by decide : ¬ (2 = 0))
  have same := Option.some.inj (((listed.stand _ among).2.block).symm.trans is)
  simp only [Links.block, Block.mk.injEq, List.cons.injEq, Family.mk.injEq, true_and, and_true] at same
  obtain ⟨names, cases_, _⟩ := same
  refine ⟨links, among, rfl, names, ?_⟩
  rcases is : links.cases with _ | ⟨⟨a, b⟩, _ | ⟨⟨c, d⟩, _ | ⟨_, _⟩⟩⟩ <;> simp [is] at cases_
  obtain ⟨⟨rfl, rfl, _⟩, rfl, rfl, _⟩ := cases_
  exact ⟨b, d, rfl, rfl, rfl⟩
/-- The counts are so where the rules let them in. -/
theorem World.Listed.counted {chains : List Links} {patterns : List Pattern} {equalities : List Equating} (listed : world.Listed chains patterns equalities) {counting : Counting} (of : counting.Of world) : ∃ links ∈ chains, ∃ zero successor : Fin links.cases.length, links.names = [] ∧ links.cases[zero].2 = false ∧ links.cases[successor].2 = true ∧
    counting.number = .constant links.type [] ∧ counting.zero = .constant links.cases[zero].1 [] ∧ counting.successor = .constant links.cases[successor].1 [] ∧ world.truths = some (counting.yes, counting.no) := by
  obtain ⟨_, _, _, _, number, zero, successor, truths, is⟩ := of
  obtain ⟨links, among, rfl, names, holds, holds', cases_, a, b⟩ := listed.two is
  cases holds <;> cases a
  cases holds' <;> cases b
  exact ⟨links, among, ⟨0, by simp [cases_]⟩, ⟨1, by simp [cases_]⟩, names, by simp [cases_], by simp [cases_], number, by simp [cases_, zero], by simp [cases_, successor], truths⟩
/-- And so are the truths. -/
theorem World.Listed.truthed {chains : List Links} {patterns : List Pattern} {equalities : List Equating} (listed : world.Listed chains patterns equalities) {yes no : Term} (truths : world.Truths yes no) : ∃ links ∈ chains, ∃ one two : Fin links.cases.length, links.names = [] ∧ links.cases[one].2 = false ∧ links.cases[two].2 = false ∧ yes = .constant links.cases[one].1 [] ∧ no = .constant links.cases[two].1 [] := by
  obtain ⟨_, _, _, _, rfl, rfl, is | is⟩ := truths <;> obtain ⟨links, among, _, names, holds, holds', cases_, a, b⟩ := listed.two is <;> cases holds <;> cases a <;> cases holds' <;> cases b
  · exact ⟨links, among, ⟨0, by simp [cases_]⟩, ⟨1, by simp [cases_]⟩, names, by simp [cases_], by simp [cases_], by simp [cases_], by simp [cases_]⟩
  · exact ⟨links, among, ⟨1, by simp [cases_]⟩, ⟨0, by simp [cases_]⟩, names, by simp [cases_], by simp [cases_], by simp [cases_], by simp [cases_]⟩
/-- The type of the texts, in a settled world, takes no levels. -/
theorem World.Settled.text_is (settled : world.Settled) {text : Int} {declared : Declared} (is : world.text = some (.constant text [])) (known : world.declared text = some declared) (type : declared.type = .sort (.successor .zero)) (kind : declared.kind = .postulate) : world.declared text = some ⟨[], .sort (.successor .zero), .postulate⟩ := by
  have none_ : declared.levels = [] := List.length_eq_zero_iff.mp (settled.whole.literals _ is declared known).symm
  obtain ⟨_, _, _⟩ := declared
  subst type kind none_; exact known
/-- What such a world is read from: the constants of its types, and the type of the texts. -/
def World.ground (world : World) (chains : List Links) (patterns : List Pattern) (equalities : List Equating) (id : Int) : Prop := grounds chains patterns equalities id ∨ world.text = some (.constant id [])
end Language.Kernel
