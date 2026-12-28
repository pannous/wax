/- What a world with one more declaration keeps: every judgement of the rules, and that all it declares is whole. No code is meant here. -/
import standing
namespace Language.Kernel
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ### The rules in a larger world -/

/-- All that one world knows the other knows too; an assumption of the one may have a value in the other. -/
structure World.Within (world larger : World) : Prop where
  declared : ∀ {id names type kind}, world.declared id = some ⟨names, type, kind⟩ → ∃ now, larger.declared id = some ⟨names, type, now⟩ ∧ (kind = .postulate ∨ now = kind)
  block : ∀ {id block}, world.block id = some block → larger.block id = some block
  shortcut : ∀ {id shortcut}, world.shortcut id shortcut → larger.shortcut id shortcut
  counting : ∀ {counting}, world.counting = some counting → larger.counting = some counting
  signs : ∀ {signs}, world.signs = some signs → larger.signs = some signs
  text : ∀ {type}, world.text = some type → larger.text = some type
  truths : ∀ {truths}, world.truths = some truths → larger.truths = some truths
  made : ∀ {maker}, world.made = some maker → larger.made = some maker

variable {world larger : World} {hypotheses : Hypotheses}
theorem World.Within.single (within : world.Within larger) {id : Int} {single : Single} (is : world.single id = some single) : larger.single id = some single := by
  obtain ⟨block, there, is⟩ := Option.bind_eq_some_iff.mp is
  exact Option.bind_eq_some_iff.mpr ⟨block, within.block there, is⟩
theorem World.Within.known (within : world.Within larger) {id : Int} {names : List String} {type : Term} {kind : Kind} (is : world.declared id = some ⟨names, type, kind⟩) (computes : kind ≠ .postulate) : larger.declared id = some ⟨names, type, kind⟩ := by
  obtain ⟨now, there, assumed | rfl⟩ := within.declared is
  · exact absurd assumed computes
  · exact there
theorem Shortcut.Gives.wider {counting : Counting} {signs signs' : Option (Term × Term)} (within : ∀ {both}, signs = some both → signs' = some both) {shortcut : Shortcut} {a b : Nat} {result : Term} (h : shortcut.Gives counting signs a b result) : shortcut.Gives counting signs' a b result := by
  cases h <;> (first | exact .whole (within (by assumption)) (by assumption) (by assumption) | exact .below (within (by assumption)) (by assumption) (by assumption) | (constructor <;> assumption))
mutual
theorem Becomes.wider (within : world.Within larger) {hypotheses : Hypotheses} {one other : Term} : Becomes world hypotheses one other → Becomes larger hypotheses one other
  | .here term => .here term
  | .past reached is next => .past reached (is.wider within) (next.wider within)
  | .apply is next => .apply (is.wider within) (next.wider within)
  | .projection is => .projection (is.wider within)
  | .beta => .beta
  | .zeta => .zeta
  | .delta known long => .delta (within.known known (by nofun)) long
  | .iota known long case fields rule => .iota (within.known known (by nofun)) long case fields rule
  | .field known long count field => .field (within.single known) long count field
  | .lifted known maker long function => .lifted (within.known known (by nofun)) (within.made maker) long function
  | .induced known maker long function => .induced (within.known known (by nofun)) (within.made maker) long function
  | .joined known => .joined (within.known known (by nofun))
  | .compared known truths => .compared (within.known known (by nofun)) (within.truths truths)
  | .none known is => .none (within.counting known) is
  | .next known is smaller => .next (within.counting known) is smaller
  | .shortcut known counts a b gives => .shortcut (within.shortcut known) (within.counting counts) a b (gives.wider within.signs)
  | .expanded known plain typed is lies sort level => .expanded (within.single known) plain (typed.wider within) (is.wider within) (lies.wider within) (sort.wider within) level
  | .only known k case typed is reached made same => .only (within.known known (by nofun)) k case (typed.wider within) (is.wider within) reached (made.wider within) (same.wider within)
  | .first known is => .first (within.counting known) is
  | .successor known is smaller => .successor (within.counting known) is smaller
theorem Equal.wider (within : world.Within larger) {hypotheses : Hypotheses} {one other : Term} : Equal world hypotheses one other → Equal larger hypotheses one other
  | .here term => .here term
  | .turned is => .turned (is.wider within)
  | .computed reached is next => .computed reached (is.wider within) (next.wider within)
  | .sort is => .sort is
  | .constant long same => .constant long same
  | .apply is next => .apply (is.wider within) (next.wider within)
  | .projection is => .projection (is.wider within)
  | .lambda is fresh body => .lambda (is.wider within) fresh (body.wider within)
  | .pi is fresh body => .pi (is.wider within) fresh (body.wider within)
  | .proofs proposition one other same => .proofs (proposition.wider within) (one.wider within) (other.wider within) (same.wider within)
  | .function typed is reached domains fresh same => .function (typed.wider within) (is.wider within) reached (domains.wider within) fresh (same.wider within)
  | .structure known plain long count one other same each => .structure (within.single known) plain long count (one.wider within) (other.wider within) (same.wider within) fun place field is => (each place field is).wider within
  | .fieldless known plain empty one other same is reached => .fieldless (within.single known) plain empty (one.wider within) (other.wider within) (same.wider within) (is.wider within) reached
theorem Typed.wider (within : world.Within larger) {hypotheses : Hypotheses} {term type : Term} : Typed world hypotheses term type → Typed larger hypotheses term type
  | .free is => .free is
  | .sort => .sort
  | .constant known long => let ⟨_, is, _⟩ := within.declared known; .constant is long
  | .apply function is reached argument given => .apply (function.wider within) (is.wider within) reached (argument.wider within) (given.wider within)
  | .lambda domain sort fresh body => .lambda (domain.wider within) (sort.wider within) fresh (body.wider within)
  | .pi domain sort fresh body sort' level => .pi (domain.wider within) (sort.wider within) fresh (body.wider within) (sort'.wider within) level
  | .letIn type sort value given body => .letIn (type.wider within) (sort.wider within) (value.wider within) (given.wider within) (body.wider within)
  | .number is known => .number is (within.counting known)
  | .text known => .text (within.text known)
  | .field of is reached known long lies sort fielded => .field (of.wider within) (is.wider within) reached (within.single known) long (lies.wider within) (sort.wider within) (fielded.wider within)
theorem Fielded.wider (within : world.Within larger) {hypotheses : Hypotheses} {owner : Int} {of : Term} {proof : Prop} {done left : Nat} {type result : Term} : Fielded world hypotheses owner of proof done left type result → Fielded larger hypotheses owner of proof done left type result
  | .here proposition => .here fun is => (proposition is).wider within
  | .later proposition next => .later (fun is loose => (proposition is loose).wider within) (next.wider within)
theorem Proposition.wider (within : world.Within larger) {hypotheses : Hypotheses} {type : Term} : Proposition world hypotheses type → Proposition larger hypotheses type
  | .is typed sort level => .is (typed.wider within) (sort.wider within) level
end

/-! ### What a term names -/

/-- The declarations a term names, each with how many levels it gives it. -/
def Term.named : Term → List (Int × Nat)
  | .constant id levels => [(id, levels.length)]
  | .apply a b | .lambda a b | .pi a b => a.named ++ b.named
  | .letIn a b c => a.named ++ b.named ++ c.named
  | .projection _ _ of => of.named
  | _ => []
/-- All that a term names is declared. -/
def Term.Founded (world : World) (term : Term) : Prop := ∀ part ∈ term.named, ∃ declared, world.declared part.1 = some declared
theorem Term.placed_named {values : List Term} {part : Int × Nat} : ∀ {term : Term} {depth : Nat}, part ∈ term.named → part ∈ (term.placed values depth).named := by
  intro term
  induction term with
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro depth h; simp only [Term.placed, Term.named, List.mem_append] at h ⊢; exact h.imp ih jh
  | letIn _ _ _ ih jh kh => intro depth h; simp only [Term.placed, Term.named, List.mem_append] at h ⊢; exact h.imp (·.imp ih jh) kh
  | projection _ _ _ ih => intro depth h; exact ih h
  | constant => intro depth h; exact h
  | _ => intro depth h; simp [Term.named] at h
theorem Term.Founded.of_placed {term : Term} {values : List Term} {depth : Nat} (h : (term.placed values depth).Founded world) : term.Founded world := fun part is => h part (Term.placed_named is)
/-- A term that has a type names only what is declared. -/
theorem Typed.founded {hypotheses : Hypotheses} {term type : Term} : Typed world hypotheses term type → term.Founded world
  | .free _ | .sort | .text _ => fun _ is => by simp [Term.named] at is
  | .constant known _ => fun part is => by simp only [Term.named, List.mem_singleton] at is; subst is; exact ⟨_, known⟩
  | .apply function _ _ argument _ => fun part is => by simp only [Term.named, List.mem_append] at is; exact is.elim (function.founded part) (argument.founded part)
  | .lambda domain _ _ body | .pi domain _ _ body _ _ => fun part is => by simp only [Term.named, List.mem_append] at is; exact is.elim (domain.founded part) (body.founded.of_placed part)
  | .letIn type _ value _ body => fun part is => by simp only [Term.named, List.mem_append] at is; exact is.elim (·.elim (type.founded part) (value.founded part)) (body.founded.of_placed part)
  | .number (literal := literal) is _ => fun part named => by cases literal <;> simp [Term.named, Term.count] at named is
  | .field of _ _ _ _ _ _ _ => fun part is => of.founded part is
rests_on Typed.wider
rests_on Typed.founded
/-- What is whole is so in any world where what it names takes as many levels. -/
theorem Fit.grows {types : List Term} {term : Term} (kept : ∀ part ∈ term.named, ∀ now, larger.declared part.1 = some now → ∃ before, world.declared part.1 = some before ∧ now.levels.length = before.levels.length) : ∀ {depth}, Fit world types depth term → Fit larger types depth term := by
  induction term with
  | constant id levels =>
    intro depth fits declared is
    obtain ⟨before, was, same⟩ := kept (id, levels.length) (by simp [Term.named]) declared is
    exact (fits before was).trans same.symm
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ => ⟨ih (fun part is => kept part (by simp [Term.named, is])) a, jh (fun part is => kept part (by simp [Term.named, is])) b⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ => ⟨ih (fun part is => kept part (by simp [Term.named, is])) a, jh (fun part is => kept part (by simp [Term.named, is])) b, kh (fun part is => kept part (by simp [Term.named, is])) c⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ => ⟨one, ih (fun part is => kept part is) a⟩
  | _ => exact fun h => h
theorem World.Within.kept (within : world.Within larger) {id : Int} {before now : Declared} (was : world.declared id = some before) (is : larger.declared id = some now) : now.levels = before.levels := by
  obtain ⟨_, now_is, _⟩ := within.declared (names := before.levels) (type := before.type) (kind := before.kind) was
  cases now_is.symm.trans is; rfl
/-- What is whole among the declarations it names is so whatever is declared beside. -/
theorem Fit.wider (within : world.Within larger) {types : List Term} {term : Term} (founded : term.Founded world) {depth : Nat} (h : Fit world types depth term) : Fit larger types depth term :=
  h.grows fun part among now is => let ⟨before, was⟩ := founded part among; ⟨before, was, by rw [within.kept was is]⟩
/-- What a recursor's rule may name: nothing, which has the id 0, one of these, or a declaration. -/
def Term.Among (world : World) (ids : List Int) (term : Term) : Prop := ∀ part ∈ term.named, part.1 = 0 ∨ part.1 ∈ ids ∨ ∃ declared, world.declared part.1 = some declared
theorem Term.Among.wider (within : world.Within larger) {ids : List Int} {term : Term} (is : term.Among world ids) : term.Among larger ids := fun part among =>
  (is part among).imp id (.imp id fun ⟨_, known⟩ => let ⟨_, now, _⟩ := within.declared known; ⟨_, now⟩)
theorem Fit.among (within : world.Within larger) (unnamed : larger.declared 0 = none) {types : List Term} {term : Term} (named : term.Among world []) {depth : Nat} (h : Fit world types depth term) : Fit larger types depth term :=
  h.grows fun part among now is => by
    rcases named part among with none_ | inside | ⟨before, was⟩
    · rw [none_, unnamed] at is; cases is
    · cases inside
    · exact ⟨before, was, by rw [within.kept was is]⟩
theorem Term.Founded.wider (within : world.Within larger) {term : Term} (is : term.Founded world) : term.Founded larger := fun part among =>
  let ⟨_, known⟩ := is part among; let ⟨_, now, _⟩ := within.declared known; ⟨_, now⟩
rests_on Fit.wider

/-! ### One more declaration -/

/-- The world with this declaration at this id, and the block it is declared in where it is a type's. -/
def World.with (world : World) (id : Int) (declared : Declared) (block : Option Block := none) : World :=
  { world with given := max world.given id.toNat, declared := fun other => if other = id then some declared else world.declared other, block := match block with | none => world.block | some block => fun other => if other = id then some block else world.block other }
/-- The world is whole, and all that its declarations name is declared. -/
structure World.Settled (world : World) : Prop where
  whole : world.Whole
  types : ∀ id declared, world.declared id = some declared → declared.type.Founded world
  values : ∀ id declared value, world.declared id = some declared → declared.kind = .value value → value.Founded world
  rules : ∀ id declared facts, world.declared id = some declared → declared.kind = .recursor facts → (∀ rule ∈ facts.rules, rule.Among world []) ∧ ∀ case ∈ facts.cases, ∃ made, world.declared case = some made
  truths : ∀ yes no, world.truths = some (yes, no) → yes.Founded world ∧ no.Founded world
  counting : ∀ counting, world.counting = some counting → ∀ term ∈ [counting.number, counting.zero, counting.successor, counting.yes, counting.no], term.Founded world
  signs : ∀ natural negative, world.signs = some (natural, negative) → natural.Founded world ∧ negative.Founded world
  structures : ∀ id single, world.single id = some single → single.type.Founded world
  literals : ∀ type, world.text = some type → type.Founded world
  /-- a block an id names has a type of that id -/
  owned : ∀ id block, world.block id = some block → ∃ family ∈ block.families, family.id = id
  /-- the type of a recursor, and of a case, has a block -/
  owners : ∀ id declared, world.declared id = some declared → (∀ facts, declared.kind = .recursor facts → ∃ block, world.block facts.of = some block) ∧ ∀ of fields, declared.kind = .case of fields → ∃ block, world.block of = some block

/-- A new declaration, or one that keeps a promise: the id is free, or an assumption of the same levels and type has it that is not the type of the texts, and no block of types. -/
def World.Free (world : World) (id : Int) (declared : Declared) : Prop := (∀ before, world.declared id = some before → before = ⟨declared.levels, declared.type, .postulate⟩ ∧ world.text ≠ some (.constant id [])) ∧ world.block id = none
variable {block : Option Block}
theorem World.with_here {id : Int} {declared : Declared} : (world.with id declared block).declared id = some declared := by simp [World.with]
theorem World.with_apart {id other : Int} {declared : Declared} (apart : other ≠ id) : (world.with id declared block).declared other = world.declared other := by simp [World.with, apart]
theorem World.with_block {id : Int} {declared : Declared} {block : Block} : (world.with id declared (some block)).block id = some block := by simp [World.with]
theorem World.with_block_apart {id other : Int} {declared : Declared} (apart : other ≠ id) : (world.with id declared block).block other = world.block other := by cases block <;> simp [World.with, apart]
/-- Whatever has a block is declared. -/
theorem World.with_blocks {id : Int} {declared : Declared} (blocks : ∀ other block, world.block other = some block → ∃ declared, world.declared other = some declared) : ∀ other block', (world.with id declared block).block other = some block' → ∃ now, (world.with id declared block).declared other = some now := by
  intro other block' is
  by_cases same : other = id
  · subst same; exact ⟨_, World.with_here⟩
  · rw [with_block_apart same] at is; rw [with_apart same]; exact blocks _ _ is
theorem World.with_within {id : Int} {declared : Declared} (free : world.Free id declared) : world.Within (world.with id declared block) where
  declared := by
    intro other names type kind is
    by_cases same : other = id
    · subst same
      have := (free.1 _ is).1
      injection this with a b c
      exact ⟨declared.kind, by rw [with_here, a, b], .inl c⟩
    · exact ⟨kind, by rw [with_apart same, is], .inr rfl⟩
  block := by
    intro other held is
    by_cases same : other = id
    · subst same; rw [free.2] at is; cases is
    · rwa [with_block_apart same]
  shortcut := fun is => is
  counting := fun is => is
  signs := fun is => is
  text := fun is => is
  truths := fun is => is
  made := fun is => is

/-- A declaration that computes by nothing, by its value or as a way out of a quotient. -/
inductive Direct (good : Term → Prop) : Kind → Prop
  | postulate : Direct good .postulate
  | opaque : Direct good .opaque
  | texts : Direct good (.texts operation)
  | value : good value → Direct good (.value value)
  | quotient : Direct good (.quotient part)
/-- With a declaration whose type and value are whole the world is as settled as before. -/
theorem World.Settled.with (settled : world.Settled) {id : Int} {declared : Declared} (named : id ≠ 0) (free : world.Free id declared) (type : Fit world [] 0 declared.type) (founded : declared.type.Founded world)
    (kind : Direct (fun value => Fit world [] 0 value ∧ value.Founded world) declared.kind) : (world.with id declared).Settled := by
  have within := World.with_within (block := none) free
  have back : ∀ {other now}, (world.with id declared).declared other = some now → now = declared ∧ other = id ∨ world.declared other = some now := by
    intro other now is
    by_cases same : other = id
    · subst same; rw [with_here] at is; exact .inl ⟨(Option.some.inj is).symm, rfl⟩
    · rw [with_apart same] at is; exact .inr is
  have whole := settled.whole
  have fits : ∀ {term : Term}, Fit world [] 0 term → term.Founded world → Fit (world.with id declared) [] 0 term := fun fit found => fit.wider within found
  have not_recursor : ∀ {facts}, declared.kind ≠ .recursor facts := fun is => by rw [is] at kind; cases kind
  have kept : ∀ {other before}, world.declared other = some before → ∃ now, (world.with id declared).declared other = some now ∧ now.levels = before.levels := fun {other before} is => let ⟨_, there, _⟩ := within.declared (names := before.levels) (type := before.type) (kind := before.kind) is; ⟨_, there, rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, settled.owned, ?_⟩
  · rw [with_apart (Ne.symm named)]; exact whole.unnamed
  · intro other now is
    rcases back is with ⟨rfl, _⟩ | is
    · exact fits type founded
    · exact fits (whole.types _ _ is) (settled.types _ _ is)
  · intro other now value is value_is
    rcases back is with ⟨rfl, _⟩ | is
    · rw [value_is] at kind; cases kind with | value good => exact fits good.1 good.2
    · exact fits (whole.values _ _ _ is value_is) (settled.values _ _ _ is value_is)
  · intro other now facts is facts_is rule among
    rcases back is with ⟨rfl, _⟩ | is
    · exact absurd facts_is not_recursor
    · exact (whole.rules _ _ _ is facts_is _ among).among within (by rw [with_apart (Ne.symm named)]; exact whole.unnamed) ((settled.rules _ _ _ is facts_is).1 _ among)
  · intro other now facts is facts_is
    rcases back is with ⟨rfl, _⟩ | is
    · exact absurd facts_is not_recursor
    · obtain ⟨owner, known, each⟩ := whole.cases _ _ _ is facts_is
      obtain ⟨owner', known', same⟩ := kept known
      refine ⟨owner', known', fun case among => ⟨(each case among).1, fun made made_is => ?_⟩⟩
      obtain ⟨before, before_is⟩ := (settled.rules _ _ _ is facts_is).2 case among
      obtain ⟨now', now_is, same'⟩ := kept before_is
      rw [now_is] at made_is
      obtain rfl := Option.some.inj made_is
      rw [same', same, (each case among).2 _ before_is]
  · intro other now facts single is facts_is
    rcases back is with ⟨rfl, _⟩ | is
    · exact absurd facts_is not_recursor
    · exact whole.singles _ _ _ _ is facts_is
  · intro other now of fields single is case_is
    rcases back is with ⟨rfl, _⟩ | is
    · rw [case_is] at kind; cases kind
    · exact whole.made _ _ _ _ _ is case_is
  · exact whole.plain
  · exact fun yes no is => ⟨fits (whole.truths _ _ is).1 (settled.truths _ _ is).1, fits (whole.truths _ _ is).2 (settled.truths _ _ is).2⟩
  · exact fun counting is term among => fits (whole.counting _ is _ among) (settled.counting _ is _ among)
  · exact fun natural negative is => ⟨fits (whole.signs _ _ is).1 (settled.signs _ _ is).1, fits (whole.signs _ _ is).2 (settled.signs _ _ is).2⟩
  · intro other single is
    obtain ⟨fit, owner, known, long⟩ := whole.structures _ _ is
    obtain ⟨now, now_is, same⟩ := kept known
    exact ⟨fits fit (settled.structures _ _ is), now, now_is, by rw [same, long]⟩
  · exact fun type is => fits (whole.literals _ is) (settled.literals _ is)
  · intro counting is term among
    obtain ⟨other, before, rfl, nonzero, known, none⟩ := whole.bare _ is _ among
    obtain ⟨now, now_is, same⟩ := kept known
    exact ⟨other, now, rfl, nonzero, now_is, by rw [same, none]⟩
  · intro other block family case is among own case_among
    obtain ⟨owner, made, owner_is, made_is, long⟩ := whole.families other block family case is among own case_among
    obtain ⟨owner', owner_now, same⟩ := kept owner_is
    obtain ⟨made', made_now, same'⟩ := kept made_is
    exact ⟨owner', made', owner_now, made_now, by rw [same, same', long]⟩
  · intro other now is
    rcases back is with ⟨rfl, _⟩ | is
    · exact founded.wider within
    · exact (settled.types _ _ is).wider within
  · intro other now value is value_is
    rcases back is with ⟨rfl, _⟩ | is
    · rw [value_is] at kind; cases kind with | value good => exact good.2.wider within
    · exact (settled.values _ _ _ is value_is).wider within
  · intro other now facts is facts_is
    rcases back is with ⟨rfl, _⟩ | is
    · exact absurd facts_is not_recursor
    · obtain ⟨rules, cases⟩ := settled.rules _ _ _ is facts_is
      exact ⟨fun rule among => (rules rule among).wider within, fun case among => let ⟨_, known⟩ := cases case among; let ⟨now, now_is, _⟩ := kept known; ⟨now, now_is⟩⟩
  · exact fun yes no is => ⟨(settled.truths _ _ is).1.wider within, (settled.truths _ _ is).2.wider within⟩
  · exact fun counting is term among => (settled.counting _ is _ among).wider within
  · exact fun natural negative is => ⟨(settled.signs _ _ is).1.wider within, (settled.signs _ _ is).2.wider within⟩
  · exact fun other single is => (settled.structures _ _ is).wider within
  · exact fun type is => (settled.literals _ is).wider within
  · intro other now is
    rcases back is with ⟨rfl, _⟩ | is
    · exact ⟨fun _ facts_is => absurd facts_is not_recursor, fun of fields case_is => by rw [case_is] at kind; cases kind⟩
    · exact settled.owners _ _ is
rests_on World.Settled.with

/-- What lets a declaration in: its type is a type, a theorem's a proposition, and the value offered for it, where there is one, has that type; an operation on texts is declared at that operation's own. Neither names a level parameter that is not the declaration's own. -/
structure Licensed (world : World) (hypotheses : Hypotheses) (declared : Declared) (law : Bool) (offered : Option Term) : Prop where
  owns : ∀ term ∈ declared.type :: offered.toList, term.Owns declared.levels
  typed : ∃ sort level, Typed world hypotheses declared.type sort ∧ Becomes world hypotheses sort (.sort level) ∧ (law = true → level.Same .zero)
  valued : ∀ value, offered = some value → ∃ given, Typed world hypotheses value given ∧ Equal world hypotheses given declared.type
  row : ∀ operation, declared.kind = .texts operation → ∃ text truth, world.text = some text ∧ world.Truth truth ∧ Equal world hypotheses (operation.type text truth) declared.type
theorem World.Truth.wider {truth : Term} (within : world.Within larger) (h : world.Truth truth) : larger.Truth truth :=
  let ⟨id, no, _, truths, known⟩ := h; let ⟨now, known', _⟩ := within.declared known; ⟨id, no, now, within.truths truths, known'⟩
/-- A declaration without free variables is licensed with no variable supposed. -/
theorem Licensed.unsupposed (bare : world.Bare) {declared : Declared} {law : Bool} {offered : Option Term} (h : Licensed world hypotheses declared law offered) (named : declared.type.frees = []) (all : ∀ value, offered = some value → value.frees = []) : Licensed world .none declared law offered where
  owns := h.owns
  typed := let ⟨sort, level, typed, equal, is⟩ := h.typed; have ⟨alone, bare_⟩ := typed.unsupposed bare named; ⟨sort, level, alone, equal.unsupposed bare bare_ rfl, is⟩
  valued := fun value is => let ⟨given, typed, equal⟩ := h.valued value is; have ⟨alone, bare_⟩ := typed.unsupposed bare (all value is); ⟨given, alone, equal.unsupposed bare bare_ named⟩
  row := fun operation is => let ⟨text, truth, known, of, equal⟩ := h.row operation is
    ⟨text, truth, known, of, equal.unsupposed bare (by
      obtain ⟨_, _, _, -, there⟩ := of
      have one := bare.literals _ known
      have two := bare.types _ _ there
      cases operation <;> simp_all [Texts.type, Term.frees]) named⟩
rests_on Licensed.unsupposed
end Language.Kernel
