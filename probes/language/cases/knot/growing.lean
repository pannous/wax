/- What a world with one more declaration keeps: every judgement of the rules, and that all it declares is whole. No code is meant here. -/
import standing
namespace Language.Kernel
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ### The rules in a larger world -/

/-- All that one world knows the other knows too; an assumption of the one may have a value in the other. -/
structure World.Within (world larger : World) : Prop where
  declared : ∀ {id names type kind}, world.declared id = some ⟨names, type, kind⟩ → ∃ now, larger.declared id = some ⟨names, type, now⟩ ∧ (kind = .postulate ∨ now = kind)
  single : ∀ {id single}, world.single id = some single → larger.single id = some single
  shortcut : ∀ {id shortcut}, world.shortcut id = some shortcut → larger.shortcut id = some shortcut
  counting : ∀ {counting}, world.counting = some counting → larger.counting = some counting
  number : ∀ {type}, world.number = some type → larger.number = some type
  text : ∀ {type}, world.text = some type → larger.text = some type
  truths : ∀ {truths}, world.truths = some truths → larger.truths = some truths
  made : ∀ {maker}, world.made = some maker → larger.made = some maker

variable {world larger : World} {hypotheses : Hypotheses}
theorem World.Within.known (within : world.Within larger) {id : Int} {names : List String} {type : Term} {kind : Kind} (is : world.declared id = some ⟨names, type, kind⟩) (computes : kind ≠ .postulate) : larger.declared id = some ⟨names, type, kind⟩ := by
  obtain ⟨now, there, assumed | rfl⟩ := within.declared is
  · exact absurd assumed computes
  · exact there
mutual
theorem Equal.wider (within : world.Within larger) {hypotheses : Hypotheses} {one other : Term} : Equal world hypotheses one other → Equal larger hypotheses one other
  | .here term => .here term
  | .turned is => .turned (is.wider within)
  | .past reached is next => .past reached (is.wider within) (next.wider within)
  | .sort is => .sort is
  | .constant long same => .constant long same
  | .apply is next => .apply (is.wider within) (next.wider within)
  | .projection is => .projection (is.wider within)
  | .lambda is fresh body => .lambda (is.wider within) fresh (body.wider within)
  | .pi is fresh body => .pi (is.wider within) fresh (body.wider within)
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
  | .shortcut known counts a b gives => .shortcut (within.shortcut known) (within.counting counts) a b gives
  | .proofs proposition one other same => .proofs (proposition.wider within) (one.wider within) (other.wider within) (same.wider within)
  | .function fresh same => .function fresh (same.wider within)
  | .structure known plain long count one other same each => .structure (within.single known) plain long count (one.wider within) (other.wider within) (same.wider within) fun place field is => (each place field is).wider within
  | .expanded known plain typed is lies sort level => .expanded (within.single known) plain (typed.wider within) (is.wider within) (lies.wider within) (sort.wider within) level
  | .fieldless known plain empty one other same is reached => .fieldless (within.single known) plain empty (one.wider within) (other.wider within) (same.wider within) (is.wider within) reached
  | .only known k case typed is reached made same => .only (within.known known (by nofun)) k case (typed.wider within) (is.wider within) reached (made.wider within) (same.wider within)
theorem Typed.wider (within : world.Within larger) {hypotheses : Hypotheses} {term type : Term} : Typed world hypotheses term type → Typed larger hypotheses term type
  | .free is => .free is
  | .sort => .sort
  | .constant known long => let ⟨_, is, _⟩ := within.declared known; .constant is long
  | .apply function is reached argument given => .apply (function.wider within) (is.wider within) reached (argument.wider within) (given.wider within)
  | .lambda domain sort fresh body => .lambda (domain.wider within) (sort.wider within) fresh (body.wider within)
  | .pi domain sort fresh body sort' level => .pi (domain.wider within) (sort.wider within) fresh (body.wider within) (sort'.wider within) level
  | .letIn type sort value given body => .letIn (type.wider within) (sort.wider within) (value.wider within) (given.wider within) (body.wider within)
  | .number is known => .number is (within.number known)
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
/-- What is whole among the declarations it names is so whatever is declared beside. -/
theorem Fit.wider (within : world.Within larger) {types : List Term} {term : Term} (founded : term.Founded world) : ∀ {depth}, Fit world types depth term → Fit larger types depth term := by
  induction term with
  | constant id levels =>
    intro depth fits declared is
    obtain ⟨before, was⟩ := founded (id, levels.length) (by simp [Term.named])
    obtain ⟨now, now_is, _⟩ := within.declared was
    rw [now_is] at is
    obtain rfl := Option.some.inj is
    exact fits before was
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ => ⟨ih (fun part is => founded part (by simp [Term.named, is])) a, jh (fun part is => founded part (by simp [Term.named, is])) b⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ => ⟨ih (fun part is => founded part (by simp [Term.named, is])) a, jh (fun part is => founded part (by simp [Term.named, is])) b, kh (fun part is => founded part (by simp [Term.named, is])) c⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ => ⟨one, ih (fun part is => founded part is) a⟩
  | _ => exact fun h => h
theorem Term.Founded.wider (within : world.Within larger) {term : Term} (is : term.Founded world) : term.Founded larger := fun part among =>
  let ⟨_, known⟩ := is part among; let ⟨_, now, _⟩ := within.declared known; ⟨_, now⟩
rests_on Fit.wider

/-! ### One more declaration -/

/-- The world with this declaration at this id. -/
def World.with (world : World) (id : Int) (declared : Declared) : World := { world with declared := fun other => if other = id then some declared else world.declared other }
/-- The world is whole, and all that its declarations name is declared. -/
structure World.Settled (world : World) : Prop where
  whole : world.Whole
  types : ∀ id declared, world.declared id = some declared → declared.type.Founded world
  values : ∀ id declared value, world.declared id = some declared → declared.kind = .value value → value.Founded world
  rules : ∀ id declared facts, world.declared id = some declared → declared.kind = .recursor facts → (∀ rule ∈ facts.rules, rule.Founded world) ∧ ∀ case ∈ facts.cases, ∃ made, world.declared case = some made
  truths : ∀ yes no, world.truths = some (yes, no) → yes.Founded world ∧ no.Founded world
  counting : ∀ counting, world.counting = some counting → ∀ term ∈ [counting.number, counting.zero, counting.successor, counting.yes, counting.no, counting.natural, counting.negative], term.Founded world
  structures : ∀ id single, world.single id = some single → single.type.Founded world
  literals : ∀ type, world.number = some type ∨ world.text = some type → type.Founded world

/-- A new declaration, or one that keeps a promise: the id is free, or an assumption of the same levels and type has it. -/
def World.Free (world : World) (id : Int) (declared : Declared) : Prop := ∀ before, world.declared id = some before → before = ⟨declared.levels, declared.type, .postulate⟩
theorem World.with_here {id : Int} {declared : Declared} : (world.with id declared).declared id = some declared := by simp [World.with]
theorem World.with_apart {id other : Int} {declared : Declared} (apart : other ≠ id) : (world.with id declared).declared other = world.declared other := by simp [World.with, apart]
theorem World.with_within {id : Int} {declared : Declared} (free : world.Free id declared) : world.Within (world.with id declared) where
  declared := by
    intro other names type kind is
    by_cases same : other = id
    · subst same
      have := free _ is
      injection this with a b c
      exact ⟨declared.kind, by rw [with_here, a, b], .inl c⟩
    · exact ⟨kind, by rw [with_apart same, is], .inr rfl⟩
  single := fun is => is
  shortcut := fun is => is
  counting := fun is => is
  number := fun is => is
  text := fun is => is
  truths := fun is => is
  made := fun is => is

/-- A declaration that computes by nothing or by its value. -/
inductive Direct (good : Term → Prop) : Kind → Prop
  | postulate : Direct good .postulate
  | opaque : Direct good .opaque
  | texts : Direct good (.texts operation)
  | value : good value → Direct good (.value value)
/-- With a declaration whose type and value are whole the world is as settled as before. -/
theorem World.Settled.with (settled : world.Settled) {id : Int} {declared : Declared} (named : id ≠ 0) (free : world.Free id declared) (type : Fit world [] 0 declared.type) (founded : declared.type.Founded world)
    (kind : Direct (fun value => Fit world [] 0 value ∧ value.Founded world) declared.kind) : (world.with id declared).Settled := by
  have within := World.with_within free
  have back : ∀ {other now}, (world.with id declared).declared other = some now → now = declared ∧ other = id ∨ world.declared other = some now := by
    intro other now is
    by_cases same : other = id
    · subst same; rw [with_here] at is; exact .inl ⟨(Option.some.inj is).symm, rfl⟩
    · rw [with_apart same] at is; exact .inr is
  have whole := settled.whole
  have fits : ∀ {term : Term}, Fit world [] 0 term → term.Founded world → Fit (world.with id declared) [] 0 term := fun fit found => fit.wider within found
  have not_recursor : ∀ {facts}, declared.kind ≠ .recursor facts := fun is => by rw [is] at kind; cases kind
  have kept : ∀ {other before}, world.declared other = some before → ∃ now, (world.with id declared).declared other = some now ∧ now.levels = before.levels := fun {other before} is => let ⟨_, there, _⟩ := within.declared (names := before.levels) (type := before.type) (kind := before.kind) is; ⟨_, there, rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    · exact fits (whole.rules _ _ _ is facts_is _ among) ((settled.rules _ _ _ is facts_is).1 _ among)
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
  · intro other single is
    obtain ⟨fit, owner, known, long⟩ := whole.structures _ _ is
    obtain ⟨now, now_is, same⟩ := kept known
    exact ⟨fits fit (settled.structures _ _ is), now, now_is, by rw [same, long]⟩
  · exact fun type is => fits (whole.literals _ is) (settled.literals _ is)
  · intro counting is term among
    obtain ⟨other, before, rfl, nonzero, known, none⟩ := whole.bare _ is _ among
    obtain ⟨now, now_is, same⟩ := kept known
    exact ⟨other, now, rfl, nonzero, now_is, by rw [same, none]⟩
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
  · exact fun other single is => (settled.structures _ _ is).wider within
  · exact fun type is => (settled.literals _ is).wider within
rests_on World.Settled.with

/-- What lets a declaration in: its type is a type, a theorem's a proposition, and the value offered for it, where there is one, has that type. -/
structure Licensed (world : World) (hypotheses : Hypotheses) (type : Term) (law : Bool) (offered : Option Term) : Prop where
  typed : ∃ sort level, Typed world hypotheses type sort ∧ Equal world hypotheses sort (.sort level) ∧ (law = true → level.Same .zero)
  valued : ∀ value, offered = some value → ∃ given, Typed world hypotheses value given ∧ Equal world hypotheses given type
/-- A declaration without free variables is licensed with no variable supposed. -/
theorem Licensed.unsupposed (bare : world.Bare) {type : Term} {law : Bool} {offered : Option Term} (h : Licensed world hypotheses type law offered) (named : type.frees = []) (all : ∀ value, offered = some value → value.frees = []) : Licensed world .none type law offered where
  typed := let ⟨sort, level, typed, equal, is⟩ := h.typed; have ⟨alone, bare_⟩ := typed.unsupposed bare named; ⟨sort, level, alone, equal.unsupposed bare bare_ rfl, is⟩
  valued := fun value is => let ⟨given, typed, equal⟩ := h.valued value is; have ⟨alone, bare_⟩ := typed.unsupposed bare (all value is); ⟨given, alone, equal.unsupposed bare bare_ named⟩
rests_on Licensed.unsupposed
end Language.Kernel
