/- What a world keeps of the steps it came by, however they went: each declaration licensed as the world is now, and which of its constants are types with cases, texts, truths and counts. -/
import links
import parametric
import equated
namespace Language.Kernel

variable {world : World}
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

/-- A world as it came, one declaration of no ground after the other, each let in by the world as it was then: a new one, or one in the place of what was only supposed, which nothing it names comes back to. Beside it stand what each names, and the value it was let in with, where it has one. The ground, whatever steps that took, is not told of. -/
inductive World.Grew (ground : Int → Prop) : World → Dependences → (Int → Option Term) → Prop
  | start {world : World} : (∀ id declared, world.declared id = some declared → ground id) → world.Grew ground (fun _ => none) (fun _ => none)
  | declares {world : World} {all : Dependences} {values : Int → Option Term} {id : Int} {declared : Declared} {own : Prop} {law : Bool} {offered : Option Term} : world.Grew ground all values → ¬ ground id → world.Free id declared → (∀ other, world.single other ≠ none → world.declared other ≠ none) →
      declared.kind.By law offered → Licensed world .none declared law offered → (∀ used, Uses (declared.type :: offered.toList) used → ¬ all.Reaches used id) → (world.with id declared).Grew ground (all.with id ⟨Uses (declared.type :: offered.toList), own⟩) (fun other => if other = id then offered else values other)
  | wider {world larger : World} {all : Dependences} {values : Int → Option Term} : world.Grew ground all values → world.Within larger → (∀ id declared, larger.declared id = some declared → ground id ∨ world.declared id = some declared) → larger.Grew ground all values
/-- It is no recursor, and what it says names no level parameter but its own. -/
structure Declared.Lone (declared : Declared) : Prop where
  bare : ∀ facts, declared.kind ≠ .recursor facts
  type : declared.type.Owns declared.levels
  value : ∀ value, declared.kind = .value value → value.Owns declared.levels
theorem Declared.lone_by {declared : Declared} {law : Bool} {offered : Option Term} (by_ : declared.kind.By law offered) (owns : ∀ term ∈ declared.type :: offered.toList, term.Owns declared.levels) : declared.Lone where
  bare := fun _ kind => by rw [kind] at by_; cases by_
  type := owns _ List.mem_cons_self
  value := fun _ kind => by rw [kind] at by_; cases by_; exact owns _ (by simp)
/-- Each declaration of no ground stands by itself. -/
def World.Lets (world : World) (ground : Int → Prop) : Prop := ∀ id declared, world.declared id = some declared → ground id ∨ declared.Lone

/-! ### The types with cases a world holds, and what is told of them -/

/-- A definition, a law or an opaque value, and its value. -/
structure Valued where
  id : Int
  declared : Declared
  value : Term
/-- What a world has besides, one after the other: types declared together, or a value. -/
inductive Layer where
  | types (pattern : Pattern)
  | value (one : Valued)
def Layer.ids : Layer → List Int
  | .types pattern => pattern.ids
  | .value one => [one.id]
/-- The constants of these types, those without parameters, those with and the values between them, and the equalities. -/
def grounds (chains : List Links) (layers : List Layer) (equalities : List Equating) (id : Int) : Prop := (∃ links ∈ chains, id ∈ links.ids) ∨ (∃ layer ∈ layers, id ∈ layer.ids) ∨ ∃ equating ∈ equalities, id ∈ equating.ids
/-- What such a world is read from: the constants of its types, and the type of the texts. -/
def World.ground (world : World) (chains : List Links) (layers : List Layer) (equalities : List Equating) (id : Int) : Prop := grounds chains layers equalities id ∨ world.text = some (.constant id [])
open Classical in
/-- The world with no other declarations than these. -/
noncomputable def World.only (world : World) (among : Int → Prop) : World :=
  { world with declared := fun id => if among id then world.declared id else none, block := fun id => if among id then world.block id else none, shortcut := fun _ _ => False }
theorem World.only_declared {among : Int → Prop} {id : Int} {declared : Declared} : (world.only among).declared id = some declared ↔ among id ∧ world.declared id = some declared := by simp [World.only]
theorem World.only_block {among : Int → Prop} {id : Int} {block : Block} : (world.only among).block id = some block ↔ among id ∧ world.block id = some block := by simp [World.only]
theorem World.only_within {among : Int → Prop} : (world.only among).Within world := ⟨fun is => ⟨_, (World.only_declared.mp is).2, .inr rfl⟩, fun is => (World.only_block.mp is).2, False.elim, id, id, id, id, id⟩
/-- A value is let in by the world before it, where all it names is declared. -/
structure Valued.Fits (one : Valued) (world before : World) : Prop where
  declared : world.declared one.id = some one.declared
  licensed : ∃ law, one.declared.kind.By law (some one.value) ∧ Licensed before .none one.declared law (some one.value)
  names : ∀ used, Uses [one.declared.type, one.value] used → before.declared used ≠ none
/-- The quotients of a world: over which type of equality, and the ids of a quotient, the maker of its values and the two functions out of it. -/
structure Parting where
  equality : Int
  quotient : Int
  maker : Int
  lifter : Int
  inducter : Int
namespace Parting
def added (parting : Parting) : List (Int × Entry) := Quotients.parts parting.equality parting.quotient parting.maker parting.lifter parting.inducter
def ids (parting : Parting) : List Int := [parting.quotient, parting.maker, parting.lifter, parting.inducter]
/-- The world has all that they declare, and knows their maker. -/
structure Declared (parting : Parting) (world : World) : Prop where
  each : ∀ one ∈ parting.added, world.declared one.1 = some one.2.1
  made : world.made = some parting.maker
end Parting
/-- What a world is read from: its ground, and its quotients where it has them. -/
def World.basis (world : World) (chains : List Links) (layers : List Layer) (equalities : List Equating) (parting : Option Parting) (id : Int) : Prop := world.ground chains layers equalities id ∨ ∃ one ∈ parting, id ∈ one.ids
/-- These are the quotients a world has: over one of its equalities, under ids of their own. -/
structure World.Divided (world : World) (chains : List Links) (layers : List Layer) (equalities : List Equating) (parting : Option Parting) : Prop where
  right : ∀ one ∈ parting, one.ids.Nodup ∧ one.Declared world ∧ ∃ equating ∈ equalities, one.equality = equating.type
  apart : ∀ one ∈ parting, ∀ id ∈ one.ids, ¬ world.ground chains layers equalities id
theorem World.undivided {world : World} {chains : List Links} {layers : List Layer} {equalities : List Equating} : world.Divided chains layers equalities none := ⟨nofun, nofun⟩
/-- These types are let in where they stand: all they name is of the ground, and what they say is typed by a world that the rules came by, of which this one has all. What that world has beside the ground, promises among it, came one declaration after the other; each of its types with cases is of the ground; and where it had the quotients already, these types have no level parameters. -/
structure Pattern.Judged (pattern : Pattern) (world : World) (chains : List Links) (older : List Layer) (equalities : List Equating) : Prop where
  names : pattern.Names fun id => (world.only (world.ground chains older equalities)).declared id ≠ none
  judged : ∃ (was : World) (parting : Option Parting) (all : Dependences) (values : Int → Option Term), was.Within world ∧ (∀ id, was.block id ≠ none → world.ground chains older equalities id ∧ (world.declared id ≠ none → was.declared id ≠ none)) ∧ world.Divided chains older equalities parting ∧ (∀ one ∈ parting, pattern.names = [] ∧ one.Declared was) ∧
    was.Grew (world.basis chains older equalities parting) all values ∧ pattern.Fits was
/-- So are those that the ground alone types. -/
theorem Pattern.Fits.judged {pattern : Pattern} {world : World} {chains : List Links} {older : List Layer} {equalities : List Equating} (fits : pattern.Fits (world.only (world.ground chains older equalities))) : pattern.Judged world chains older equalities :=
  ⟨fits.names, _, none, _, _, World.only_within, fun id is => by
    obtain ⟨_, is⟩ := Option.ne_none_iff_exists'.mp is
    have inside := (World.only_block.mp is).1
    refine ⟨inside, fun known => ?_⟩
    obtain ⟨_, known⟩ := Option.ne_none_iff_exists'.mp known
    rw [World.only_declared.mpr ⟨inside, known⟩]; nofun, World.undivided, nofun, .start fun _ _ known => .inl (World.only_declared.mp known).1, fits⟩
/-- The world has it, and it is let in after these; types are more than links.lean has. -/
def Layer.Fits (world : World) (chains : List Links) (older : List Layer) (equalities : List Equating) : Layer → Prop
  | .types pattern => pattern.Right ∧ pattern.Declared world ∧ pattern.Wider ∧ pattern.Judged world chains older equalities
  | .value one => one.Fits world (world.only (world.ground chains older equalities))
/-- These types and values, the last first: each shares no constant with those before it, and is let in by a world that declares these alone, beside the types without parameters, the equalities and the type of the texts. -/
inductive World.Laid (world : World) (chains : List Links) (equalities : List Equating) : List Layer → Prop
  | none : world.Laid chains equalities []
  | more {layer : Layer} {older : List Layer} : world.Laid chains equalities older → (∀ id ∈ layer.ids, ¬ world.ground chains older equalities id) → layer.Fits world chains older equalities → world.Laid chains equalities (layer :: older)
/-- These are all types with cases a world has, no two of them sharing an id; and nothing in it computes at once. -/
structure World.Listed (world : World) (chains : List Links) (layers : List Layer) (equalities : List Equating) : Prop where
  stand : ∀ links ∈ chains, links.Right ∧ links.Declared world
  apart : chains.Pairwise fun one other => ∀ id ∈ one.ids, id ∉ other.ids
  equated : ∀ equating ∈ equalities, equating.Right ∧ equating.Declared world
  equalities_apart : equalities.Pairwise fun one other => ∀ id ∈ one.ids, id ∉ other.ids
  unlike : ∀ equating ∈ equalities, ∀ id ∈ equating.ids, ∀ links ∈ chains, id ∉ links.ids
  laid : world.Laid chains equalities layers
  blocks : ∀ id, world.block id ≠ none → (∃ links ∈ chains, id = links.type) ∨ (∃ pattern, .types pattern ∈ layers ∧ id ∈ pattern.types) ∨ ∃ equating ∈ equalities, id = equating.type
  shortcuts : ∀ id kind, ¬ world.shortcut id kind
section
variable {chains : List Links} {layers older : List Layer} {equalities : List Equating}
theorem World.ground_more {layer : Layer} {id : Int} : world.ground chains (layer :: layers) equalities id ↔ id ∈ layer.ids ∨ world.ground chains layers equalities id := by
  have first : (∃ one ∈ layer :: layers, id ∈ one.ids) ↔ id ∈ layer.ids ∨ ∃ one ∈ layers, id ∈ one.ids := by simp
  unfold World.ground grounds; rw [first]
  constructor
  · rintro ((is | (is | is) | is) | is)
    · exact .inr (.inl (.inl is))
    · exact .inl is
    · exact .inr (.inl (.inr (.inl is)))
    · exact .inr (.inl (.inr (.inr is)))
    · exact .inr (.inr is)
  · rintro (is | (is | is | is) | is)
    · exact .inl (.inr (.inl (.inl is)))
    · exact .inl (.inl is)
    · exact .inl (.inr (.inl (.inr is)))
    · exact .inl (.inr (.inr is))
    · exact .inr is
/-- Each of them, and what was there before it. -/
theorem World.Laid.each (laid : world.Laid chains equalities layers) : ∀ layer ∈ layers, (∀ id ∈ layer.ids, ¬ world.ground chains [] equalities id) ∧
    ∃ older, (∀ id, world.ground chains older equalities id → world.ground chains layers equalities id) ∧ (∀ id ∈ layer.ids, ¬ world.ground chains older equalities id) ∧ layer.Fits world chains older equalities := by
  induction laid with
  | none => exact nofun
  | @more first older _ apart fits ih =>
    intro layer among
    rcases List.mem_cons.mp among with rfl | among
    · exact ⟨fun id inside is => apart id inside (is.imp_left fun is => is.imp_right fun is => is.imp_left fun ⟨_, none_, _⟩ => nomatch none_), _, fun _ is => World.ground_more.mpr (.inr is), apart, fits⟩
    · obtain ⟨start, before, less, rest⟩ := ih layer among
      exact ⟨start, before, fun id is => World.ground_more.mpr (.inr (less id is)), rest⟩
/-- Two that share a constant are one. -/
theorem World.Laid.once (laid : world.Laid chains equalities layers) : ∀ one ∈ layers, ∀ other ∈ layers, ∀ id ∈ one.ids, id ∈ other.ids → one = other := by
  induction laid with
  | none => exact nofun
  | @more first older _ apart _ ih =>
    intro one among other among' id inside inside'
    rcases List.mem_cons.mp among with rfl | before <;> rcases List.mem_cons.mp among' with rfl | before'
    · rfl
    · exact absurd (.inl (.inr (.inl ⟨_, before', inside'⟩))) (apart id inside)
    · exact absurd (.inl (.inr (.inl ⟨_, before, inside⟩))) (apart id inside')
    · exact ih one before other before' id inside inside'
theorem World.Listed.patterned (listed : world.Listed chains layers equalities) : ∀ pattern, .types pattern ∈ layers → pattern.Right ∧ pattern.Declared world := fun _ among => let ⟨_, _, _, _, right, declared, _⟩ := listed.laid.each _ among; ⟨right, declared⟩
/-- What a value is declared as is no type with cases, none of its cases and no recursor. -/
theorem World.Listed.valued (listed : world.Listed chains layers equalities) : ∀ one, .value one ∈ layers → world.declared one.id = some one.declared ∧ one.declared.Lone ∧ (one.declared.kind = .value one.value ∨ one.declared.kind = .opaque) := fun _ among => by
  obtain ⟨_, _, _, _, declared, ⟨_, by_, licensed⟩, _⟩ := listed.laid.each _ among
  refine ⟨declared, Declared.lone_by by_ licensed.owns, ?_⟩
  generalize Declared.kind _ = kind at by_
  cases by_ with
  | value => exact .inl rfl
  | «opaque» => exact .inr rfl
theorem World.Listed.between (listed : world.Listed chains layers equalities) : ∀ links ∈ chains, ∀ layer ∈ layers, ∀ id ∈ links.ids, id ∉ layer.ids := fun _ among layer among' id inside inside' => (listed.laid.each layer among').1 id inside' (.inl (.inl ⟨_, among, inside⟩))
theorem World.Listed.beside (listed : world.Listed chains layers equalities) : ∀ equating ∈ equalities, ∀ id ∈ equating.ids, ¬ ((∃ links ∈ chains, id ∈ links.ids) ∨ ∃ layer ∈ layers, id ∈ layer.ids) := fun _ among id inside is =>
  is.elim (fun ⟨_, among', inside'⟩ => listed.unlike _ among id inside _ among' inside') fun ⟨layer, among', inside'⟩ => (listed.laid.each layer among').1 id inside' (.inl (.inr (.inr ⟨_, among, inside⟩)))
end
/-- What such a world is told of: the truths are the two cases of one of these types, the counts another, the int's cases two constants, and the texts are of a type without cases. -/
structure World.Linked (world : World) (chains : List Links) (layers : List Layer) (equalities : List Equating) : Prop extends world.Listed chains layers equalities where
  settled : world.Settled
  counts : ∀ counting, world.counting = some counting → ∃ links ∈ chains, ∃ zero successor : Fin links.cases.length, links.names = [] ∧ links.cases[zero].2 = false ∧ links.cases[successor].2 = true ∧
    counting.number = .constant links.type [] ∧ counting.zero = .constant links.cases[zero].1 [] ∧ counting.successor = .constant links.cases[successor].1 [] ∧ world.truths = some (counting.yes, counting.no)
  signs : ∀ natural negative, world.signs = some (natural, negative) → ∃ one two, natural = .constant one [] ∧ negative = .constant two []
  texts : ∀ type, world.text = some type → ∃ id, type = .constant id [] ∧ world.declared id = some ⟨[], .sort (.successor .zero), .postulate⟩ ∧ world.block id = none
  truths : ∀ yes no, world.truths = some (yes, no) → ∃ links ∈ chains, ∃ one two : Fin links.cases.length, links.names = [] ∧ links.cases[one].2 = false ∧ links.cases[two].2 = false ∧ yes = .constant links.cases[one].1 [] ∧ no = .constant links.cases[two].1 []
/-- A case that holds a value of the type itself, or none. -/
def Links.Own (type : Int) (fields : Nat) (of : Term) : Prop := fields = 0 ∨ of = .pi (.constant type []) (.constant type [])
/-- A type of two such cases, without level parameters, is one of the types without parameters, with these cases. -/
theorem World.Listed.two {chains : List Links} {layers : List Layer} {equalities : List Equating} (listed : world.Listed chains layers equalities) {type one two : Int} {fields fields' : Nat} {of of' : Term} {plain : Bool} (is : world.block type = some ⟨[], 0, [⟨type, 0, [⟨one, fields, of⟩, ⟨two, fields', of'⟩]⟩], plain⟩)
    (own : Links.Own type fields of) (own' : Links.Own type fields' of') : ∃ links ∈ chains, type = links.type ∧ links.names = [] ∧ ∃ holds holds', links.cases = [(one, holds), (two, holds')] ∧ fields = holds.toNat ∧ fields' = holds'.toNat := by
  obtain ⟨links, among, rfl⟩ : ∃ links ∈ chains, type = links.type := (listed.blocks _ (by rw [is]; nofun)).resolve_right fun other => by
    rcases other with ⟨pattern, among, same⟩ | ⟨equating, among, same⟩
    · obtain ⟨_, older, _, apart, _, declared, some_, fits⟩ := listed.laid.each _ among
      have whole := Option.some.inj ((declared.block _ same).symm.trans is)
      have params : pattern.params = 0 := congrArg Block.parameters whole
      have families := congrArg Block.families whole
      obtain ⟨kin, alone⟩ : ∃ kin, pattern.kinds = [kin] := by
        rcases kinds : pattern.kinds with _ | ⟨kin, _ | ⟨_, _⟩⟩
        · rw [Pattern.block, kinds] at families; cases families
        · exact ⟨kin, rfl⟩
        · rw [Pattern.block, kinds] at families; simp [List.mapIdx_cons] at families
      simp only [Pattern.block, alone, List.mapIdx_cons, List.mapIdx_nil, Pattern.family, List.cons.injEq, Family.mk.injEq, and_true] at families
      obtain ⟨kin_type, bare, cases_⟩ := families
      have own_kin : pattern.kin 0 = kin := by simp [Pattern.kin, alone]
      obtain ⟨shape, inside, more⟩ : ∃ shape ∈ kin.cases, 0 < shape.fields ∨ 1 < shape.holds ∨ ∃ own, own < shape.holds ∧ 0 < shape.arms own := by
        rcases some_ with some_ | some_ | ⟨other, among, some_⟩
        · omega
        · simp [alone] at some_
        · cases List.mem_singleton.mp (alone ▸ among); exact (some_.resolve_left (by omega)).resolve_left fun more => more (by simpa using congrArg List.length cases_)
      have there : (⟨shape.id, shape.size, pattern.case_type 0 shape⟩ : Case) ∈ [⟨one, fields, of⟩, ⟨two, fields', of'⟩] := cases_ ▸ List.mem_map.mpr ⟨shape, inside, rfl⟩
      have low : ∀ own, (shape.places own).length ≤ shape.size := fun _ => Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
      have low_ : shape.fields ≤ shape.size := low false
      have low' : shape.holds ≤ shape.size := low true
      have some_more : 0 < shape.size := by rcases more with _ | _ | ⟨_, _, _⟩ <;> omega
      have made : pattern.case_type 0 shape = .pi (.constant type []) (.constant type []) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Case.mk.injEq] at there
        rcases there with ⟨_, count, rfl⟩ | ⟨_, count, rfl⟩
        · exact own.resolve_left (by have := some_more; omega)
        · exact own'.resolve_left (by have := some_more; omega)
      -- the one place it has is another value's, whose type is over nothing
      rw [Pattern.case_type, params, Term.gathered, Term.gathered, List.range_zero, List.foldr_nil] at made
      obtain ⟨count, is⟩ : ∃ count, shape.size = count + 1 := ⟨shape.size - 1, by omega⟩
      have one_ : count = 0 := by
        rw [is, List.range_succ_eq_map, List.foldr_cons] at made
        injection made with _ made
        cases count with
        | zero => rfl
        | succ count => rw [List.range_succ_eq_map] at made; cases made
      subst one_
      -- nor is it a function to a value of the type
      have more := more.resolve_right fun more => by
        obtain ⟨own_, inside_, arms_⟩ := more.resolve_left (by omega)
        obtain rfl : own_ = 0 := by omega
        have at_ : (shape.places true)[0] = 0 := by have := List.mem_range.mp (List.mem_filter.mp (List.getElem_mem inside_)).1; change _ < shape.size at this; omega
        have other : shape.turns[0]?.map Option.isSome = some true := by
          have := (List.mem_filter.mp (List.getElem_mem inside_)).2; rw [at_] at this; exact beq_iff_eq.mp this
        have none_ : shape.before true 0 = 0 := by simp [Shape.before]
        rw [is, List.range_succ_eq_map, List.foldr_cons] at made
        injection made with made
        obtain ⟨arms, is_⟩ : ∃ arms, shape.arms 0 = arms + 1 := ⟨shape.arms 0 - 1, by omega⟩
        rw [Pattern.lies, other, ite_eq_left rfl, none_, Pattern.held, is_, Term.gathered, List.range_succ_eq_map] at made
        cases made
      have other : shape.turns[0]?.map Option.isSome = some false := by
        obtain ⟨low, is_⟩ : (shape.places false)[0]'more ∈ List.range shape.turns.length ∧ (shape.turns[(shape.places false)[0]'more]?.map Option.isSome == some false) = true := List.mem_filter.mp (List.getElem_mem more)
        have low := List.mem_range.mp low
        have zero : (shape.places false)[0]'more = 0 := by change shape.turns.length = _ at is; omega
        rw [zero] at is_; exact beq_iff_eq.mp is_
      have first : shape.seen 0 0 0 (shape.field (shape.before false 0)) = .constant type [] := by
        rw [is, List.range_succ_eq_map, List.foldr_cons] at made
        injection made with made
        rwa [Pattern.lies, other, ite_eq_right (by nofun)] at made
      have none_ : shape.before false 0 = 0 := by simp [Shape.before]
      rw [none_, Shape.seen, Shape.seen_in] at first
      have first : shape.field 0 = .constant type [] := by
        generalize shape.field 0 = t at first
        cases t <;> simp [Term.renumbered] at first; obtain ⟨rfl, rfl⟩ := first; rfl
      have known := fits.names.fields kin (by simp [alone]) shape inside 0 more type (by rw [first]; rfl)
      obtain ⟨_, known⟩ := Option.ne_none_iff_exists'.mp known
      exact apart type (by rw [Layer.ids, Pattern.ids, Pattern.added, alone]; simp [Pattern.own, kin_type]) (World.only_declared.mp known).1
    · exact absurd (congrArg Block.parameters (Option.some.inj ((same ▸ (listed.equated _ among).2.block).symm.trans is))) (by decide : ¬ (2 = 0))
  have same := Option.some.inj (((listed.stand _ among).2.block).symm.trans is)
  simp only [Links.block, Block.mk.injEq, List.cons.injEq, Family.mk.injEq, true_and, and_true] at same
  obtain ⟨names, cases_, _⟩ := same
  refine ⟨links, among, rfl, names, ?_⟩
  rcases is : links.cases with _ | ⟨⟨a, b⟩, _ | ⟨⟨c, d⟩, _ | ⟨_, _⟩⟩⟩ <;> simp [is] at cases_
  obtain ⟨⟨rfl, rfl, _⟩, rfl, rfl, _⟩ := cases_
  exact ⟨b, d, rfl, rfl, rfl⟩
/-- The counts are so where the rules let them in. -/
theorem World.Listed.counted {chains : List Links} {layers : List Layer} {equalities : List Equating} (listed : world.Listed chains layers equalities) {counting : Counting} (of : counting.Of world) : ∃ links ∈ chains, ∃ zero successor : Fin links.cases.length, links.names = [] ∧ links.cases[zero].2 = false ∧ links.cases[successor].2 = true ∧
    counting.number = .constant links.type [] ∧ counting.zero = .constant links.cases[zero].1 [] ∧ counting.successor = .constant links.cases[successor].1 [] ∧ world.truths = some (counting.yes, counting.no) := by
  obtain ⟨_, _, _, _, number, zero, successor, truths, is⟩ := of
  obtain ⟨links, among, rfl, names, holds, holds', cases_, a, b⟩ := listed.two is (.inl rfl) (.inr (by rw [number]))
  cases holds <;> cases a
  cases holds' <;> cases b
  exact ⟨links, among, ⟨0, by simp [cases_]⟩, ⟨1, by simp [cases_]⟩, names, by simp [cases_], by simp [cases_], number, by simp [cases_, zero], by simp [cases_, successor], truths⟩
/-- A type of the rules without parameters, one case of which is just that type, has no indices. -/
theorem World.Listed.unindexed {chains : List Links} {layers : List Layer} {equalities : List Equating} (listed : world.Listed chains layers equalities) {type one : Int} {names : List String} {indices : Nat} {cases : List Case} {plain : Bool} (is : world.block type = some ⟨names, 0, [⟨type, indices, ⟨one, 0, .constant type []⟩ :: cases⟩], plain⟩) : indices = 0 := by
  rcases listed.blocks _ (by rw [is]; nofun) with ⟨links, among, same⟩ | ⟨pattern, among, same⟩ | ⟨equating, among, same⟩
  · have whole := Option.some.inj ((same ▸ (listed.stand _ among).2.block).symm.trans is)
    simp only [Links.block, Block.mk.injEq, List.cons.injEq, Family.mk.injEq] at whole
    exact whole.2.2.1.1.2.1.symm
  · obtain ⟨_, older, _, _, _, declared, _⟩ := listed.laid.each _ among
    have whole := Option.some.inj ((declared.block _ same).symm.trans is)
    have params : pattern.params = 0 := congrArg Block.parameters whole
    have families := congrArg Block.families whole
    obtain ⟨kin, alone⟩ : ∃ kin, pattern.kinds = [kin] := by
      rcases kinds : pattern.kinds with _ | ⟨kin, _ | ⟨_, _⟩⟩
      · rw [Pattern.block, kinds] at families; cases families
      · exact ⟨kin, rfl⟩
      · rw [Pattern.block, kinds] at families; simp [List.mapIdx_cons] at families
    simp only [Pattern.block, alone, List.mapIdx_cons, List.mapIdx_nil, Pattern.family, List.cons.injEq, Family.mk.injEq, and_true] at families
    obtain ⟨-, rfl, cases_⟩ := families
    have own_kin : pattern.kin 0 = kin := by simp [Pattern.kin, alone]
    rcases shapes : kin.cases with _ | ⟨shape, others⟩
    · simp [shapes] at cases_
    simp only [shapes, List.map_cons, List.cons.injEq, Case.mk.injEq] at cases_
    obtain ⟨⟨-, none_, made⟩, -⟩ := cases_
    rw [Pattern.case_type, params, none_, own_kin] at made
    have made : ((pattern.word (pattern.kin 0).type).applied (binders pattern.params 0 ++ Pattern.targets kin.indices shape 0 0)) = .constant type [] := made
    rw [params] at made
    rcases long : kin.indices with _ | count
    · rfl
    · rw [long, Pattern.targets, List.range_succ, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, Term.applied, List.foldl_append] at made
      cases made
  · exact absurd (congrArg Block.parameters (Option.some.inj ((same ▸ (listed.equated _ among).2.block).symm.trans is))) (by decide : ¬ (2 = 0))
/-- And so are the truths. -/
theorem World.Listed.truthed {chains : List Links} {layers : List Layer} {equalities : List Equating} (listed : world.Listed chains layers equalities) {yes no : Term} (truths : world.Truths yes no) : ∃ links ∈ chains, ∃ one two : Fin links.cases.length, links.names = [] ∧ links.cases[one].2 = false ∧ links.cases[two].2 = false ∧ yes = .constant links.cases[one].1 [] ∧ no = .constant links.cases[two].1 [] := by
  obtain ⟨_, _, _, _, _, rfl, rfl, is | is⟩ := truths <;> obtain rfl := listed.unindexed is <;> obtain ⟨links, among, _, names, holds, holds', cases_, a, b⟩ := listed.two is (.inl rfl) (.inl rfl) <;> cases holds <;> cases a <;> cases holds' <;> cases b
  · exact ⟨links, among, ⟨0, by simp [cases_]⟩, ⟨1, by simp [cases_]⟩, names, by simp [cases_], by simp [cases_], by simp [cases_], by simp [cases_]⟩
  · exact ⟨links, among, ⟨1, by simp [cases_]⟩, ⟨0, by simp [cases_]⟩, names, by simp [cases_], by simp [cases_], by simp [cases_], by simp [cases_]⟩
/-- The type of the texts, in a settled world, takes no levels. -/
theorem World.Settled.text_is (settled : world.Settled) {text : Int} {declared : Declared} (is : world.text = some (.constant text [])) (known : world.declared text = some declared) (type : declared.type = .sort (.successor .zero)) (kind : declared.kind = .postulate) : world.declared text = some ⟨[], .sort (.successor .zero), .postulate⟩ := by
  have none_ : declared.levels = [] := List.length_eq_zero_iff.mp (settled.whole.literals _ is declared known).symm
  obtain ⟨_, _, _⟩ := declared
  subst type kind none_; exact known
end Language.Kernel
