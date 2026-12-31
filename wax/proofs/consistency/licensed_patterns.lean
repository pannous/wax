/- What lets a block in lets the types with parameters and indices in as parametric.lean states them: what the rules find of each case is how many values it holds and which are of the block's own types, and so the block is taken apart no further than its cases allow.
   This is said of `LicensedBlock` itself, so it is checked beside the kernel's rules: test/wax/test_checker_proof.sh. -/
import history
import levels_still
namespace Language.Kernel
variable {world : World} {h : Hypotheses} {frame : Frame} {found : List (List CaseFound)} {taken : Taken} {key : Int}

/-! ### What ends in a variable that stands for a type keeps doing so -/

/-- The counts' successor is a constant. -/
def World.Followed (world : World) : Prop := ∀ counting, world.counting = some counting → ∃ id, counting.successor = .constant id []
/-- A function type that ends in this variable, whatever that is given; or no function type, but the variable so. -/
def Term.EndsAt (key : Int) : Term → Prop
  | .pi _ body => body.EndsAt key
  | term => term.head = .free key
theorem Term.EndsAt.of_head {t : Term} (head : t.head = .free key) : t.EndsAt key := by cases t <;> first | exact head | cases head
theorem placed_head {values : List Term} {depth : Nat} : ∀ {t : Term}, t.head = .free key → (t.placed values depth).head = .free key := by
  intro t
  induction t with
  | apply _ _ ih _ => exact fun is => ih is
  | free => exact fun is => is
  | _ => exact nofun
theorem Term.EndsAt.placed {values : List Term} : ∀ {t : Term} {depth : Nat}, t.EndsAt key → (t.placed values depth).EndsAt key := by
  intro t
  induction t with
  | pi _ _ _ ih => exact fun is => ih (depth := _ + 1) is
  | _ => exact fun is => .of_head (placed_head is)
theorem head_named : ∀ {t : Term}, t.head = .free key → key ∈ t.frees := by
  intro t
  induction t with
  | apply _ _ ih _ => exact fun is => List.mem_append_left _ (ih is)
  | free => exact fun is => by cases is; exact List.mem_singleton_self _
  | _ => exact nofun
theorem Term.EndsAt.named : ∀ {t : Term}, t.EndsAt key → key ∈ t.frees := by
  intro t
  induction t with
  | pi _ _ _ ih => exact fun is => List.mem_append_right _ (ih is)
  | _ => exact fun is => head_named is
/-- The type of a function type is a level. -/
theorem Typed.of_pi {domain body one type : Term} (typed : Typed world h one type) (same : one = .pi domain body) : ∃ level, type = .sort level := by
  cases typed with
  | pi => exact ⟨_, rfl⟩
  | number is => subst same; cases is
  | _ => cases same
/-- A function type computes to nothing but itself. -/
theorem Becomes.pi_still (zeroed : world.Zeroed) {domain body one other : Term} : Becomes world h one other → one = .pi domain body → other = .pi domain body
  | .here _, same => same
  | .past _ is rest, same => rest.pi_still zeroed (is.pi_still zeroed same)
  | .iota .., same | .lifted .., same | .induced .., same => by have := congrArg Term.head same; rw [Term.head_applied] at this; cases this
  | .none _ is, same | .next _ is _, same => by subst same; cases is
  | .expanded _ _ typed is _ _ _, same | .only _ _ _ typed is _ _ _, same => by obtain ⟨_, rfl⟩ := typed.of_pi same; exact absurd (is.sort_still zeroed rfl) (applied_no_sort nofun)
  | .first known _, same => by obtain ⟨_, is⟩ := zeroed _ known; rw [is] at same; cases same
theorem counts_headless {t : Term} (head : t.head = .free key) : t.count = none := by cases t <;> first | rfl | cases head
/-- Whatever a variable is given, whose type ends in a level, has a type that ends in it. -/
theorem Typed.of_head (zeroed : world.Zeroed) {level : Level} {type : Term} (lies : h key = some type) (ends : type.Ends level) {one type' : Term} (typed : Typed world h one type') (head : one.head = .free key) : type'.Ends level := by
  rw [← Term.taken_apart one, head] at typed
  exact Typed.spent zeroed (fun type typed => by
    cases typed with
    | free known => cases lies.symm.trans known; exact ends
    | number is => cases is) typed
/-- What a variable whose type ends in a level is given stays given to it. -/
theorem Becomes.head_still (zeroed : world.Zeroed) (followed : world.Followed) {level : Level} {type : Term} (lies : h key = some type) (ends : type.Ends level) {one other : Term} : Becomes world h one other → one.head = .free key → other.head = .free key
  | .here _, same => same
  | .past _ is rest, same => rest.head_still zeroed followed lies ends (is.head_still zeroed followed lies ends same)
  | .apply is _, same => is.head_still zeroed followed lies ends same
  | .iota .., same | .lifted .., same | .induced .., same => by rw [Term.head_applied] at same; cases same
  | .none _ is, same | .next _ is _, same => absurd (counts_headless same) (by rw [is]; exact nofun)
  | .expanded _ _ typed is _ _ _, same | .only _ _ _ typed is _ _ _, same => by
    have ends_ := typed.of_head zeroed lies ends same
    exact absurd ((is.ends_still zeroed ends_) ▸ ends_) (applied_no_ends id)
  | .first known _, same => by obtain ⟨_, is⟩ := zeroed _ known; rw [is] at same; cases same
  | .successor known _ _, same => by obtain ⟨_, is⟩ := followed _ known; rw [is] at same; cases same
theorem Becomes.reaches_still (zeroed : world.Zeroed) (followed : world.Followed) {level : Level} {type : Term} (lies : h key = some type) (ends : type.Ends level) {one other : Term} (is : Becomes world h one other) (reaches : one.EndsAt key) : other.EndsAt key := by
  cases one with
  | pi => rw [is.pi_still zeroed rfl]; exact reaches
  | _ => exact .of_head (is.head_still zeroed followed lies ends reaches)
/-- A field that ends in a type of the block is found to hold a value of it. -/
theorem Frame.Positive.reaching (zeroed : world.Zeroed) (followed : world.Followed) {level : Level} {type : Term} (among : key ∈ frame.types) (lies : h key = some type) (ends : type.Ends level) {field : Term} {holds : Bool} (positive : frame.Positive world h field holds) : field.EndsAt key → holds = true := by
  induction positive with
  | without becomes without => exact fun reaches => absurd (becomes.reaches_still zeroed followed lies ends reaches).named (without key among)
  | is => exact fun _ => rfl
  | function becomes _ _ _ _ ih => exact fun reaches => ih (by
      have := becomes.reaches_still zeroed followed lies ends reaches
      exact Term.EndsAt.placed (t := _) (depth := 0) this)

/-! ### A function type gone into, binder by binder -/

/-- The binder at this place is of a type that ends in this variable. -/
def Term.Asks (key : Int) : Nat → Term → Prop
  | 0, .pi domain _ => domain.EndsAt key
  | place + 1, .pi _ body => body.Asks key place
  | _, _ => False
theorem Term.Asks.placed {values : List Term} : ∀ {place : Nat} {t : Term} {depth : Nat}, t.Asks key place → (t.placed values depth).Asks key place := by
  intro place
  induction place with
  | zero => intro t depth asks; cases t <;> first | exact asks.elim | exact Term.EndsAt.placed asks
  | succ place ih => intro t depth asks; cases t <;> first | exact asks.elim | exact ih (depth := depth + 1) asks
theorem Takes.asks {term rest : Term} {keys : List Int} (takes : Takes world h term keys rest) : ∀ {place : Nat}, term.Asks key (keys.length + place) → rest.Asks key place := by
  induction takes with
  | rest => intro place asks; rwa [List.length_nil, Nat.zero_add] at asks
  | next _ _ _ ih => intro place asks; rw [List.length_cons, Nat.add_right_comm] at asks; exact ih (Term.Asks.placed (t := _) (depth := 0) asks)
theorem Opens.asks {term rest : Term} {entered : List (Int × Term)} (opens : Opens h term entered rest) : ∀ {place : Nat} {one : Int × Term}, term.Asks key place → entered[place]? = some one → one.2.EndsAt key := by
  induction opens with
  | rest => intro _ _ _ is; cases is
  | binder _ _ _ ih =>
    intro place one asks is
    cases place with
    | zero => cases is; exact asks
    | succ place => exact ih (Term.Asks.placed (t := _) (depth := 0) asks) is
theorem Takes.ends_level {level : Level} {term rest : Term} {keys : List Int} (takes : Takes world h term keys rest) : term.Ends level → rest.Ends level := by
  induction takes with
  | rest => exact id
  | next _ _ _ ih => exact fun ends => ih (Term.Ends.placed (t := _) (depth := 0) ends)
theorem Opens.ends_level {level : Level} {term rest : Term} {entered : List (Int × Term)} (opens : Opens h term entered rest) : term.Ends level → rest.Ends level := by
  induction opens with
  | rest => exact id
  | binder _ _ _ ih => exact fun ends => ih (Term.Ends.placed (t := _) (depth := 0) ends)

/-! ### Function types of so many binders -/

theorem gathered_spans {types : Nat → Term} {body : Term} {count : Nat} : (Term.gathered false count types body).spans = count + body.spans := by
  induction count generalizing types with
  | zero => exact (Nat.zero_add _).symm
  | succ count ih => rw [gathered_next, Term.spans, ih]; omega
theorem gathered_reaches {types : Nat → Term} {body : Term} {count : Nat} (reaches : body.EndsAt key) : (Term.gathered false count types body).EndsAt key := by
  induction count generalizing types with
  | zero => exact reaches
  | succ count ih => rw [gathered_next]; exact ih
/-- Its binders ask what the type of each does, and then what is in them. -/
theorem gathered_asks {types : Nat → Term} {body : Term} {count place : Nat} (low : place < count) (reaches : (types place).EndsAt key) : (Term.gathered false count types body).Asks key place := by
  induction count generalizing types place with
  | zero => omega
  | succ count ih =>
    rw [gathered_next]
    cases place with
    | zero => exact reaches
    | succ place => exact ih (types := fun place => types (place + 1)) (by omega) reaches
theorem gathered_asks_in {types : Nat → Term} {body : Term} {count place : Nat} (asks : body.Asks key place) : (Term.gathered false count types body).Asks key (count + place) := by
  induction count generalizing types with
  | zero => rwa [Nat.zero_add]
  | succ count ih => rw [gathered_next, Nat.add_right_comm]; exact ih
theorem applied_spans {f : Term} (none_ : f.spans = 0) : ∀ {arguments : List Term}, (f.applied arguments).spans = 0 := fun {arguments} => by
  induction arguments generalizing f with
  | nil => exact none_
  | cons one rest ih => exact ih (f := .apply f one) rfl

/-! ### A case as it is written, over variables for the block's types -/

/-- The same term where other terms stand for constants. -/
def Term.exchanged (for_ : Int → Option Term) : Term → Term
  | .constant id levels => (for_ id).getD (.constant id levels)
  | .apply a b => .apply (a.exchanged for_) (b.exchanged for_)
  | .lambda a b => .lambda (a.exchanged for_) (b.exchanged for_)
  | .pi a b => .pi (a.exchanged for_) (b.exchanged for_)
  | .letIn a b c => .letIn (a.exchanged for_) (b.exchanged for_) (c.exchanged for_)
  | .projection owner field of => .projection owner field (of.exchanged for_)
  | term => term
variable {for_ : Int → Option Term}
theorem exchanged_applied {f : Term} : ∀ {arguments : List Term}, (f.applied arguments).exchanged for_ = (f.exchanged for_).applied (arguments.map (·.exchanged for_)) := fun {arguments} => by
  induction arguments generalizing f with
  | nil => rfl
  | cons one rest ih => exact ih (f := .apply f one)
theorem exchanged_gathered {types : Nat → Term} {body : Term} {count : Nat} : (Term.gathered false count types body).exchanged for_ = .gathered false count (fun place => (types place).exchanged for_) (body.exchanged for_) := by
  induction count generalizing types with
  | zero => rfl
  | succ count ih => rw [gathered_next, gathered_next, Term.exchanged, ih]
/-- Fewer of the block's values stand before one of them than there are. -/
theorem Shape.before_holds {shape : Shape} {place : Nat} (own : shape.turns[place]?.map Option.isSome = some true) : shape.before true place < shape.holds := by
  have low : place < shape.turns.length := by
    rcases Nat.lt_or_ge place shape.turns.length with low | high
    · exact low
    · rw [List.getElem?_eq_none high] at own; cases own
  exact List.length_filter_lt_length_iff_exists.mpr ⟨place, List.mem_filter.mpr ⟨List.mem_range.mpr low, by rw [own]; rfl⟩, by simp⟩
namespace Pattern
variable {pattern : Pattern} {block : WrittenBlock}
/-- For each of the types what is given at its place. -/
def standing (pattern : Pattern) (values : List Term) (id : Int) : Option Term := (pattern.types.idxOf? id).bind fun place => values[place]?
/-- The types as they are written before they are declared: each header, and each case over the types of the block, which is what it is declared as once these are the constants. -/
structure Writes (pattern : Pattern) (block : WrittenBlock) : Prop where
  parameters : block.parameters = pattern.params
  long : block.types.length = pattern.kinds.length
  each : ∀ (place : Nat) kin, pattern.kinds[place]? = some kin → ∃ type, block.types[place]? = some type ∧ type.type = pattern.header kin ∧ type.cases.length = kin.cases.length ∧
    ∀ (at_ : Nat) shape, kin.cases[at_]? = some shape → ∃ case, type.cases[at_]? = some case ∧ ∀ values : List Term, values.length = pattern.kinds.length → block.given case values = (pattern.case_type place shape).exchanged (pattern.standing values)
/-- The same term where variables bound outside it stand for the block's types, the last of so many the nearest. -/
def _root_.Language.Kernel.Term.unnamed (types : List Int) (count : Nat) : Nat → Term → Term
  | depth, .constant id levels => ((types.idxOf? id).map fun place => .bound (depth + (count - 1 - place))).getD (.constant id levels)
  | depth, .apply a b => .apply (a.unnamed types count depth) (b.unnamed types count depth)
  | depth, .lambda a b => .lambda (a.unnamed types count depth) (b.unnamed types count (depth + 1))
  | depth, .pi a b => .pi (a.unnamed types count depth) (b.unnamed types count (depth + 1))
  | depth, .letIn a b c => .letIn (a.unnamed types count depth) (b.unnamed types count depth) (c.unnamed types count (depth + 1))
  | depth, .projection owner field of => .projection owner field (of.unnamed types count depth)
  | _, term => term
theorem unnamed_given {values : List Term} (long : values.length = pattern.kinds.length) : ∀ {t : Term} {depth : Nat}, t.loose ≤ depth → (t.unnamed pattern.types pattern.kinds.length depth).placed values depth = t.exchanged (pattern.standing values) := by
  intro t
  induction t with
  | constant id levels =>
    intro depth _
    simp only [Term.unnamed, Term.exchanged, standing]
    cases is : pattern.types.idxOf? id with
    | none => rfl
    | some place =>
      have low : place < pattern.kinds.length := by have := (List.idxOf?_eq_some_iff.mp is).1; simpa [types] using this
      simp only [Option.map_some, Option.getD_some, Option.bind_some, Term.placed]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), show values.length - 1 - (depth + (pattern.kinds.length - 1 - place) - depth) = place by omega, List.getElem?_eq_getElem (long ▸ low)]; rfl
  | bound index => intro depth low; simp only [Term.loose] at low; simp only [Term.unnamed, Term.placed, Term.exchanged]; exact ite_eq_left (by omega)
  | apply _ _ ih jh => intro depth low; simp only [Term.loose] at low; simp only [Term.unnamed, Term.placed, Term.exchanged]; rw [ih (by omega), jh (by omega)]
  | lambda _ _ ih jh | pi _ _ ih jh => intro depth low; simp only [Term.loose] at low; simp only [Term.unnamed, Term.placed, Term.exchanged]; rw [ih (by omega), jh (by omega)]
  | letIn _ _ _ ih jh kh => intro depth low; simp only [Term.loose] at low; simp only [Term.unnamed, Term.placed, Term.exchanged]; rw [ih (by omega), jh (by omega), kh (by omega)]
  | projection _ _ _ ih => intro depth low; simp only [Term.unnamed, Term.placed, Term.exchanged]; rw [ih low]
  | _ => intro _ _; rfl
theorem under_gathered {types : Nat → Term} {body : Term} {count : Nat} : (Term.gathered false count types body).under count = body := by
  induction count generalizing types with
  | zero => cases body <;> rfl
  | succ count ih => rw [gathered_next, Term.under]; exact ih
/-- The types as they are written. -/
def written (pattern : Pattern) : WrittenBlock := ⟨pattern.params, pattern.kinds.mapIdx fun place kin => ⟨pattern.header kin, kin.cases.map fun shape => .gathered false pattern.kinds.length (fun place => pattern.header (pattern.kin place)) ((pattern.case_type place shape).unnamed pattern.types pattern.kinds.length 0)⟩⟩
theorem written_writes (closed : ∀ (place : Nat) kin, pattern.kinds[place]? = some kin → ∀ shape ∈ kin.cases, (pattern.case_type place shape).loose = 0) : pattern.Writes pattern.written where
  parameters := rfl
  long := List.length_mapIdx
  each := fun place kin there => ⟨_, by rw [written, List.getElem?_mapIdx, there]; rfl, rfl, List.length_map _, fun at_ shape is => ⟨_, by rw [List.getElem?_map, is]; rfl, fun values long => by
    rw [WrittenBlock.given, show pattern.written.types.length = pattern.kinds.length from List.length_mapIdx, under_gathered]
    exact unnamed_given long (Nat.le_of_eq (closed place kin there shape (List.mem_of_getElem? is)))⟩⟩
/-- Each type stands at its place among the ids. -/
theorem type_place (distinct : pattern.types.Nodup) {place : Nat} (low : place < pattern.kinds.length) : pattern.types.idxOf? (pattern.kin place).type = some place := by
  have there : pattern.types[place]? = some (pattern.kin place).type := by rw [types, List.getElem?_map, List.getElem?_eq_getElem low, kin_is low]; rfl
  obtain ⟨low_, at_⟩ := List.getElem?_eq_some_iff.mp there
  rw [List.idxOf?_eq_some_iff]
  exact ⟨low_, by simp [at_], fun before less => by
    have := (List.nodup_iff_pairwise_ne.mp distinct |> List.pairwise_iff_getElem.mp) before place (by omega) low_ less
    rw [at_] at this; simpa using this⟩
/-- A type of the block at whatever it is given is the variable for it so given. -/
theorem at_type_head (distinct : pattern.types.Nodup) {keys : List Int} (long : keys.length = pattern.kinds.length) {place depth : Nat} {indices : List Term} (low : place < pattern.kinds.length) : ∃ key, keys[place]? = some key ∧ (pattern.at_type place depth indices).exchanged (pattern.standing (keys.map .free)) = (Term.free key).applied ((binders pattern.params depth ++ indices).map (·.exchanged (pattern.standing (keys.map .free)))) := by
  refine ⟨keys[place]'(long ▸ low), List.getElem?_eq_getElem _, ?_⟩
  rw [at_type, exchanged_applied, word, Term.exchanged, standing, type_place distinct low, Option.bind_some, List.getElem?_map, List.getElem?_eq_getElem (long ▸ low)]; rfl
theorem header_spans {kin : Kin} : (pattern.header kin).spans = pattern.params + kin.indices := by rw [header, gathered_spans, gathered_spans]; simp [Term.spans]
theorem header_ends {kin : Kin} : (pattern.header kin).Ends pattern.level := gathered_ends (gathered_ends rfl)
theorem case_spans (distinct : pattern.types.Nodup) {keys : List Int} (long : keys.length = pattern.kinds.length) {place : Nat} (low : place < pattern.kinds.length) {shape : Shape} : ((pattern.case_type place shape).exchanged (pattern.standing (keys.map .free))).spans = pattern.params + shape.size := by
  obtain ⟨_, _, is⟩ := at_type_head distinct long low (depth := shape.size) (indices := targets (pattern.kin place).indices shape shape.size 0)
  rw [case_type, exchanged_gathered, exchanged_gathered, gathered_spans, gathered_spans, is, applied_spans rfl]; omega
/-- A value of a type of the block that a case holds is of a type that ends in the variable for that type. -/
theorem case_asks (distinct : pattern.types.Nodup) {keys : List Int} (long : keys.length = pattern.kinds.length) {place at_ : Nat} {shape : Shape} (own : shape.turns[at_]?.map Option.isSome = some true) (among : shape.kin (shape.before true at_) < pattern.kinds.length) :
    ∃ key, keys[shape.kin (shape.before true at_)]? = some key ∧ ((pattern.case_type place shape).exchanged (pattern.standing (keys.map .free))).Asks key (pattern.params + at_) := by
  obtain ⟨key, there, is⟩ := at_type_head distinct long among (depth := at_ + 0 + shape.arms (shape.before true at_)) (indices := pattern.aims shape (shape.before true at_) at_ 0)
  have low : at_ < shape.size := by
    rcases Nat.lt_or_ge at_ shape.turns.length with low | high
    · exact low
    · rw [List.getElem?_eq_none high] at own; cases own
  refine ⟨key, there, ?_⟩
  rw [case_type, exchanged_gathered, exchanged_gathered]
  refine gathered_asks_in (gathered_asks low ?_)
  rw [lies, ite_eq_left own, held, exchanged_gathered, is]
  exact gathered_reaches (.of_head (Term.head_applied _ _))
end Pattern
/-- What the rules find of such a block: its level is the one all its headers end in, each type has as many indices as it is stated with, and each of its cases holds as many values and is found to hold one of the block's own types wherever it does. -/
theorem LicensedBlock.pattern_found {pattern : Pattern} {block : WrittenBlock} (zeroed : world.Zeroed) (followed : world.Followed) (writes : pattern.Writes block) (distinct : pattern.types.Nodup)
    (own : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ own, own < shape.holds → shape.kin own < pattern.kinds.length) (licensed : LicensedBlock world block frame found taken) :
    ∀ (place : Nat) kin, pattern.kinds[place]? = some kin → pattern.level.Same frame.level ∧ frame.indices[place]? = some kin.indices ∧ ∃ cases, found[place]? = some cases ∧ cases.length = kin.cases.length ∧
      ∀ (at_ : Nat) shape facts, kin.cases[at_]? = some shape → cases[at_]? = some facts → facts.fields = shape.size ∧ ∀ field : Nat, shape.turns[field]?.map Option.isSome = some true → field + 1 ∈ facts.recursive := by
  obtain ⟨hypotheses, entered, _, _, _, long, known, _, _, parameters, count, _, each⟩ := licensed.right
  have keys_long : frame.types.length = pattern.kinds.length := long.trans writes.long
  have params : frame.parameters.length = pattern.params := by rw [parameters, List.length_map, count, writes.parameters]
  intro place kin there
  obtain ⟨low, _⟩ := List.getElem?_eq_some_iff.mp there
  obtain ⟨type, type_is, header_is, cases_long, written⟩ := writes.each place kin there
  obtain ⟨⟨indices, indices_is, header⟩, cases, found_, all, cased⟩ := each place type type_is
  have among_ : kin ∈ pattern.kinds := List.mem_of_getElem? there
  have indices_ : indices = kin.indices := by have := header.counts.1; rw [header_is, Pattern.header_spans, params] at this; omega
  refine ⟨?_, indices_ ▸ indices_is, cases, found_, all.trans cases_long, fun at_ shape facts shape_is facts_is => ?_⟩
  · obtain ⟨_, _, rest, _, takes, opens, _, becomes, same⟩ := header.ends
    have ends := opens.ends_level (takes.ends_level (header_is ▸ Pattern.header_ends))
    have still := becomes.ends_still zeroed ends
    rw [← still] at ends
    rw [← show _ = pattern.level from ends]; exact same
  · obtain ⟨case, case_is, given_⟩ := written at_ shape shape_is
    have case := cased at_ case facts case_is facts_is
    rw [given_ _ ((List.length_map _).trans keys_long)] at case
    have fields : facts.fields = shape.size := by have := case.counts.1; rw [Pattern.case_spans distinct keys_long low, params] at this; omega
    refine ⟨fields, fun field own_ => ?_⟩
    have inside : field < shape.size := by
      rcases Nat.lt_or_ge field shape.turns.length with low | high
      · exact low
      · rw [List.getElem?_eq_none high] at own_; cases own_
    have holds : shape.before true field < shape.holds := Shape.before_holds own_
    obtain ⟨key, key_is, asks⟩ := Pattern.case_asks (place := place) distinct keys_long own_ (own kin among_ shape (List.mem_of_getElem? shape_is) _ holds)
    obtain ⟨after, opened, rest, _, _, takes, opens, _, count_, _, _, fields_⟩ := case.ends
    rw [← params] at asks
    have low_ : field < opened.length := by omega
    have one := opens.asks (takes.asks asks) (List.getElem?_eq_getElem low_)
    obtain ⟨_, _, _, positive, _⟩ := fields_ field _ _ (List.getElem?_eq_getElem low_)
    obtain ⟨other, other_is, header_, _⟩ := writes.each _ _ (List.getElem?_eq_getElem (own kin among_ shape (List.mem_of_getElem? shape_is) _ holds))
    exact of_decide_eq_true (positive.reaching zeroed followed (List.mem_of_getElem? key_is) (known _ key _ key_is other_is) (header_ ▸ Pattern.header_ends) one)
/-- One type whose block is found to have this one case has that one case, and is the only one. -/
theorem LicensedBlock.one_found {pattern : Pattern} {block : WrittenBlock} {cases : List CaseFound} (writes : pattern.Writes block) (licensed : LicensedBlock world block frame found taken) (is : found = [cases]) : ∃ kin, pattern.kinds = [kin] := by
  obtain ⟨_, _, _, _, some_, _, _, _, _, _, _, _, each⟩ := licensed.right
  refine List.length_eq_one_iff.mp ?_
  rw [← writes.long]
  rcases Nat.lt_or_ge 1 block.types.length with more | few
  · obtain ⟨_, _, there, _⟩ := each 1 _ (List.getElem?_eq_getElem more)
    subst is; cases there
  · have := (List.getElem?_eq_some_iff.mp some_).1; omega
/-- So the rules let a block be taken apart no further than `Pattern.Right` asks, but that a type of one case may go into every level where each of its fields is a proof or an index, whatever else it holds. -/
theorem LicensedBlock.pattern_far {pattern : Pattern} {block : WrittenBlock} (zeroed : world.Zeroed) (followed : world.Followed) (writes : pattern.Writes block) (distinct : pattern.types.Nodup)
    (own : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ own, own < shape.holds → shape.kin own < pattern.kinds.length) (licensed : LicensedBlock world block frame found taken) (far : taken = ⟨pattern.anywhere, pattern.plain, pattern.k⟩) :
    (pattern.k = true → pattern.Bare) ∧ (pattern.plain = true → ∃ kin shape, pattern.Lone kin shape) ∧
      (pattern.anywhere = true → (∀ given, pattern.level.value given ≠ 0) ∨ (∃ kin, pattern.kinds = [kin] ∧ kin.cases = []) ∨ ∃ kin shape facts, pattern.kinds = [kin] ∧ kin.cases = [shape] ∧ found = [[facts]] ∧ facts.determined = true) := by
  subst far
  have each := licensed.pattern_found zeroed followed writes distinct own
  have one {cases : List CaseFound} (is : found = [cases]) : ∃ kin, pattern.kinds = [kin] ∧ pattern.level.Same frame.level ∧ frame.indices[0]? = some kin.indices ∧ cases.length = kin.cases.length ∧
      ∀ (at_ : Nat) shape facts, kin.cases[at_]? = some shape → cases[at_]? = some facts → facts.fields = shape.size ∧ ∀ field : Nat, shape.turns[field]?.map Option.isSome = some true → field + 1 ∈ facts.recursive := by
    obtain ⟨kin, alone⟩ := licensed.one_found writes is
    obtain ⟨level, indices, _, there, rest⟩ := each 0 kin (by rw [alone]; rfl)
    subst is; cases there
    exact ⟨kin, alone, level, indices, rest⟩
  have case {facts : CaseFound} (is : found = [[facts]]) : ∃ kin shape, pattern.kinds = [kin] ∧ kin.cases = [shape] ∧ pattern.level.Same frame.level ∧ frame.indices[0]? = some kin.indices ∧ facts.fields = shape.size ∧ ∀ field : Nat, shape.turns[field]?.map Option.isSome = some true → field + 1 ∈ facts.recursive := by
    obtain ⟨kin, alone, level, indices, long, rest⟩ := one is
    obtain ⟨shape, cases_⟩ := List.length_eq_one_iff.mp long.symm
    exact ⟨kin, shape, alone, cases_, level, indices, rest 0 shape facts (by rw [cases_]; rfl) rfl⟩
  refine ⟨fun is => ?_, fun is => ?_, fun is => ?_⟩
  · obtain ⟨facts, found_, zero, none_⟩ := licensed.k is
    obtain ⟨kin, shape, alone, cases_, level, _, size, _⟩ := case found_
    exact ⟨fun given => (level given).trans (zero given), kin, shape, alone, cases_, size.symm.trans none_⟩
  · obtain ⟨facts, found_, bare, none_⟩ := licensed.plain is
    obtain ⟨kin, shape, alone, cases_, _, indices, _, holds⟩ := case found_
    rw [bare] at indices
    refine ⟨kin, shape, alone, (Option.some.inj indices).symm, cases_, List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun field _ own_ => ?_)⟩
    have := holds field (by simpa using own_)
    rw [none_] at this; cases this
  · rcases licensed.anywhere is with never | none_ | ⟨facts, found_, determined⟩
    · refine .inl fun given => ?_
      obtain ⟨_, _, first, _, some_, _⟩ := licensed.right
      have low : 0 < pattern.kinds.length := writes.long ▸ (List.getElem?_eq_some_iff.mp some_).1
      rw [(each 0 _ (List.getElem?_eq_getElem low)).1 given]; exact never given
    · obtain ⟨kin, alone, _, _, long, _⟩ := one none_
      exact .inr (.inl ⟨kin, alone, List.length_eq_zero_iff.mp long.symm⟩)
    · obtain ⟨kin, shape, alone, cases_, _⟩ := case found_
      exact .inr (.inr ⟨kin, shape, facts, alone, cases_, found_, determined⟩)
#print axioms LicensedBlock.pattern_far
#print axioms Pattern.written_writes
end Language.Kernel
