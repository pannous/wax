/- The making that a block's recursors come of is for the types as they are written: with no type added for a container, its types and cases are the constants the block is declared under, and each hypothesis is gone into with variables used for nothing else. What the rules leave open is asked, and that they leave it open is shown.
   This is said of `Making` itself, so it is checked beside the kernel's rules: test/wax/test_checker_proof.sh. -/
import history
import licensed_recursors
namespace Language.Kernel
variable {world : World} {h : Hypotheses} {id : Int} {levels : List Level}

/-! ### A type of a block computes to nothing but itself -/

/-- The constant is a type of a block and nothing the counts are computed by. -/
structure World.Inert (world : World) (id : Int) : Prop where
  known : ∃ names type level, world.declared id = some ⟨names, type, .postulate⟩ ∧ type.Ends level
  shortcut : ∀ kind, ¬ world.shortcut id kind
  counts : ∀ counting, world.counting = some counting → ∀ levels, counting.zero ≠ .constant id levels ∧ counting.successor ≠ .constant id levels
/-- Whatever it is given has a type that ends in a level. -/
theorem Typed.of_type (zeroed : world.Zeroed) (inert : world.Inert id) {one type : Term} (typed : Typed world h one type) (head : one.head = .constant id levels) : ∃ level, type.Ends level := by
  obtain ⟨names, _, level, known, ends⟩ := inert.known
  rw [← Term.taken_apart one, head] at typed
  exact ⟨level.given names levels, Typed.spent zeroed (fun type typed => by
    cases typed with
    | constant known' => cases known.symm.trans known'; exact ends.given
    | number is => cases is) typed⟩
theorem constant_countless {t : Term} (head : t.head = .constant id levels) : t.count = Option.none := by cases t <;> first | rfl | cases head
/-- What it is given stays given to it, as many as they are, each as it is or computed. -/
theorem Becomes.type_still (zeroed : world.Zeroed) (followed : world.Followed) (inert : world.Inert id) {one other : Term} : Becomes world h one other → one.head = .constant id levels → other.head = .constant id levels ∧ other.arguments.length = one.arguments.length
  | .here _, same => ⟨same, rfl⟩
  | .past _ is rest, same => by
    obtain ⟨head, count⟩ := is.type_still zeroed followed inert same
    obtain ⟨head', count'⟩ := rest.type_still zeroed followed inert head
    exact ⟨head', count'.trans count⟩
  | .apply is _, same => by
    obtain ⟨head, count⟩ := is.type_still zeroed followed inert same
    exact ⟨head, by simp only [Term.arguments, List.length_append, count, List.length_singleton]⟩
  | .delta known _, same => by obtain ⟨_, _, _, known', _⟩ := inert.known; cases same; cases known.symm.trans known'
  | .iota known _ _ _ _, same | .lifted known _ _ _, same | .induced known _ _ _, same => by
    obtain ⟨_, _, _, known', _⟩ := inert.known
    rw [Term.head_applied] at same; cases same; cases known.symm.trans known'
  | .joined known, same | .compared known _, same => by obtain ⟨_, _, _, known', _⟩ := inert.known; cases same; cases known.symm.trans known'
  | .shortcut known _ _ _ _, same => by cases same; exact absurd known (inert.shortcut _)
  | .none _ is, same | .next _ is _, same => absurd (constant_countless same) (by rw [is]; exact nofun)
  | .expanded _ _ typed is _ _ _, same | .only _ _ _ typed is _ _ _, same => by
    obtain ⟨_, ends⟩ := typed.of_type zeroed inert same
    exact absurd ((is.ends_still zeroed ends) ▸ ends) (applied_no_ends _root_.id)
  | .first known _, same => by obtain ⟨_, is⟩ := zeroed _ known; rw [is] at same; exact absurd (is.trans same) ((inert.counts _ known _).1)
  | .successor known _ _, same => by obtain ⟨_, is⟩ := followed _ known; rw [is] at same; exact absurd (is.trans same) ((inert.counts _ known _).2)
theorem placed_constant {values : List Term} {depth : Nat} : ∀ {t : Term}, t.head = .constant id levels → (t.placed values depth).head = .constant id levels := by
  intro t
  induction t with
  | apply _ _ ih _ => exact fun is => ih is
  | constant => exact fun is => is
  | _ => exact nofun
/-- What a function type to such a type is gone into for is what it is written to take, and what is left is the type at what it is written to be given, or at what that computes to. -/
theorem Uncovers.written (zeroed : world.Zeroed) (followed : world.Followed) (inert : world.Inert id) {term rest : Term} {entered : List (Int × Term)} (uncovers : Uncovers world h term entered rest) : ∀ {count : Nat} {types : Nat → Term} {body : Term}, term = .gathered false count types body → body.head = .constant id levels → (∀ domain body, rest ≠ .pi domain body) →
    ∃ last, Opens h term entered last ∧ last.head = .constant id levels ∧ rest.head = .constant id levels ∧ rest.arguments.length = last.arguments.length := by
  induction uncovers with
  | rest is =>
    intro count types body whole head never
    cases count with
    | zero =>
      subst whole
      obtain ⟨head', count⟩ := is.type_still zeroed followed inert head
      exact ⟨_, .rest, head, head', count⟩
    | succ count => rw [gathered_next] at whole; exact absurd (is.pi_still zeroed whole) (never _ _)
  | binder is known fresh _ ih =>
    intro count types body whole head never
    cases count with
    | zero => subst whole; cases (is.type_still zeroed followed inert head).1
    | succ count =>
      rw [gathered_next] at whole
      have same := is.pi_still zeroed whole
      injection same with first second
      subst first second
      obtain ⟨last, opens, rest_⟩ := ih gathered_read (placed_constant head) never
      exact ⟨last, whole ▸ .binder known fresh opens, rest_⟩

/-! ### A term without a container is what it is made plain into -/

theorem Unnests.nothing {nesting : Nesting} (none_ : nesting.added = []) {term made : Term} (unnests : Unnests nesting h term made) : term.loose = 0 → made = term := by
  induction unnests with
  | same => exact fun _ => rfl
  | container _ among => rw [none_] at among; cases among
  | apply _ _ ih jh => intro whole; simp only [Term.loose, Nat.max_eq_zero_iff] at whole; rw [ih whole.1, jh whole.2]
  | projection _ _ _ ih => exact fun whole => by rw [ih whole]
  | lambda key _ _ _ apart _ ih jh | pi key _ _ _ apart _ ih jh => intro whole; simp only [Term.loose, Nat.max_eq_zero_iff] at whole; rw [ih whole.1, jh (read_closed (by omega)), read_enclosed apart (by omega)]
  | letIn key _ _ _ _ apart _ ih jh kh => intro whole; simp only [Term.loose, Nat.max_eq_zero_iff] at whole; rw [ih whole.1.1, jh whole.1.2, kh (read_closed (by omega)), read_enclosed apart (by omega)]
/-- What names none of the first variables is the same without them. -/
theorem standing_last {front last : List Int} : ∀ {t : Term} {depth : Nat}, t.loose ≤ depth + last.length → t.standing (front ++ last) depth = t.standing last depth := by
  intro t
  induction t with
  | bound index =>
    intro depth low
    simp only [Term.loose] at low
    simp only [Term.standing, Term.placed, List.length_map, List.length_append]
    split
    · rfl
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), List.getElem?_map, List.getElem?_map, List.getElem?_append_right (by omega), show front.length + last.length - 1 - (index - depth) - front.length = last.length - 1 - (index - depth) by omega]
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh =>
    intro depth low
    simp only [Term.loose] at low
    simp only [Term.standing, Term.placed] at ih jh ⊢
    rw [ih (by omega), jh (by omega)]
  | letIn _ _ _ ih jh kh =>
    intro depth low
    simp only [Term.loose] at low
    simp only [Term.standing, Term.placed] at ih jh kh ⊢
    rw [ih (by omega), jh (by omega), kh (by omega)]
  | projection _ _ _ ih => intro depth low; exact congrArg (Term.projection _ _) (ih low)
  | _ => intros; rfl
namespace Pattern
variable {pattern : Pattern} {written : WrittenBlock}

/-! ### The block as it is written, with no container in it -/

theorem unnamed_none {types : List Int} {count : Nat} : ∀ {t : Term} {depth : Nat}, (∀ id, t.uses id → id ∉ types) → t.unnamed types count depth = t := by
  intro t
  induction t with
  | constant id => intro _ none_; rw [Term.unnamed, show types.idxOf? id = none from List.idxOf?_eq_none_iff.mpr (none_ id rfl)]; rfl
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro _ none_; simp only [Term.unnamed]; rw [ih fun id is => none_ id (.inl is), jh fun id is => none_ id (.inr is)]
  | letIn _ _ _ ih jh kh => intro _ none_; simp only [Term.unnamed]; rw [ih fun id is => none_ id (.inl is), jh fun id is => none_ id (.inr (.inl is)), kh fun id is => none_ id (.inr (.inr is))]
  | projection _ _ _ ih => intro _ none_; simp only [Term.unnamed]; rw [ih fun id is => none_ id (.inr is)]
  | _ => intros; rfl
theorem unnamed_gathered {types : List Int} {count : Nat} {body : Term} : ∀ {many : Nat} {each : Nat → Term} {depth : Nat}, (Term.gathered false many each body).unnamed types count depth = .gathered false many (fun place => (each place).unnamed types count (depth + place)) (body.unnamed types count (depth + many)) := by
  intro many
  induction many with
  | zero => intros; rfl
  | succ many ih =>
    intro each depth
    rw [gathered_next, gathered_next, Term.unnamed, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1, Nat.add_zero]
theorem unnamed_shut {types : List Int} : ∀ {t : Term} {depth : Nat}, t.frees = [] → t.loose ≤ depth → (t.unnamed types types.length depth).frees = [] ∧ (t.unnamed types types.length depth).loose ≤ depth + types.length := by
  intro t
  induction t with
  | constant id =>
    intro depth _ _
    simp only [Term.unnamed]
    cases is : types.idxOf? id with
    | none => exact ⟨rfl, Nat.zero_le _⟩
    | some place => have := (List.idxOf?_eq_some_iff.mp is).1; exact ⟨rfl, by simp only [Option.map_some, Option.getD_some, Term.loose]; omega⟩
  | bound => intro depth _ low; exact ⟨rfl, Nat.le_trans low (Nat.le_add_right _ _)⟩
  | free => intro _ bare; cases bare
  | apply _ _ ih jh =>
    intro depth bare low
    simp only [Term.frees, List.append_eq_nil_iff, Term.loose] at bare low
    have one := ih (depth := depth) bare.1 (by omega); have other := jh (depth := depth) bare.2 (by omega)
    exact ⟨List.append_eq_nil_iff.mpr ⟨one.1, other.1⟩, Nat.max_le.mpr ⟨one.2, other.2⟩⟩
  | lambda _ _ ih jh | pi _ _ ih jh =>
    intro depth bare low
    simp only [Term.frees, List.append_eq_nil_iff, Term.loose] at bare low
    have one := ih (depth := depth) bare.1 (by omega); have other := jh (depth := depth + 1) bare.2 (by omega)
    exact ⟨List.append_eq_nil_iff.mpr ⟨one.1, other.1⟩, by have := one.2; have := other.2; simp only [Term.unnamed, Term.loose]; omega⟩
  | letIn _ _ _ ih jh kh =>
    intro depth bare low
    simp only [Term.frees, List.append_eq_nil_iff, Term.loose] at bare low
    have one := ih (depth := depth) bare.1.1 (by omega); have other := jh (depth := depth) bare.1.2 (by omega); have last := kh (depth := depth + 1) bare.2 (by omega)
    exact ⟨List.append_eq_nil_iff.mpr ⟨List.append_eq_nil_iff.mpr ⟨one.1, other.1⟩, last.1⟩, by have := one.2; have := other.2; have := last.2; simp only [Term.unnamed, Term.loose]; omega⟩
  | projection _ _ _ ih => intro depth bare low; exact ih bare low
  | _ => intros; exact ⟨rfl, Nat.zero_le _⟩
theorem types_long : pattern.types.length = pattern.kinds.length := List.length_map _
/-- A header and a case's type name nothing outside them. -/
theorem header_shut (said : pattern.Says) {kin : Kin} (among : kin ∈ pattern.kinds) : (pattern.header kin).frees = [] ∧ (pattern.header kin).loose = 0 := by
  have each := said.indices kin among
  refine ⟨gathered_frees (fun at_ low => (said.params at_ low).2.1) (gathered_frees (fun at_ low => (each at_ low).2.1) rfl), Nat.le_zero.mp (gathered_loose (fun at_ low => by rw [Nat.zero_add]; exact (said.params at_ low).1) (gathered_loose (fun at_ low => ?_) (Nat.zero_le _)))⟩
  have := (each at_ low).1; omega
theorem made_type_shut (said : pattern.Says) {place : Nat} {kin : Kin} {shape : Shape} (there : pattern.kinds[place]? = some kin) (inside : shape ∈ kin.cases) : (Term.gathered false shape.size (pattern.lies shape 0) (pattern.at_type place shape.size (targets (pattern.kin place).indices shape shape.size 0))).frees = [] ∧
    (Term.gathered false shape.size (pattern.lies shape 0) (pattern.at_type place shape.size (targets (pattern.kin place).indices shape shape.size 0))).loose ≤ pattern.params := by
  have among := List.mem_of_getElem? there
  have kin_ : pattern.kin place = kin := (kin_is (List.getElem?_eq_some_iff.mp there).1).trans (List.getElem?_eq_some_iff.mp there).2
  have lies_ := fun at_ (low : at_ < shape.size) => lies_shut said among inside (gap := 0) low
  have last := at_shut (pattern := pattern) (place := place) (depth := shape.size) (outer := pattern.params + shape.size) (indices := targets (pattern.kin place).indices shape shape.size 0) (by omega) fun one among => by
    obtain ⟨i, less, rfl⟩ := List.mem_map.mp among
    have there := said.targets kin (List.mem_of_getElem? there) shape inside i (kin_ ▸ List.mem_range.mp less)
    have := Shape.seen_shut (shape := shape) (inner := 0) (place := shape.size) (depth := shape.size) (gap := 0) (params := pattern.params) (term := shape.target i) ⟨there.2.1, by rw [Shape.before_end]; exact Nat.le_trans there.1 (Nat.le_of_eq (Nat.zero_add _).symm)⟩ fun is => Nat.lt_of_lt_of_le is (Nat.le_trans Shape.before_low (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)))
    exact ⟨this.1, Nat.le_trans this.2 (by omega)⟩
  exact ⟨gathered_frees (fun at_ low => (lies_ at_ low).1) last.1, gathered_loose (fun at_ low => by have := (lies_ at_ low).2; omega) last.2⟩
theorem case_shut (said : pattern.Says) {place : Nat} {kin : Kin} {shape : Shape} (there : pattern.kinds[place]? = some kin) (inside : shape ∈ kin.cases) : (pattern.case_type place shape).frees = [] ∧ (pattern.case_type place shape).loose = 0 :=
  have made := made_type_shut said there inside
  ⟨gathered_frees (fun at_ low => (said.params at_ low).2.1) made.1, Nat.le_zero.mp (gathered_loose (fun at_ low => by rw [Nat.zero_add]; exact (said.params at_ low).1) (by rw [Nat.zero_add]; exact made.2))⟩
/-- A case made plain with no type added is as it is written, whether its parameters are gone into or not. -/
theorem restated_is {nesting : Nesting} (none_ : nesting.added = []) (said : pattern.Says) (names : pattern.Names fun id => id ∉ pattern.types) {place : Nat} {kin : Kin} {shape : Shape} (there : pattern.kinds[place]? = some kin) (inside : shape ∈ kin.cases)
    (long : nesting.types.length = pattern.kinds.length) (count : nesting.parameters.length = pattern.params) (apart : (nesting.types ++ nesting.parameters.map (·.1)).Nodup) (row : ∀ (at_ : Nat) one, nesting.parameters[at_]? = some one → one.2 = (pattern.param at_).standing ((nesting.parameters.map (·.1)).take at_))
    {made : Term} (restated : Restated nesting h (((pattern.case_type place shape).unnamed pattern.types pattern.kinds.length 0).standing nesting.types) made) : made = ((pattern.case_type place shape).unnamed pattern.types pattern.kinds.length 0).standing nesting.types := by
  rcases restated with is | ⟨inner, unnests, is, _⟩
  · exact is
  have shut := made_type_shut said there inside
  generalize whole : Term.gathered false shape.size (pattern.lies shape 0) (pattern.at_type place shape.size (targets (pattern.kin place).indices shape shape.size 0)) = body at shut
  have apart_ : (pattern.case_type place shape).unnamed pattern.types pattern.kinds.length 0 = .gathered false pattern.params pattern.param (body.unnamed pattern.types pattern.kinds.length pattern.params) := by
    rw [case_type, unnamed_gathered, whole, Nat.zero_add]
    exact gathered_same rfl fun at_ low => unnamed_none (names.params at_ low)
  have inner_ := unnamed_shut (types := pattern.types) (depth := pattern.params) shut.1 shut.2
  rw [types_long] at inner_
  generalize body.unnamed pattern.types pattern.kinds.length pattern.params = rest at apart_ inner_
  rw [apart_] at unnests ⊢
  have opened : ((((Term.gathered false pattern.params pattern.param rest).standing nesting.types).under nesting.parameters.length).placed (nesting.parameters.map fun one => .free one.1) 0) = rest.standing (nesting.types ++ nesting.parameters.map (·.1)) := by
    have both := standing_both (t := rest) (one := nesting.types) (other := nesting.parameters.map (·.1)) (depth := 0)
    rw [List.length_map, count, Nat.zero_add] at both
    rw [count, Term.standing, gathered_placed, under_gathered, Nat.zero_add, ← both]
    simp only [Term.standing, List.map_map]; rfl
  have closed : (rest.standing (nesting.types ++ nesting.parameters.map (·.1))).loose = 0 := Nat.le_zero.mp (Term.placed_loose (fun _ among => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; rfl) (by rw [List.length_map, List.length_append, List.length_map, long, count]; omega))
  rw [opened] at unnests
  rw [is, unnests.nothing none_ closed]
  have := over_row (function := false) (entered := nesting.parameters) (front := nesting.types) (types := pattern.param) (body := rest) apart
    (fun at_ one is => by
      have low := (List.getElem?_eq_some_iff.mp is).1
      rw [row at_ one is]
      exact (standing_last (by have := (said.params at_ (count ▸ low)).1; simp only [List.length_take, List.length_map]; omega)).symm)
    (fun at_ low => by have := said.params at_ (count ▸ low); exact ⟨this.2.1, Nat.le_trans this.1 (Nat.le_add_left _ _)⟩) inner_.1 (by rw [long, count]; omega)
  rw [this, count]
/-- So the block that the rules check is written as the block is that was given. -/
theorem Writes.closing (writes : pattern.Writes written) (said : pattern.Says) (apart : pattern.Names fun id => id ∉ pattern.types) {names : List String} {types : List Term} {nesting : Nesting} {made plain : List WrittenType} {frame : Frame} {found : List (List CaseFound)} {taken : Taken}
    (inducted : Inducted world names written types nesting made plain frame found taken) (none_ : nesting.added = []) : pattern.Writes (nesting.closing written.parameters (made ++ plain)) := by
  obtain ⟨_, unwound⟩ := inducted.unwound
  have plain_ : plain = [] := List.length_eq_zero_iff.mp (by rw [unwound.stood.count, none_]; rfl)
  subst plain_
  have keys : nesting.keys = nesting.types := by rw [Nesting.keys, none_]; simp
  have over_long : (written.over nesting.types).types.length = pattern.kinds.length := by rw [← writes.long]; exact List.length_map _
  have long : nesting.types.length = pattern.kinds.length := unwound.stood.long.trans over_long
  have made_long : made.length = pattern.kinds.length := unwound.long.trans over_long
  obtain ⟨_, entered, _, _, _, _, _, _, distinct, parameters, count, _, _⟩ := inducted.licensed.right
  rw [inducted.framed.1, keys, ← parameters, inducted.framed.2] at distinct
  have count : nesting.parameters.length = pattern.params := by
    have := congrArg List.length parameters
    rw [inducted.framed.2, List.length_map, List.length_map, count] at this
    exact this.trans writes.parameters
  obtain ⟨first, _, first_is, opens⟩ := inducted.opened
  have at_first : 0 < pattern.kinds.length := by have := (List.getElem?_eq_some_iff.mp first_is).1; omega
  -- the types as they are read over the block's variables
  have over_at : ∀ (place : Nat) type, written.types[place]? = some type → (written.over nesting.types).types[place]? = some (type.turned (written.given · (nesting.types.map .free))) := fun place type is => by
    simp only [WrittenBlock.over, WrittenBlock.turned, List.getElem?_map, is, Option.map_some]
  have row : ∀ (at_ : Nat) one, nesting.parameters[at_]? = some one → one.2 = (pattern.param at_).standing ((nesting.parameters.map (·.1)).take at_) := fun at_ one is => by
    obtain ⟨type, type_is, header, _⟩ := writes.each 0 _ (List.getElem?_eq_getElem at_first)
    cases first_is.symm.trans (over_at 0 type type_is)
    exact (opens.standing (count := pattern.params) header at_ one (count ▸ (List.getElem?_eq_some_iff.mp is).1) is).2
  have headed : ∀ (place : Nat) kin, pattern.kinds[place]? = some kin → ∃ type type', written.types[place]? = some type ∧ made[place]? = some type' ∧ type'.type = pattern.header kin ∧ RestatedType nesting (typedBy types) (type.turned (written.given · (nesting.types.map .free))) type' := fun place kin there => by
    obtain ⟨type, type_is, header, _⟩ := writes.each place kin there
    have made_is := List.getElem?_eq_getElem (l := made) (by have := (List.getElem?_eq_some_iff.mp there).1; omega : place < _)
    have restated := unwound.restated place _ _ (over_at place type type_is) made_is
    exact ⟨type, _, type_is, made_is, restated.1.trans header, restated⟩
  let entered_ := (WrittenBlock.mk written.parameters (made ++ [])).entered nesting.keys
  have entered_long : entered_.length = pattern.kinds.length := by simp [entered_, WrittenBlock.entered, keys, long, made_long]
  have closing_is : ∀ (place : Nat) type, made[place]? = some type → (nesting.closing written.parameters (made ++ [])).types[place]? = some (type.turned (Term.over false entered_)) := fun place type is => by
    simp only [Nesting.closing, WrittenBlock.turned, List.getElem?_map, List.append_nil, is, Option.map_some, entered_]
  have closing_long : (nesting.closing written.parameters (made ++ [])).types.length = pattern.kinds.length := by simp [Nesting.closing, WrittenBlock.turned, made_long]
  refine ⟨writes.parameters, closing_long, fun place kin there => ?_⟩
  obtain ⟨type, type', type_is, made_is, header, _, count_, restated⟩ := headed place kin there
  obtain ⟨_, is, _, cases_long, each⟩ := writes.each place kin there
  cases type_is.symm.trans is
  refine ⟨_, closing_is place _ made_is, header, ?_, fun at_ shape shape_is => ?_⟩
  · simp only [WrittenType.turned, List.length_map] at count_ ⊢; exact count_.trans cases_long
  obtain ⟨case, case_is, given_⟩ := each at_ shape shape_is
  have inside := List.mem_of_getElem? shape_is
  have shut := case_shut said there inside
  have low : at_ < type'.cases.length := by rw [count_]; simp only [WrittenType.turned, List.length_map]; exact (List.getElem?_eq_some_iff.mp case_is).1
  have case_is' := List.getElem?_eq_getElem low
  have same : Restated nesting (typedBy types) (written.given case (nesting.types.map .free)) type'.cases[at_] := restated at_ _ _ (by simp only [WrittenType.turned, List.getElem?_map, case_is]; rfl) case_is'
  rw [given_ _ ((List.length_map _).trans long), ← unnamed_given ((List.length_map _).trans long) (Nat.le_of_eq shut.2)] at same
  have same := restated_is none_ said apart there inside long count distinct row same
  have open_ := unnamed_shut (types := pattern.types) (depth := 0) shut.1 (Nat.le_of_eq shut.2)
  rw [types_long, Nat.zero_add] at open_
  refine ⟨Term.over false entered_ type'.cases[at_], by simp only [WrittenType.turned, List.getElem?_map, case_is', Option.map_some], fun values many => ?_⟩
  have keys_ : entered_.map (·.1) = nesting.types := by rw [← keys]; exact WrittenBlock.entered_keys (by rw [keys, long, List.append_nil, made_long])
  have over_ := over_row (function := false) (entered := entered_) (front := []) (types := fun at_ => pattern.header (pattern.kin at_)) (body := (pattern.case_type place shape).unnamed pattern.types pattern.kinds.length 0) (by rw [List.nil_append, keys_]; exact (List.nodup_append.mp distinct).1)
    (fun at_ one is => by
      obtain ⟨low, rfl⟩ := List.getElem?_eq_some_iff.mp is
      have low_ : at_ < pattern.kinds.length := entered_long ▸ low
      obtain ⟨_, type', _, made_is, header, _⟩ := headed at_ _ (List.getElem?_eq_getElem low_)
      have : entered_[at_].2 = type'.type := by simp [entered_, WrittenBlock.entered, (List.getElem?_eq_some_iff.mp made_is).2]
      rw [this, header, kin_is low_]
      exact (Term.placed_none (Nat.le_of_eq (header_shut said (List.getElem_mem low_)).2)).symm)
    (fun at_ low => by
      have low_ : at_ < pattern.kinds.length := entered_long ▸ low
      rw [kin_is low_]
      have := header_shut said (List.getElem_mem low_)
      exact ⟨this.1, by rw [this.2]; exact Nat.zero_le _⟩)
    open_.1 (by rw [entered_long]; simpa using open_.2)
  rw [List.nil_append, keys_, entered_long] at over_
  rw [same, WrittenBlock.given, closing_long, over_]
  rw [show ∀ t : Term, t.standing [] = t from fun t => Term.placed_empty t 0, under_gathered]
  exact unnamed_given many (Nat.le_of_eq shut.2)

/-! ### The making is for these types -/

/-- The ids the types and their cases are declared under, each type's before those of its cases. -/
def listed (pattern : Pattern) : List Int := (pattern.kinds.map fun kin => kin.type :: kin.cases.map (·.id)).flatten
/-- A type and each case of it has the id at its place among those a block is let in under. -/
theorem Writes.ids_are (writes : pattern.Writes written) {place : Nat} {kin : Kin} (there : pattern.kinds[place]? = some kin) : pattern.listed.getD (written.first place) 0 = kin.type ∧
    ∀ (at_ : Nat) shape, kin.cases[at_]? = some shape → pattern.listed.getD (written.first place + (1 + at_)) 0 = shape.id := by
  have first_ : written.first place = (((pattern.kinds.map fun kin => kin.type :: kin.cases.map (·.id)).take place).map List.length).sum := by
    rw [WrittenBlock.first]
    congr 1
    refine List.ext_getElem? fun at_ => ?_
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_take, List.getElem?_take, List.getElem?_map]
    split
    · next less =>
      have low := (List.getElem?_eq_some_iff.mp there).1
      have one := List.getElem?_eq_getElem (l := pattern.kinds) (by omega : at_ < _)
      obtain ⟨type, type_is, _, count, _⟩ := writes.each at_ _ one
      rw [one, type_is]; simp [count, Nat.add_comm]
    · rfl
  have row : (pattern.kinds.map fun kin => kin.type :: kin.cases.map (·.id))[place]? = some (kin.type :: kin.cases.map (·.id)) := by rw [List.getElem?_map, there]; rfl
  refine ⟨?_, fun at_ shape is => ?_⟩
  · have := at_flatten (at_ := 0) row rfl
    rw [listed, List.getD_eq_getElem?_getD, first_]; rw [Nat.add_zero] at this; rw [this]; rfl
  · have := at_flatten (at_ := 1 + at_) (one := shape.id) row (by rw [Nat.add_comm, List.getElem?_cons_succ, List.getElem?_map, is]; rfl)
    rw [listed, List.getD_eq_getElem?_getD, first_, this]; rfl
/-- The types as constants. -/
def words (pattern : Pattern) : List Term := pattern.kinds.map fun kin => pattern.word kin.type
theorem at_itself (distinct : pattern.types.Nodup) {place depth : Nat} (low : place < pattern.kinds.length) {indices : List Term} (each : ∀ one ∈ indices, one.exchanged (pattern.standing pattern.words) = one) : (pattern.at_type place depth indices).exchanged (pattern.standing pattern.words) = pattern.at_type place depth indices := by
  rw [at_type, exchanged_applied, List.map_append, binders_exchanged, List.map_congr_left each, List.map_id']
  congr 1
  rw [word, Term.exchanged, standing, type_place distinct low, Option.bind_some, words, List.getElem?_map, List.getElem?_eq_getElem low, kin_is low]; rfl
/-- With the constants given for the types a case is as it is declared. -/
theorem case_itself (distinct : pattern.types.Nodup) (said : pattern.Says) (apart : pattern.Names fun id => id ∉ pattern.types) {place : Nat} {kin : Kin} {shape : Shape} (there : pattern.kinds[place]? = some kin) (inside : shape ∈ kin.cases) :
    (pattern.case_type place shape).exchanged (pattern.standing pattern.words) = pattern.case_type place shape := by
  have low := (List.getElem?_eq_some_iff.mp there).1
  have among := List.mem_of_getElem? there
  have kin_ : pattern.kin place = kin := (kin_is low).trans (List.getElem?_eq_some_iff.mp there).2
  have plain {t : Term} (none_ : ∀ id, t.uses id → id ∉ pattern.types) : t.exchanged (pattern.standing pattern.words) = t := exchanged_none fun id is => standing_none (none_ id is)
  rw [case_type, exchanged_gathered, exchanged_gathered]
  refine gathered_same (gathered_same ?_ fun at_ less => ?_) fun at_ less => plain (apart.params at_ less)
  · refine at_itself distinct low fun one among => ?_
    obtain ⟨i, less, rfl⟩ := List.mem_map.mp among
    exact plain fun id is => apart.targets kin (List.mem_of_getElem? there) shape inside i (kin_ ▸ List.mem_range.mp less) id (renumbered_uses.mp is)
  rw [lies]
  split
  · next own =>
    have few := Shape.before_holds own
    rw [held, exchanged_gathered]
    refine gathered_same (at_itself distinct (said.own kin among shape inside _ few) fun one among' => ?_) fun arm less => plain fun id is => apart.arms kin among shape inside _ few arm less id (renumbered_uses.mp is)
    obtain ⟨i, less, rfl⟩ := List.mem_map.mp among'
    exact plain fun id is => apart.aims kin among shape inside _ few i (List.mem_range.mp less) id (renumbered_uses.mp is)
  · next other =>
    have turns : shape.turns[at_]?.map Option.isSome = some false := by rw [List.getElem?_eq_getElem less] at other ⊢; simpa using other
    obtain ⟨field, few, is⟩ := List.getElem_of_mem (Shape.places_are.mpr turns)
    have number := Shape.before_at (own := false) ⟨field, few⟩
    simp only [Fin.getElem_fin] at number
    rw [is] at number
    exact plain fun id is => apart.fields kin among shape inside _ (number ▸ few) id (renumbered_uses.mp is)
/-- What the rules find a case to hold of the block's own types is each value of these it is written to hold, in their order, and no other. -/
def Finds (pattern : Pattern) (found : List (List CaseFound)) : Prop := ∀ (place : Nat) kin, pattern.kinds[place]? = some kin → ∀ (at_ : Nat) shape facts, kin.cases[at_]? = some shape → (found.getD place [])[at_]? = some facts → facts.recursive = (shape.places true).map (· + 1)
/-- The making the recursors of a block come of, no type of which is added for a container, is for the types that the block is written as, which stand as the constants it is let in under. -/
theorem _root_.Language.Kernel.Making.Of.for_ {larger : World} (settled : world.Settled) (writes : pattern.Writes written) (single : pattern.types.Nodup) (said : pattern.Says) (apart : pattern.Names fun id => id ∉ pattern.types) {types types' : List Term} {nesting : Nesting} {made plain : List WrittenType} {frame : Frame} {found : List (List CaseFound)} {taken : Taken}
    (inducted : Inducted world pattern.names written types nesting made plain frame found taken) (none_ : nesting.added = []) (far : taken.anywhere = pattern.anywhere) (finds : pattern.Finds found) {m : Making} {news : List Int} {adds : List StandIn} {made' : List (List (Term × Minor))} {constants : List Term}
    (of : m.Of larger (written.block pattern.names pattern.listed frame.indices found taken.plain) (pattern.names.map .parameter) (nesting.closing written.parameters (made ++ plain)) (nesting.nested constants) frame.indices taken.anywhere found types' news adds made') :
    m.For pattern ((nesting.closing written.parameters (made ++ plain)).stood m.types) frame found := by
  obtain ⟨news_, adds_, is, _⟩ := of
  have nested_ : (nesting.nested constants).length = 0 := by simp [Nesting.nested, none_]
  obtain rfl := List.length_eq_zero_iff.mp (news_.trans nested_)
  obtain rfl := List.length_eq_zero_iff.mp (adds_.trans nested_)
  have closing := writes.closing said apart inducted none_
  have found_ := inducted.licensed.pattern_found settled.zeroed settled.followed closing single said.own
  have at_ : ∀ (place : Nat), written.types[place]? = none ↔ pattern.kinds[place]? = none := fun place => by rw [List.getElem?_eq_none_iff, List.getElem?_eq_none_iff, writes.long]
  have types_ : m.types = pattern.words := by
    rw [congrArg Making.types is]
    refine List.ext_getElem? fun place => ?_
    simp only [sharing_from, List.map_nil, List.append_nil, List.getElem?_map, WrittenBlock.block, List.getElem?_mapIdx, words]
    cases there : pattern.kinds[place]? with
    | none => rw [(at_ place).mpr there]; rfl
    | some kin =>
      obtain ⟨type, type_is, _⟩ := writes.each place kin there
      rw [type_is]
      simp only [Option.map_some, WrittenBlock.family, (writes.ids_are there).1]; rfl
  have words_ : pattern.words.length = pattern.kinds.length := List.length_map _
  refine {
    types := types_
    cases := ?_
    containers := congrArg Making.containers is
    level := by rw [congrArg Making.level is]; simp only [sharing_from, motive_level, into, far]
    parameters := closing.parameters
    written := fun place kin there => ?_
    long := (List.length_map _).trans closing.long
    indices := fun place kin there => (found_ place kin there).2.1
    found := fun place kin there at_ shape shape_is => ?_ }
  · rw [congrArg Making.cases is]
    refine List.ext_getElem? fun place => ?_
    simp only [sharing_from, List.map_nil, List.append_nil, List.getElem?_map, WrittenBlock.block, List.getElem?_mapIdx]
    cases there : pattern.kinds[place]? with
    | none => rw [(at_ place).mpr there]; rfl
    | some kin =>
      obtain ⟨type, type_is, _, count, _⟩ := writes.each place kin there
      rw [type_is]
      simp only [Option.map_some, WrittenBlock.family, Family.standing]
      refine congrArg some (List.ext_getElem? fun at_ => ?_)
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_mapIdx]
      cases shape_is : kin.cases[at_]? with
      | none => rw [List.getElem?_eq_none_iff.mpr (count ▸ List.getElem?_eq_none_iff.mp shape_is)]; rfl
      | some shape =>
        rw [List.getElem?_eq_getElem (l := type.cases) (count ▸ (List.getElem?_eq_some_iff.mp shape_is).1)]
        simp only [Option.map_some, (writes.ids_are there).2 at_ shape shape_is]; rfl
  · obtain ⟨type, type_is, header, count, each⟩ := closing.each place kin there
    refine ⟨type.turned ((nesting.closing written.parameters (made ++ plain)).given · m.types), by simp only [WrittenBlock.stood, WrittenBlock.turned, List.getElem?_map, type_is]; rfl, header, List.ext_getElem? fun at_ => ?_⟩
    simp only [WrittenType.turned, List.getElem?_map]
    cases shape_is : kin.cases[at_]? with
    | none => rw [List.getElem?_eq_none_iff.mpr (count ▸ List.getElem?_eq_none_iff.mp shape_is)]; rfl
    | some shape =>
      obtain ⟨case, case_is, given_⟩ := each at_ shape shape_is
      rw [case_is, Option.map_some, types_, given_ _ words_, case_itself single said apart there (List.mem_of_getElem? shape_is)]; rfl
  · obtain ⟨_, _, cases, cases_is, count, each⟩ := found_ place kin there
    have there' : found.getD place [] = cases := by rw [List.getD_eq_getElem?_getD, cases_is]; rfl
    have facts_is := List.getElem?_eq_getElem (l := cases) (count ▸ (List.getElem?_eq_some_iff.mp shape_is).1 : at_ < _)
    exact ⟨_, there' ▸ facts_is, (each at_ shape _ shape_is facts_is).1, finds place kin there at_ shape _ shape_is (there' ▸ facts_is)⟩
end Pattern

/-! ### The variables of a hypothesis are used for nothing else -/

section
variable {types types' : List Term} {m : Making} {block : WrittenBlock} {counts : List Nat} {level : Level} {found : List (List CaseFound)}
/-- What each hypothesis of a case is gone into for is apart from the fields of the case and from all its hypotheses. -/
def Minor.Apart (minor : Minor) (mine : List Int) : Prop := ∀ one ∈ minor.inductions, (one.binders.map (·.1)).Nodup ∧ ∀ key ∈ one.binders.map (·.1), key ∈ mine ∧ key ∉ minor.fields.map (·.1) ∧ key ∉ minor.inductions.map (·.hypothesis.1)
theorem Hypothesized.brings_binders {entered : List (Int × Term)} {places : List Nat} {at_ : Nat} {one : Induction} (h : Hypothesized world m entered places at_ types types' one) : ∃ mine, Brings types mine [one.hypothesis.1] types' ∧ mine = one.binders.map (·.1) ∧ mine.Nodup := by
  obtain ⟨later, _, _, -, -, -, types1, _, _, first, second, -, -, distinct, binders, -, -, -, new, known, -⟩ := h
  refine ⟨_, ⟨later, fun key among => ?_, by simp, fun key among last => ?_⟩, rfl, distinct⟩
  · rcases List.mem_append.mp among with among | among
    · obtain ⟨binder, inside, rfl⟩ := List.mem_map.mp among
      exact ⟨(binders binder inside).1, _, second (binders binder inside).2⟩
    · obtain rfl := List.mem_singleton.mp among
      exact ⟨first.unknown new, _, known⟩
  · obtain rfl := List.mem_singleton.mp last
    obtain ⟨binder, inside, same⟩ := List.mem_map.mp among
    have := (binders binder inside).2
    rw [same, new] at this; cases this
theorem MinorAt.brings_binders {place at_ : Nat} {made : Term × Minor} (h : MinorAt world m block found place at_ types types' made) : ∃ mine, Brings types mine [made.2.premise.1] types' ∧ made.2.Apart mine := by
  obtain ⟨later, _, _, facts, _, types1, types2, rest, -, -, -, -, -, enters, -, -, first, chain, -, -, later2, new, known, -⟩ := h
  obtain ⟨mines, hypotheses, told⟩ := chain.brings (shared := fun one => [one.hypothesis.1]) (own := fun _ _ one mine => mine = one.binders.map (·.1) ∧ mine.Nodup) Hypothesized.brings_binders
  have each_ : (made.2.inductions.flatMap fun one => [one.hypothesis.1]) = made.2.inductions.map (·.hypothesis.1) := by induction made.2.inductions <;> simp_all
  rw [each_] at hypotheses
  have onto : Later (typedBy types) (typedBy types2) := fun is => hypotheses.later (first is)
  refine ⟨mines, ⟨later, fun key among => ?_, by simp, fun key among last => ?_⟩, fun one among => ?_⟩
  · rcases List.mem_append.mp among with among | among
    · obtain ⟨new, type, is⟩ := hypotheses.news key (List.mem_append_left _ among)
      exact ⟨first.unknown new, type, later2 is⟩
    · obtain rfl := List.mem_singleton.mp among
      exact ⟨onto.unknown new, _, known⟩
  · obtain rfl := List.mem_singleton.mp last
    obtain ⟨-, type, is⟩ := hypotheses.news _ (List.mem_append_left _ among)
    rw [is] at new; cases new
  · obtain ⟨place, is⟩ := List.mem_iff_getElem?.mp among
    obtain ⟨_, _, ⟨rfl, distinct⟩, _, within⟩ := told place one is
    refine ⟨distinct, fun key inside => ⟨within key inside, fun field => ?_, hypotheses.differ key (within key inside)⟩⟩
    obtain ⟨-, type, is⟩ := variables_new enters field
    have := (hypotheses.news key (List.mem_append_left _ (within key inside))).1
    rw [is] at this; cases this
theorem MinorsAt.brings_binders {place : Nat} {made : List (Term × Minor)} (h : MinorsAt world m block found place types types' made) : ∃ mine, Brings types mine (made.flatMap fun one => [one.2.premise.1]) types' ∧ ∀ one ∈ made, one.2.Apart mine := by
  obtain ⟨-, chain, -⟩ := h
  obtain ⟨mines, brings, told⟩ := chain.brings (shared := fun one => [one.2.premise.1]) (own := fun _ _ one mine => one.2.Apart mine) MinorAt.brings_binders
  refine ⟨mines, brings, fun one among => ?_⟩
  obtain ⟨place, is⟩ := List.mem_iff_getElem?.mp among
  obtain ⟨_, _, apart, _, within⟩ := told place one is
  exact fun induction_ inside => ⟨(apart induction_ inside).1, fun key is => ⟨within key ((apart induction_ inside).2 key is).1, ((apart induction_ inside).2 key is).2⟩⟩
/-- What the hypotheses of all cases are gone into for is apart from what every recursor binds. -/
theorem BindersMade.binders_apart {parameters motives : List (Int × Term)} {made : List (List (Term × Minor))} (h : BindersMade world types m block counts level found parameters motives made types') :
    ∃ mines, (∀ key ∈ mines, key ∉ (parameters ++ motives ++ made.flatten.map (·.2.premise)).map (·.1)) ∧ ∀ row ∈ made, ∀ one ∈ row, one.2.Apart mines := by
  obtain ⟨types1, types2, _, _, -, enters, -, -, first, chain, chains⟩ := h.parts
  obtain ⟨_, one_brings, _⟩ := chain.brings (shared := fun motive => [motive.1]) (own := MotiveOwn world { m with parameters } block counts level) MotiveAt.brings
  obtain ⟨two, two_brings, two_told⟩ := chains.brings (own := fun _ _ row mine => ∀ one ∈ row, one.2.Apart mine) MinorsAt.brings_binders
  have singles {α : Type} {key : α → Int} (all : List α) : (all.flatMap fun one => [key one]) = all.map key := by induction all <;> simp_all
  have before : ∀ key ∈ (parameters ++ motives).map (·.1), ∃ type, typedBy types2 key = some type := fun key among => by
    rw [List.map_append] at among
    rcases List.mem_append.mp among with among | among
    · obtain ⟨-, type, is⟩ := variables_new enters among
      exact ⟨type, one_brings.later is⟩
    · exact (one_brings.news key (List.mem_append_right _ (by rw [singles (key := fun motive : Int × Term => motive.1)]; exact among))).2
  refine ⟨two, fun key among is => ?_, fun row among => ?_⟩
  · rw [List.map_append] at is
    rcases List.mem_append.mp is with is | is
    · obtain ⟨type, known⟩ := before key is
      have := (two_brings.news key (List.mem_append_left _ among)).1
      rw [known] at this; cases this
    · refine two_brings.differ key among ?_
      obtain ⟨_, premise, rfl⟩ := List.mem_map.mp is
      obtain ⟨one, case_, rfl⟩ := List.mem_map.mp premise
      obtain ⟨row, row_in, one_in⟩ := List.mem_flatten.mp case_
      exact List.mem_flatMap.mpr ⟨row, row_in, List.mem_flatMap.mpr ⟨one, one_in, List.mem_singleton_self _⟩⟩
  · obtain ⟨place, is⟩ := List.mem_iff_getElem?.mp among
    obtain ⟨_, _, apart, _, within⟩ := two_told place row is
    exact fun one inside induction_ there => ⟨(apart one inside induction_ there).1, fun key is => ⟨within key ((apart one inside induction_ there).2 key is).1, ((apart one inside induction_ there).2 key is).2⟩⟩
/-- So it is with the making of any block. -/
theorem Making.Of.binders_apart {owner : Block} {plain : WrittenBlock} {nested : List Term} {anywhere : Bool} {news : List Int} {adds : List StandIn} {made : List (List (Term × Minor))} (of : m.Of world owner levels plain nested counts anywhere found types news adds made) :
    ∀ row ∈ m.minors, ∀ minor ∈ row, ∀ one ∈ minor.inductions, (one.binders.map (·.1)).Nodup ∧ ∀ key ∈ one.binders.map (·.1), key ∉ (m.shared ++ minor.fields ++ minor.inductions.map (·.hypothesis)).map (·.1) := by
  obtain ⟨-, -, is, _, _, _, _, -, -, -, -, binders⟩ := of
  obtain ⟨mines, apart, each⟩ := binders.binders_apart
  have minors_ : m.minors = made.map (·.map Prod.snd) := congrArg Making.minors is
  have shared_ : m.shared = m.parameters ++ m.motives ++ made.flatten.map (·.2.premise) := by
    rw [Making.shared, minors_, ← List.map_flatten, List.map_map]; rfl
  rw [minors_, shared_]
  intro row among minor inside one there
  obtain ⟨row, row_in, rfl⟩ := List.mem_map.mp among
  obtain ⟨made_, made_in, rfl⟩ := List.mem_map.mp inside
  obtain ⟨distinct, away⟩ := each row row_in made_ made_in one there
  refine ⟨distinct, fun key is among => ?_⟩
  obtain ⟨mine, field, hypothesis_⟩ := away key is
  rw [List.map_append, List.map_append, List.mem_append, List.mem_append, List.map_map] at among
  exact among.elim (fun is => is.elim (apart key mine) field) hypothesis_
end

/-! ### What is shown of a value is said of its type as that is written -/

/-- What is gone into with the same variables leaves the same. -/
theorem Opens.same {term one other : Term} {entered : List (Int × Term)} (opens : Opens h term entered one) : Opens h term entered other → one = other := by
  induction opens with
  | rest => intro opens; cases opens; rfl
  | binder _ _ _ ih => intro opens; cases opens with | binder _ _ opens => exact ih opens
theorem once_keyed {all : List (Int × Term)} (distinct : (all.map (·.1)).Nodup) {key : Int} {one other : Term} (first : (key, one) ∈ all) (second : (key, other) ∈ all) : one = other := by
  obtain ⟨a, low, is⟩ := List.getElem_of_mem first
  obtain ⟨b, low', is'⟩ := List.getElem_of_mem second
  have same : a = b := (distinct.getElem_inj (hi := by simpa using low) (hj := by simpa using low')).mp (by simp [is, is'])
  subst same
  exact congrArg Prod.snd (is.symm.trans is')
/-- Each hypothesis is stated at the indices of the value's type as they are written, and not at what these compute to. -/
def Making.Plainly (m : Making) (h : Hypotheses) : Prop := ∀ row ∈ m.minors, ∀ minor ∈ row, ∀ one ∈ minor.inductions, ∀ type, (one.field, type) ∈ minor.fields → ∀ last, Opens h type one.binders last → one.indices = last.arguments.drop m.parameters.length
namespace Pattern
variable {pattern : Pattern} {m : Making} {block : WrittenBlock} {frame : Frame} {found : List (List CaseFound)}
/-- What a hypothesis is gone into for is what the type of its value is written to take; what is left is a type of the block at so many as it is stated to be given. -/
theorem _root_.Language.Kernel.Making.Right.opened (zeroed : world.Zeroed) (followed : world.Followed) (inert : ∀ id ∈ pattern.types, world.Inert id) (for_ : m.For pattern block frame found) (single : pattern.types.Nodup) (said : pattern.Says) (right : m.Right world h block frame found) :
    ∀ row ∈ m.minors, ∀ minor ∈ row, ∀ one ∈ minor.inductions, ∀ type, (one.field, type) ∈ minor.fields → one.of < m.types.length ∧ ((m.shared ++ minor.fields ++ minor.inductions.map (·.hypothesis)).map (·.1)).Nodup ∧
      ∃ (last : Term) (given : List Term), Opens h type one.binders last ∧ last = (m.types.getD one.of (.bound 0)).applied last.arguments ∧ one.indices = given.drop m.parameters.length ∧ given.length = last.arguments.length ∧ ∃ which, which < pattern.kinds.length ∧ (last.arguments.drop m.parameters.length).length = (pattern.kin which).indices := by
  intro row row_in minor minor_in one one_in type field_in
  obtain ⟨kind, row_is⟩ := List.mem_iff_getElem?.mp row_in
  obtain ⟨at_, minor_is⟩ := List.mem_iff_getElem?.mp minor_in
  obtain ⟨own, one_is⟩ := List.mem_iff_getElem?.mp one_in
  have params := (right.first for_).1
  have firsts_ : m.firsts.length = pattern.params := by rw [List.length_map]; exact params
  have low : kind < pattern.kinds.length := by have := (List.getElem?_eq_some_iff.mp row_is).1; rw [right.minors.1, for_.long] at this; exact this
  have kin_there := List.getElem?_eq_getElem low
  obtain ⟨type_, type_is, _, cases_⟩ := for_.written kind _ kin_there
  obtain ⟨count, asks⟩ := right.minors.2 kind type_ row type_is row_is
  rw [cases_, List.length_map] at count
  have at_low : at_ < pattern.kinds[kind].cases.length := count ▸ (List.getElem?_eq_some_iff.mp minor_is).1
  have shape_is := List.getElem?_eq_getElem at_low
  have among := List.getElem_mem low
  have inside := List.getElem_mem at_low
  obtain ⟨facts, facts_is, fields_is, recursive_is⟩ := for_.found kind _ kin_there at_ _ shape_is
  have asks := asks at_ (pattern.case_type kind pattern.kinds[kind].cases[at_]) facts (pattern.word pattern.kinds[kind].cases[at_].id) minor (by rw [cases_, List.getElem?_map, shape_is]; rfl) facts_is (by rw [for_.cases, List.getD_eq_getElem?_getD, List.getElem?_map, kin_there]; simp [shape_is]) minor_is
  generalize pattern.kinds[kind].cases[at_] = shape at *
  generalize pattern.kinds[kind] = kin at *
  have size : minor.fields.length = shape.size := asks.long.trans fields_is
  have size_ : (minor.fields.map (·.1)).length = shape.size := by rw [List.length_map]; exact size
  obtain ⟨rest, opens, _⟩ := asks.opens
  rw [case_type, within_is params] at opens
  obtain ⟨field_, _⟩ := opens.row size
  have few : own < shape.holds := by have := (List.getElem?_eq_some_iff.mp one_is).1; rw [asks.inductions.1, recursive_is, List.length_map] at this; exact this
  obtain ⟨_, ⟨type1, there⟩, inducts⟩ := asks.inductions.2 own one (shape.own_at own + 1) one_is (by rw [recursive_is, List.getElem?_map, List.getElem?_eq_getElem few, Shape.own_at_is ⟨own, few⟩]; rfl)
  rw [Nat.add_sub_cancel] at there
  have distinct : (minor.fields.map (·.1)).Nodup := by
    have := asks.apart
    rw [List.map_append, List.map_append] at this
    exact ((List.nodup_append.mp (List.nodup_append.mp this).1).2).1
  obtain rfl := once_keyed distinct field_in (List.mem_of_getElem? there)
  obtain ⟨type2, rest2, in2, uncovers, of_, given, rest_is, indices_⟩ := inducts.field
  obtain rfl := once_keyed distinct field_in in2
  have which := said.own kin among shape inside own few
  have place_low : shape.own_at own < shape.size := size ▸ (List.getElem?_eq_some_iff.mp there).1
  have turns : shape.turns[shape.own_at own]?.map Option.isSome = some true := by rw [Shape.own_at_is ⟨own, few⟩]; exact Shape.places_are.mp (List.getElem_mem few)
  have type_ : type = (pattern.lies shape 0 (shape.own_at own)).standing (m.firsts ++ (minor.fields.map (·.1)).take (shape.own_at own)) := field_ _ _ there
  -- as it is written it is a function to a type of the block
  have whole := type_
  rw [lies, ite_eq_left turns, held, Term.standing, gathered_placed] at whole
  have head_of {place : Nat} (low : place < pattern.kinds.length) : m.types.getD place (.bound 0) = pattern.word (pattern.kin place).type := by rw [for_.types, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem low, kin_is low]; rfl
  have of_low : one.of < pattern.kinds.length := by rw [for_.types, List.length_map] at of_; exact of_
  have rest_head : rest2.head = m.types.getD one.of (.bound 0) := by rw [rest_is, Term.head_applied, head_of of_low]; rfl
  have kin_among := List.getElem_mem (l := pattern.kinds) (n := shape.kin (shape.before true (shape.own_at own))) (said.own kin among shape inside _ (Shape.before_holds turns))
  rw [← kin_is] at kin_among
  obtain ⟨last, opens_, last_head, rest_head', args⟩ := uncovers.written zeroed followed (inert _ (List.mem_map.mpr ⟨_, kin_among, rfl⟩)) whole (placed_constant (by rw [at_type, Term.head_applied]; rfl)) (fun _ _ is => by rw [is, head_of of_low] at rest_head; cases rest_head)
  have last_is : last = (m.types.getD one.of (.bound 0)).applied last.arguments := by rw [← rest_head, rest_head', ← last_head]; exact (Term.taken_apart last).symm
  have given_ : given.length = last.arguments.length := by rw [← args, rest_is, arguments_applied, head_of of_low]; rfl
  refine ⟨of_, asks.apart, last, given, opens_, last_is, indices_, given_, shape.kin own, which, ?_⟩
  have alone_ : type = (pattern.alone_at shape (shape.own_at own)).standing (m.firsts ++ (shape.others (minor.fields.map (·.1))).take (shape.before false (shape.own_at own))) := by
    have := lies_among (middle := []) said among inside firsts_ size_ place_low
    rw [List.append_nil] at this
    exact type_.trans this
  have := (opened_is for_ single said right among inside size few (one := { one with indices := last.arguments.drop m.parameters.length }) (given := last.arguments) (by rw [← alone_, ← last_is]; exact opens_) of_ rfl).2.2.2
  exact (congrArg List.length this).trans (by simp)
/-- So all that `Making.Written` asks holds of what the rules license, where the hypotheses are stated at indices as these are written. -/
theorem _root_.Language.Kernel.Making.Right.written (zeroed : world.Zeroed) (followed : world.Followed) (inert : ∀ id ∈ pattern.types, world.Inert id) (for_ : m.For pattern block frame found) (single : pattern.types.Nodup) (said : pattern.Says) (right : m.Right world h block frame found)
    (binders : ∀ row ∈ m.minors, ∀ minor ∈ row, ∀ one ∈ minor.inductions, (one.binders.map (·.1)).Nodup ∧ ∀ key ∈ one.binders.map (·.1), key ∉ (m.shared ++ minor.fields ++ minor.inductions.map (·.hypothesis)).map (·.1)) (plainly : m.Plainly h) : m.Written h := by
  intro row row_in minor minor_in one one_in type field_in
  obtain ⟨of_, apart, last, _, opens, last_is, _⟩ := right.opened zeroed followed inert for_ single said row row_in minor minor_in one one_in type field_in
  obtain ⟨distinct, away⟩ := binders row row_in minor minor_in one one_in
  exact ⟨⟨last.arguments, last_is ▸ opens, of_, plainly row row_in minor minor_in one one_in type field_in last opens⟩, List.nodup_append.mpr ⟨apart, distinct, fun key among other is same => away key (same ▸ is) among⟩⟩
/-- And they are where the types have no indices. -/
theorem _root_.Language.Kernel.Making.Right.plainly (zeroed : world.Zeroed) (followed : world.Followed) (inert : ∀ id ∈ pattern.types, world.Inert id) (for_ : m.For pattern block frame found) (single : pattern.types.Nodup) (said : pattern.Says) (right : m.Right world h block frame found)
    (bare : ∀ kin ∈ pattern.kinds, kin.indices = 0) : m.Plainly h := by
  intro row row_in minor minor_in one one_in type field_in last opens
  obtain ⟨_, _, last', given, opens', _, indices, count, which, low, none_⟩ := right.opened zeroed followed inert for_ single said row row_in minor minor_in one one_in type field_in
  obtain rfl := opens.same opens'
  rw [bare _ (kin_is low ▸ List.getElem_mem low)] at none_
  rw [indices, List.length_eq_zero_iff.mp none_]
  exact List.length_eq_zero_iff.mp (by rw [List.length_drop, count, ← List.length_drop]; exact none_)

/-! ### The recursors of a block that is let in -/

/-- The recursors made of a block with no type added for a container are those its types are stated with, each with its type and what it computes to, where the hypotheses of its cases are stated at indices as these are written. -/
theorem _root_.Language.Kernel.Recursed.facts_are {larger : World} {written : WrittenBlock} (settled : world.Settled) (settled' : larger.Settled) (inert : ∀ id ∈ pattern.types, larger.Inert id) (writes : pattern.Writes written) (single : pattern.types.Nodup) (said : pattern.Says) (apart : pattern.Names fun id => id ∉ pattern.types)
    {types : List Term} {nesting : Nesting} {made plain : List WrittenType} {taken : Taken} (inducted : Inducted world pattern.names written types nesting made plain frame found taken) (none_ : nesting.added = []) (far : taken = ⟨pattern.anywhere, pattern.plain, pattern.k⟩) (finds : pattern.Finds found) {constants : List Term} {told : List (Term × Recursor)}
    (recursed : Recursed larger (written.block pattern.names pattern.listed frame.indices found taken.plain) (pattern.names.map .parameter) (nesting.closing written.parameters (made ++ plain)) (nesting.nested constants) frame taken found (recursor_levels taken.anywhere pattern.names) (pattern.kinds.map (·.recursor)) told) :
    ∃ (m : Making) (h : Hypotheses), m.Right larger h ((nesting.closing written.parameters (made ++ plain)).stood m.types) frame found ∧ ((∀ kin ∈ pattern.kinds, kin.indices = 0) → m.Plainly h) ∧ (m.Plainly h → told = pattern.kinds.mapIdx fun place kin => (pattern.recursor_type place, pattern.facts place kin)) := by
  subst far
  obtain ⟨m, types', news, adds, made', h, of, right, long, each⟩ := recursed
  have for_ := of.for_ settled writes single said apart inducted none_ rfl finds
  refine ⟨m, h, right, right.plainly settled'.zeroed settled'.followed inert for_ single said, fun plainly => ?_⟩
  have written_ := right.written settled'.zeroed settled'.followed inert for_ single said of.binders_apart plainly
  have closing := writes.closing said apart inducted none_
  refine List.ext_getElem? fun place => ?_
  rw [List.getElem?_mapIdx]
  cases there : pattern.kinds[place]? with
  | none => exact List.getElem?_eq_none_iff.mpr (by rw [long, closing.long]; exact List.getElem?_eq_none_iff.mp there)
  | some kin =>
    have is := List.getElem?_eq_getElem (l := told) (by rw [long, closing.long]; exact (List.getElem?_eq_some_iff.mp there).1 : place < _)
    obtain ⟨type_, facts_⟩ := Making.Licenses.facts_are for_ single said right written_ rfl there (each place _ _ is).1
    rw [is]; exact congrArg some (Prod.ext type_ facts_)
#print axioms Recursed.facts_are
end Pattern

/-! ### What the rules leave open -/

/-- In which order, and how often each, the values are told of that a case holds of the block's own types, the rules do not say: a block is let in as well with whatever tells of the same ones. The recursors made for it then ask for the hypotheses in that order. -/
theorem LicensedBlock.any_order {block : WrittenBlock} {frame : Frame} {found : List (List CaseFound)} {taken : Taken} {turn : CaseFound → CaseFound} (same : ∀ facts, (turn facts).fields = facts.fields ∧ (turn facts).determined = facts.determined ∧ ∀ field, field ∈ (turn facts).recursive ↔ field ∈ facts.recursive) (licensed : LicensedBlock world block frame found taken) :
    LicensedBlock world block frame (found.map (·.map turn)) taken where
  right := by
    obtain ⟨h, entered, first, rest, first_is, long, known, opens, distinct, parameters, count, indices, each⟩ := licensed.right
    refine ⟨h, entered, first, rest, first_is, long, known, opens, distinct, parameters, count, indices, fun place type type_is => ?_⟩
    obtain ⟨header, cases, cases_is, cases_long, cased⟩ := each place type type_is
    refine ⟨header, _, by rw [List.getElem?_map, cases_is]; rfl, (List.length_map _).trans cases_long, fun at_ case facts case_is facts_is => ?_⟩
    rw [List.getElem?_map] at facts_is
    obtain ⟨before, before_is, rfl⟩ := Option.map_eq_some_iff.mp facts_is
    obtain ⟨lies, ⟨after, entered, rest, made, indices, takes, opens, apart, size, becomes, names, fields⟩, counts, low⟩ := cased at_ case before case_is before_is
    obtain ⟨fields_, determined, recursive⟩ := same before
    refine ⟨lies, ⟨after, entered, rest, made, indices, takes, opens, apart, size.trans fields_.symm, becomes, names, fun at_ key field is => ?_⟩, by rw [fields_]; exact counts, low⟩
    obtain ⟨level, ranks, under, positive, proof⟩ := fields at_ key field is
    exact ⟨level, ranks, under, by rw [decide_eq_decide.mpr (recursive _)]; exact positive, by rw [determined]; exact proof⟩
  anywhere := fun is => (licensed.anywhere is).imp_right (Or.imp (fun none_ => by rw [none_]; rfl) fun ⟨facts, one, determined⟩ => ⟨turn facts, by rw [one]; rfl, (same facts).2.1.trans determined⟩)
  plain := fun is => let ⟨facts, one, bare, none_⟩ := licensed.plain is; ⟨turn facts, by rw [one]; rfl, bare, List.eq_nil_iff_forall_not_mem.mpr fun field inside => by have := ((same facts).2.2 field).mp inside; rw [none_] at this; cases this⟩
  k := fun is => let ⟨facts, one, zero, none_⟩ := licensed.k is; ⟨turn facts, by rw [one]; rfl, zero, (same facts).1.trans none_⟩
/-- Nor do they say that what is shown of a value is said at the indices its type is written with: it may be at whatever these compute to, and the hypothesis is another term then. -/
theorem Making.Inducts.computed {m : Making} {fields : List (Int × Term)} {key : Int} {of : Nat} {given computed : List Term} {hypothesis : Int × Term} (field : (key, (m.types.getD of (.bound 0)).applied given) ∈ fields) (low : of < m.types.length)
    (becomes : Becomes world h ((m.types.getD of (.bound 0)).applied given) ((m.types.getD of (.bound 0)).applied computed)) (known : h hypothesis.1 = some hypothesis.2) (is : hypothesis.2 = m.motive of (computed.drop m.parameters.length) (.free key)) :
    m.Inducts world h fields ⟨[], of, computed.drop m.parameters.length, key, hypothesis⟩ where
  field := ⟨_, _, field, .rest becomes, low, computed, rfl, rfl⟩
  known := known
  is := is
  apart := .nil
#print axioms LicensedBlock.any_order
#print axioms Making.Inducts.computed
end Language.Kernel
