/- Each constant of a type with parameters stands in an environment that declares that type. -/
import patterns_read
import still
namespace Language.Kernel
open Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {world : World}
/-! ### What it says is well said in MetaLean -/

/-- What is typed by the rules where nothing is declared, and names no constant, has its type in every environment. -/
theorem Typed.anywhere (sane : E ⊢ ok) {t type : Term} (typed : Typed World.empty .none t type) (free : ∀ id, ¬ t.rests World.empty id) (bare : t.frees = []) (given_ : String → Metalean.Level ℓ) :
    E[.nil] ⊢ t.means (nowhere (ζ := ζ)) given_ (fun _ => .prop) : type.means nowhere given_ fun _ => .prop := by
  have shut : World.empty.Shut := by constructor <;> simp [World.empty, World.single]
  exact (typed.sound shut (fun _ _ _ known => by cases known) sane .nil ⟨.of fun id is => absurd is (free id), .bare bare⟩).1
theorem gathered_free {function : Bool} {types : Nat → Term} : ∀ {count : Nat} {body : Term}, (∀ place, place < count → (types place).Clear) → (∀ id, ¬ body.rests world id) → ∀ id, ¬ (Term.gathered function count types body).rests world id := fun {count} => by
  induction count with
  | zero => exact fun _ free => free
  | succ count ih =>
    intro body clear free
    rw [Term.gathered, List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, ← Term.gathered]
    refine ih (fun place low => clear place (by omega)) fun id is => ?_
    cases function <;> exact is.elim (clear count (by omega)).rests (free id)
theorem gathered_bare {function : Bool} {types : Nat → Term} : ∀ {count : Nat} {body : Term}, (∀ place, place < count → (types place).frees = []) → body.frees = [] → (Term.gathered function count types body).frees = [] := fun {count} => by
  induction count with
  | zero => exact fun _ bare => bare
  | succ count ih =>
    intro body each bare
    rw [Term.gathered, List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, ← Term.gathered]
    refine ih (fun place low => each place (by omega)) ?_
    cases function <;> simp [Term.frees, each count (by omega), bare]
/-- A level worth no more than another is read as no higher. -/
theorem Level.meant_low {one other : Level} (low : ∀ given, one.value given ≤ other.value given) (given_ : String → Metalean.Level ℓ) : one.meant given_ ≤ other.meant given_ := fun ν => by
  rw [Level.meant_value, Level.meant_value]; exact low _
namespace Pattern
variable {pattern : Pattern}
theorem text_right (sane : E ⊢ ok) (right : pattern.Right) : (pattern.text ζ).Right E where
  params := by
    have typed := right.params.anywhere sane (gathered_free (fun place low => (right.said.params place low).1) fun _ => id) (gathered_bare (fun place low => (right.said.params place low).2.2.1) rfl) (own_level pattern.names)
    rw [Term.means, Term.means, gathered_read, gathered_read] at typed
    have := (lam_inverted sane .nil typed).1
    rwa [Tele.nil_append] at this
  field := fun case place => by
    obtain ⟨clear, _, bare, _⟩ := right.said.fields _ (List.getElem_mem case.isLt) place place.isLt
    have typed := (right.fields _ (List.getElem_mem case.isLt) place place.isLt).anywhere sane
      (gathered_free (fun place low => (right.said.params place low).1) (gathered_free (fun before low => (right.said.fields _ (List.getElem_mem case.isLt) before (Nat.lt_trans low place.isLt)).1) fun _ => clear.rests))
      (gathered_bare (fun place low => (right.said.params place low).2.2.1) (gathered_bare (fun before low => (right.said.fields _ (List.getElem_mem case.isLt) before (Nat.lt_trans low place.isLt)).2.2.1) bare)) (own_level pattern.names)
    rw [Term.means, Term.means, gathered_read, gathered_read, gathered_read, gathered_read] at typed
    obtain ⟨good, inner⟩ := lam_inverted sane .nil typed
    have := (lam_inverted sane good inner).2
    rwa [Tele.nil_append] at this
  below := fun case place => (right.below _ (List.getElem_mem case.isLt) place place.isLt).imp_left fun low => Level.meant_low low _
  above := fun is => (right.above is).meant _
/-- It may be taken apart as its recursor does. -/
theorem allowed (right : pattern.Right) (levels : List (Metalean.Level ℓ)) : (pattern.text ζ).block.RecAllowed E (pattern.inner_into levels) := by
  cases anywhere : pattern.anywhere with
  | false => exact .inr (by simp [inner_into, Pattern.into, anywhere, Level.meant])
  | true =>
    obtain ⟨apart, ways⟩ := right.anywhere anywhere
    refine .inl (Template.Text.large E apart (fun case place => Level.meant_low ((right.below _ (List.getElem_mem case.isLt) place place.isLt).resolve_right (by simp [apart])) _) ?_)
    rcases ways with never | empty | ⟨shape, one⟩
    · refine .inl fun ν => ?_
      exact Nat.one_le_iff_ne_zero.mpr fun zero => never _ ((Level.meant_value (l := pattern.level) (given_ := own_level pattern.names)).symm.trans zero)
    · exact .inr (.inl (by simp [template, empty]))
    · refine .inr (.inr (decide_eq_true ⟨by simp [template, one], fun case => ?_, apart⟩))
      have none_ : ∀ one ∈ pattern.cases, one.holds = false := by simp [one, (right.single _ one).1]
      exact none_ _ (List.getElem_mem case.isLt)
end Pattern

/-! ### What a header computes to -/

/-- A function type that ends in this level. -/
def Term.Ends (level : Level) : Term → Prop
  | .sort other => other = level
  | .pi _ body => body.Ends level
  | _ => False
theorem Term.Ends.placed {level : Level} {t : Term} {values : List Term} : ∀ {depth : Nat}, t.Ends level → (t.placed values depth).Ends level := by
  induction t with
  | pi _ _ _ jh => exact fun is => jh (depth := _ + 1) is
  | sort => exact fun is => is
  | _ => exact fun is => is.elim
theorem Term.Ends.given {level : Level} {names : List String} {levels : List Level} {t : Term} (ends : t.Ends level) : (t.given names levels).Ends (level.given names levels) := by
  induction t with
  | pi _ _ _ jh => exact jh ends
  | sort => cases ends; rfl
  | _ => exact ends.elim
theorem gathered_ends {level : Level} {types : Nat → Term} {count : Nat} : (Term.gathered false count types (.sort level)).Ends level := by
  unfold Term.gathered
  induction List.range count with
  | nil => rfl
  | cons _ _ ih => exact ih
theorem Term.Ends.no_count {level : Level} {t : Term} (ends : t.Ends level) : t.count = none := by cases t <;> first | rfl | exact ends.elim
variable {h : Hypotheses}
/-- The type of such a one is a level. -/
theorem Term.Ends.type_is {level : Level} {t type : Term} (ends : t.Ends level) (typed : Typed world h t type) : ∃ level', type = .sort level' := by
  cases typed with
  | sort => exact ⟨_, rfl⟩
  | pi => exact ⟨_, rfl⟩
  | number is => exact absurd (ends.no_count.symm.trans is) nofun
  | _ => exact ends.elim
theorem applied_no_ends {level : Level} : ∀ {arguments : List Term} {f : Term}, ¬ f.Ends level → ¬ (f.applied arguments).Ends level := fun {arguments} => by
  induction arguments with
  | nil => exact id
  | cons one rest ih => exact fun _ => ih (f := .apply _ one) id
/-- Such a type computes to nothing but itself. -/
theorem Becomes.ends_still (zeroed : world.Zeroed) {level : Level} {one other : Term} : Becomes world h one other → one.Ends level → other = one
  | .here _, _ => rfl
  | .past _ is rest, ends => by have same := is.ends_still zeroed ends; exact (rest.ends_still zeroed (same ▸ ends)).trans same
  | .iota .., ends | .lifted .., ends | .induced .., ends => absurd ends (applied_no_ends id)
  | .none _ is, ends | .next _ is _, ends => absurd (ends.no_count.symm.trans is) nofun
  | .expanded _ _ typed is _ _ _, ends | .only _ _ _ typed is _ _ _, ends => by obtain ⟨_, rfl⟩ := ends.type_is typed; exact absurd (is.sort_still zeroed rfl) (applied_no_sort nofun)
  | .first known _, ends => by obtain ⟨_, is⟩ := zeroed _ known; rw [is] at ends; exact ends.elim
/-- What a constant whose type ends in this level is given leaves a type that ends in it. -/
theorem Typed.spent (zeroed : world.Zeroed) {level : Level} : ∀ {arguments : List Term} {f type : Term}, (∀ type, Typed world h f type → type.Ends level) → Typed world h (f.applied arguments) type → type.Ends level := fun {arguments} => by
  induction arguments with
  | nil => exact fun each typed => each _ typed
  | cons one rest ih =>
    intro f type each typed
    refine ih (f := .apply f one) (fun type typed => ?_) typed
    generalize whole : Term.apply f one = t at typed
    cases typed with
    | apply f_ is =>
      cases whole
      have ends := each _ f_
      have same := is.ends_still zeroed ends
      rw [← same] at ends
      exact Term.Ends.placed (t := _) (depth := 0) ends
    | number is => subst whole; cases is
    | _ => cases whole
/-- The level a type so declared lies in, given its parameters. -/
theorem Typed.level_of (zeroed : world.Zeroed) {id : Int} {names : List String} {level : Level} {type : Term} {kind : Kind} (known : world.declared id = some ⟨names, type, kind⟩) (ends : type.Ends level) {levels : List Level} {arguments : List Term} {sort : Term} (typed : Typed world h ((Term.constant id levels).applied arguments) sort) {level' : Level} (is : Becomes world h sort (.sort level')) :
    level' = level.given names levels := by
  have ends' := Typed.spent zeroed (level := level.given names levels) (fun type typed => by
    cases typed with
    | constant known' => cases known.symm.trans known'; exact ends.given
    | number is => cases is) typed
  have same := is.ends_still zeroed ends'
  rw [← same] at ends'; exact ends'

/-! ### Each stands -/

namespace Pattern
variable {pattern : Pattern}
/-- What the rest of the world says of it: no other word is about its constants, nothing takes each proof of it for one case, and it is not the counts' type. -/
structure Alone (pattern : Pattern) (world : World) : Prop where
  blocks : ∀ id ∈ pattern.ids, id ≠ pattern.type → world.block id = none
  shortcut : ∀ id ∈ pattern.ids, ∀ kind, ¬ world.shortcut id kind
  text : ∀ id ∈ pattern.ids, world.text ≠ some (.constant id [])
  proofs : ∀ other declared facts, world.declared other = some declared → declared.kind = .recursor facts → facts.k = true → facts.of ∉ pattern.ids
  counts : ∀ counting, world.counting = some counting → ∀ id ∈ pattern.ids, counting.number ≠ .constant id []
theorem type_among : pattern.type ∈ pattern.ids := List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩
theorem case_among (case : Fin pattern.cases.length) : pattern.cases[case].id ∈ pattern.ids := List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.getElem_mem case.isLt, rfl⟩)), rfl⟩
theorem recursor_among : pattern.recursor ∈ pattern.ids := List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩
theorem Declared.type_is (declared : pattern.Declared world) : world.declared pattern.type = some ⟨pattern.names, pattern.header, .postulate⟩ := declared.each _ List.mem_cons_self
theorem Declared.case_is (declared : pattern.Declared world) (case : Fin pattern.cases.length) : world.declared pattern.cases[case].id = some ⟨pattern.names, pattern.case_type pattern.cases[case], .case pattern.type (pattern.cases[case].fields + pattern.cases[case].holds.toNat)⟩ :=
  declared.each (_, _, none) (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.getElem_mem case.isLt, rfl⟩)))
theorem Declared.recursor_is (declared : pattern.Declared world) : world.declared pattern.recursor = some ⟨pattern.levels, pattern.recursor_type, .recursor pattern.facts⟩ := declared.each (_, _, none) (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
theorem Declared.kinds (declared : pattern.Declared world) {id : Int} (among : id ∈ pattern.ids) (known : Kernel.Declared) (is : world.declared id = some known) : known.kind = .postulate ∨ (∃ of fields, known.kind = .case of fields) ∨ id = pattern.recursor ∧ known.kind = .recursor pattern.facts := by
  obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
  cases (declared.each _ inside).symm.trans is
  simp only [added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at inside
  rcases inside with (rfl | ⟨_, _, rfl⟩) | rfl
  · exact .inl rfl
  · exact .inr (.inl ⟨_, _, rfl⟩)
  · exact .inr (.inr ⟨rfl, rfl⟩)
theorem Right.type_apart (right : pattern.Right) : pattern.recursor ≠ pattern.type ∧ ∀ case : Fin pattern.cases.length, pattern.cases[case].id ≠ pattern.type := by
  have := right.apart
  simp only [ids, added, List.map_cons, List.map_append, List.map_map, List.cons_append, List.nodup_cons, List.mem_append, List.map_nil, List.mem_singleton] at this
  exact ⟨fun same => this.1 (.inr same.symm), fun case same => this.1 (.inl (List.mem_map.mpr ⟨_, List.getElem_mem case.isLt, same⟩))⟩
variable {M : Meanings ζ} {η : Head ζ (.inductive pattern.template.sig)}
/-- What a constant is where it has a type: one given as many levels as it has. -/
theorem reads_long {id : Int} {count : Nat} {what : {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0} (reads : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = if levels.length = count then what levels else untyped) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ (M.constant id levels).wkClosed : A) :
    levels.length = count ∧ M.constant id levels = what levels := by
  have long : levels.length = count := by by_contra short; rw [reads, ite_eq_right short, Links.untyped_closed] at typed; exact untyped_is sane good typed
  exact ⟨long, by rw [reads, ite_eq_left long]⟩

variable (at_ : (E.get η).block = (pattern.text ζ).block) (sane : E ⊢ ok) (right : pattern.Right) (declared : pattern.Declared world) (alone : pattern.Alone world) (read : pattern.Read M η)
include at_ sane right read
/-- The type given what makes it a type is given all its parameters, and these fit. -/
theorem type_given (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {arguments : List (Expr ζ ℓ n)} {l : Metalean.Level ℓ} (typed : E[Γ] ⊢ M.call pattern.type levels arguments : .sort l) :
    levels.length = pattern.names.length ∧ arguments.length = pattern.params ∧ M.call pattern.type levels arguments = Template.called (pattern.text ζ) η (by_place _ levels) (listed arguments) ∧ E[Γ] ⊢ listed arguments ⊣ (pattern.text ζ).params{by_place pattern.template.levels levels} ∧ l = pattern.level.meant (by_name pattern.names levels) := by
  obtain ⟨_, head⟩ := appList_head typed
  obtain ⟨long, is⟩ := reads_long read.type sane good head
  have function_ := closed_anywhere (Γ := Γ) (Template.type_typed (levels := by_place pattern.template.levels levels) at_ (text_right sane right))
  rw [Meanings.call, is] at typed ⊢
  obtain ⟨all, listed_, fit, type⟩ := closed_given sane good function_ (fun _ _ => Chain.sort_no_function sane good) (fun _ _ _ _ => Chain.sort_no_function sane good) typed
  refine ⟨long, all.trans (Nat.zero_add _), listed_, fit, ?_⟩
  have := (typed.uniqTy sane good type).sort_inj sane good
  refine this.trans ((Level.meant_given (level := pattern.level) (given_ := own_level pattern.names) (levels := by_place pattern.names.length levels)).trans ?_)
  exact congrArg (Level.meant · pattern.level) (funext fun _ => own_level_is long)
include declared alone in
theorem case_stands (fielded : pattern.Fielded M) (case : Fin pattern.cases.length) : Stands E M world pattern.cases[case].id :=
  have apart := right.type_apart.2 case
  stands_where (facts := pattern.facts) (declared.kinds (case_among case)) (alone.shortcut _ (case_among case)) (alone.text _ (case_among case))
    (fun _ known _ _ _ good _ _ typed => by cases (declared.case_is case).symm.trans known; exact (reads_long (read.case_ case) sane good typed).1)
    (fun _ known _ levels long => by
      cases (declared.case_is case).symm.trans known
      rw [case_type_read right.said read right.distinct case long, read.case_, ite_eq_left long]
      exact Template.case_word_typed at_ sane (text_right sane right) case)
    (fun _ known kind => by cases (declared.case_is case).symm.trans known; cases kind)
    (fun _ _ _ known kind k of => absurd (of ▸ case_among case) (alone.proofs _ _ _ known kind k))
    (fun _ known is => absurd is (alone.counts _ known _ (case_among case)))
    (fun _ known => by rw [World.single, alone.blocks _ (case_among case) apart] at known; cases known)
    (fielded.part _ (case_among case))
include declared alone in
theorem recursor_stands (fielded : pattern.Fielded M) : Stands E M world pattern.recursor :=
  stands_where (facts := pattern.facts) (declared.kinds recursor_among) (alone.shortcut _ recursor_among) (alone.text _ recursor_among)
    (fun _ known _ _ _ good _ _ typed => by cases declared.recursor_is.symm.trans known; exact (reads_long read.recursor sane good typed).1)
    (fun _ known _ levels long => by
      cases declared.recursor_is.symm.trans known
      rw [recursor_type_read right.said read, read.recursor, ite_eq_left long]
      exact Template.recursor_typed at_ sane (text_right sane right) (allowed right levels))
    (fun _ known _ _ ℓ n Γ good levels others before parameters fields place case rule A long case_is count rule_is typed => by
      cases declared.recursor_is.symm.trans known
      simp only [facts, Nat.add_zero] at long case_is count rule_is ⊢
      rw [List.getElem?_map] at case_is count
      rw [List.getElem?_mapIdx] at rule_is
      obtain ⟨shape, at_place, rfl⟩ := Option.map_eq_some_iff.mp case_is
      rw [at_place] at count rule_is
      cases Option.some.inj rule_is
      obtain ⟨low, rfl⟩ := List.getElem?_eq_some_iff.mp at_place
      let case : Fin pattern.cases.length := ⟨place, low⟩
      rw [List.take_of_length_le (Nat.le_of_eq long)]
      obtain ⟨_, head⟩ := appList_head typed
      obtain ⟨_, recursor_⟩ := reads_long read.recursor sane good head
      obtain ⟨_, major⟩ := appList_each typed (M.call pattern.cases[case].id others (parameters ++ fields)) (by simp [case])
      obtain ⟨_, case_⟩ := reads_long (read.case_ case) sane good (appList_head major).choose_spec
      have rule_ := rule_read (ζ := ζ) right.said read case (levels := levels)
      change E[Γ] ⊢ M.call pattern.recursor levels (before ++ [M.call pattern.cases[case].id others (parameters ++ fields)]) : A at typed
      change E[Γ] ⊢ M.call pattern.recursor levels (before ++ [M.call pattern.cases[case].id others (parameters ++ fields)]) ≡ ((pattern.rule case pattern.cases[case]).means M (by_name pattern.levels levels) fun _ => (.prop : Expr ζ ℓ 0)).wkClosed.appList (before ++ fields) : A
      rw [rule_]
      rw [Meanings.call, Meanings.call, recursor_, case_] at typed ⊢
      exact Template.recursor_given (t := pattern.template) at_ sane (text_right sane right) good (allowed right levels) (long.trans (by simp only [shared, template]; omega)) (Option.some.inj count).symm typed)
    (fun _ _ _ known kind k of => absurd (of ▸ recursor_among) (alone.proofs _ _ _ known kind k))
    (fun _ known is => absurd is (alone.counts _ known _ recursor_among))
    (fun _ known => by rw [World.single, alone.blocks _ recursor_among right.type_apart.1] at known; cases known)
    (fielded.part _ recursor_among)

/-! ### A type of one case -/

omit at_ sane right read in
include declared in
theorem single_is {single : Single} (known : world.single pattern.type = some single) : ∃ case : Fin pattern.cases.length, pattern.cases = [pattern.cases[case]] ∧ single = ⟨pattern.params, pattern.cases[case].id, pattern.cases[case].fields + pattern.cases[case].holds.toNat, pattern.names, pattern.case_type pattern.cases[case], pattern.plain⟩ := by
  obtain ⟨shape, one, rfl⟩ : ∃ shape, pattern.cases = [shape] ∧ single = ⟨pattern.params, shape.id, shape.fields + shape.holds.toNat, pattern.names, pattern.case_type shape, pattern.plain⟩ := by
    rw [World.single, declared.block, Option.bind_some, Block.single, block] at known
    simp only [List.find?_cons, decide_true] at known
    rcases is : pattern.cases with _ | ⟨shape, _ | ⟨_, _⟩⟩ <;> rw [is] at known <;> cases known
    exact ⟨shape, rfl, rfl⟩
  have is : pattern.cases[0]'(by simp [one]) = shape := by simp [one]
  exact ⟨⟨0, by simp [one]⟩, by rw [Fin.getElem_fin, is]; exact one, by rw [Fin.getElem_fin, is]⟩
omit at_ sane right read in
theorem lone_of (right : pattern.Right) {case : Fin pattern.cases.length} (one : pattern.cases = [pattern.cases[case]]) : pattern.cases[case].holds = false ∧ (pattern.above = false → pattern.template.lone = true) := by
  have holds := (right.single _ one).1
  refine ⟨holds, fun above => decide_eq_true ⟨by change pattern.cases.length = 1; rw [one]; rfl, fun other => ?_, above⟩⟩
  have : ∀ shape ∈ pattern.cases, shape.holds = false := by rw [one]; simpa using holds
  exact this _ (List.getElem_mem other.isLt)
end Pattern
/-- The rest of so many binders, after some. -/
def Term.rest (count : Nat) (types : Nat → Term) (body : Term) : (left : Nat) → Term
  | 0 => body
  | left + 1 => .pi (types (count - (left + 1))) (Term.rest count types body left)
theorem rest_gathered {types : Nat → Term} {body : Term} {count : Nat} : Term.gathered false count types body = Term.rest count types body count := by
  have general : ∀ left, left ≤ count → (List.range' (count - left) left).foldr (fun place body => Term.pi (types place) body) body = Term.rest count types body left := by
    intro left
    induction left with
    | zero => exact fun _ => rfl
    | succ left ih => intro low; rw [List.range'_succ, List.foldr_cons, Term.rest, ← ih (by omega), show count - (left + 1) + 1 = count - left by omega]
  rw [Term.gathered, List.range_eq_range', ← general count (Nat.le_refl _), Nat.sub_self]; rfl
theorem under_gathered {types : Nat → Term} {body : Term} {count : Nat} : (Term.gathered false count types body).under count = body := by
  rw [rest_gathered]
  have general : ∀ left, (Term.rest count types body left).under left = body := fun left => by induction left with | zero => rfl | succ left ih => exact ih
  exact general count
/-- What a binder's place is read as, where these are given one after the other. -/
def after (part : Nat → Expr ζ ℓ n) (bound : Nat → Expr ζ ℓ n) : Nat → Nat → Expr ζ ℓ n
  | 0 => bound
  | done + 1 => put 0 [part done] (after part bound done)
theorem after_is {part bound : Nat → Expr ζ ℓ n} : ∀ {done index : Nat}, after part bound done index = if index < done then part (done - 1 - index) else bound (index - done) := fun {done} => by
  induction done with
  | zero => intro index; simp [after]
  | succ done ih =>
    intro index
    cases index with
    | zero => simp [after, put]
    | succ index =>
      simp only [after, put, Nat.not_lt_zero, ↓reduceIte, List.length_singleton, Nat.sub_zero, Nat.add_sub_cancel, show ¬ index + 1 < 1 by omega, ih, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
      congr 1; congr 1; omega
/-- Only so many fields are taken as there are, and the type of one, taken of a value, is that of its place, those before it read as taken of the same. -/
theorem Unfolds.is {M : Meanings ζ} {given_ : String → Metalean.Level ℓ} {part bound : Nat → Expr ζ ℓ n} {proof : Prop} {count : Nat} {types : Nat → Term} {body : Term} {free : Int → Expr ζ ℓ n} (never : ∀ domain more, body.meant M given_ free (after part bound count) ≠ .forallE domain more) : ∀ {left done rest : Nat} {T : Expr ζ ℓ n}, done + rest = count →
    Unfolds E Γ part proof done left ((Term.rest count types body rest).meant M given_ free (after part bound done)) T → left < rest ∧ T = (types (done + left)).meant M given_ free (after part bound (done + left)) := by
  intro left
  induction left with
  | zero =>
    intro done rest T whole unfolds
    cases rest with
    | zero =>
      obtain rfl : done = count := by omega
      rw [Term.rest] at unfolds
      generalize is : body.meant M given_ free (after part bound done) = K at unfolds
      cases unfolds; exact absurd is (never _ _)
    | succ rest =>
      rw [Term.rest, show count - (rest + 1) = done by omega, Term.meant] at unfolds
      cases unfolds; exact ⟨Nat.succ_pos _, rfl⟩
  | succ left ih =>
    intro done rest T whole unfolds
    cases rest with
    | zero =>
      obtain rfl : done = count := by omega
      rw [Term.rest] at unfolds
      generalize is : body.meant M given_ free (after part bound done) = K at unfolds
      cases unfolds; exact absurd is (never _ _)
    | succ rest =>
      rw [Term.rest, show count - (rest + 1) = done by omega, Term.meant] at unfolds
      cases unfolds with
      | later _ next =>
        rw [Expr.inst, Term.meant_subst] at next
        have env : (fun index => (inward (after part bound done) index).subst (Subst.id.extend (part done))) = after part bound (done + 1) := inward_inst
        rw [env, show (fun id => ((free id).wk).subst (Subst.id.extend (part done))) = free from funext fun id => by rw [Expr.wk_subst_extend, Expr.subst_id]] at next
        obtain ⟨low, is⟩ := ih (done := done + 1) (rest := rest) (by omega) next
        exact ⟨by omega, by rwa [show done + 1 + left = done + (left + 1) by omega] at is⟩
theorem Term.raised_none {t : Term} : ∀ {depth : Nat}, t.raised 0 depth = t := by induction t <;> intros <;> first | rfl | simp_all [Term.raised]
/-- Past the fields taken, the parameters are found. -/
theorem after_params {part : Nat → Expr ζ ℓ n} {parameters : List (Expr ζ ℓ n)} {params : Nat} (long : parameters.length = params) (done : Nat) (p : Fin params) : after part (put 0 parameters fun _ => .prop) done (done + (params - 1 - p)) = (listed parameters : Subst ζ ℓ (0 + params) n) (Fin.natAdd 0 p) := by
  subst long
  rw [after_is, ite_eq_right (by omega), Nat.add_sub_cancel_left, put, ite_eq_right (Nat.not_lt_zero _), ite_eq_left (by omega), listed, Fin.val_natAdd]
  congr 2; omega
namespace Pattern
variable {pattern : Pattern} {M : Meanings ζ} {η : Head ζ (.inductive pattern.template.sig)}
variable (at_ : (E.get η).block = (pattern.text ζ).block) (sane : E ⊢ ok) (right : pattern.Right) (declared : pattern.Declared world) (alone : pattern.Alone world) (read : pattern.Read M η) (fielded : pattern.Fielded M)
include sane right in
/-- Nothing is taken out of a proof of what holds a value that is no proof, where the next field is of this value. -/
theorem hidden_unfolds {n : Nat} {Γ : Ctx ζ ℓ 0 n} {case : Fin pattern.cases.length} {levels : List (Metalean.Level ℓ)} {parameters : List (Expr ζ ℓ n)} {part : Nat → Expr ζ ℓ n} {place : Nat} {T : Expr ζ ℓ n} (good : E[Γ] ⊢ ok) (long : parameters.length = pattern.params) (levels_ : levels.length = pattern.names.length) (params : E[Γ] ⊢ (listed parameters : Subst ζ ℓ (0 + pattern.params) n) ⊣ (pattern.text ζ).params{by_place pattern.template.levels levels})
    (hidden : pattern.cases[case].Hidden) (low : place < pattern.cases[case].fields) {body : Term} (zero : pattern.level.Same .zero)
    (unfolds : Unfolds E Γ part (pattern.level.Same .zero) 0 place ((Term.rest pattern.cases[case].fields pattern.cases[case].field body pattern.cases[case].fields).meant M (by_name pattern.names levels) (fun _ => .prop) (put 0 parameters fun _ => .prop)) T) : False := by
  obtain ⟨some_, never, next⟩ := hidden
  -- the first field is no proof
  have first : ¬ E[Γ] ⊢ (pattern.cases[case].field 0).meant M (by_name pattern.names levels) (fun _ => .prop) (put 0 parameters fun _ => .prop) : .prop := fun typed => by
    have there := (((text_right (ζ := ζ) sane right).field case ⟨0, some_⟩).instLevel (by_place pattern.template.levels levels)).substitution (Γ₂ := Γ) (σ := listed parameters) (by exact params)
    have is := field_moved (M := M) (by_ := 0) (bound := put 0 parameters fun _ => .prop) (free := fun _ => .prop) (given_ := by_name pattern.names levels) right.said levels_ case ⟨0, some_⟩ (ps := listed parameters) (fun p => by have := after_params (part := part) long 0 p; simpa [after] using this) fun _ _ => rfl
    rw [Term.raised_none] at is
    have there := (congrArg (fun e => Defeq E Γ e e _) is).mp there
    have zero_ := (there.uniqTy sane good typed).sort_inj sane good
    refine never (fun name => (by_name pattern.names levels name).eval fun _ => 0) ?_
    rw [← Level.meant_value]
    have named : ((pattern.cases[case].rank 0).meant (own_level pattern.names)){by_place pattern.names.length levels} = (pattern.cases[case].rank 0).meant (by_name pattern.names levels) := Level.meant_given.trans (congrArg (Level.meant · _) (funext fun _ => own_level_is levels_))
    rw [← named]; exact (congrArg (Metalean.Level.eval fun _ => 0) zero_).trans rfl
  obtain ⟨more, count⟩ : ∃ more, pattern.cases[case].fields = more + 1 := ⟨pattern.cases[case].fields - 1, by omega⟩
  rw [count, Term.rest, show more + 1 - (more + 1) = 0 by omega, Term.meant] at unfolds
  cases unfolds with
  | here proof => exact first (proof zero)
  | later proof _ =>
    rcases proof zero with ⟨still, is⟩ | is
    · obtain ⟨less, rfl⟩ : ∃ less, more = less + 1 := ⟨more - 1, by omega⟩
      have mentions := next.resolve_left (by omega)
      rw [Term.rest, show less + 1 + 1 - (less + 1) = 1 by omega, Term.meant] at is
      obtain ⟨clear, _⟩ := right.said.fields _ (List.getElem_mem case.isLt) 1 (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le _)) low)
      have same := (congrArg (fun e : Expr ζ ℓ (n + 1) => e.subst (Subst.id.extend .prop)) is).trans ((Expr.inst_wk still .prop).trans ((Expr.inst_wk still (.sort .one)).symm.trans (congrArg (fun e : Expr ζ ℓ (n + 1) => e.subst (Subst.id.extend (.sort .one))) is).symm))
      simp only [Expr.subst, Term.meant_subst] at same
      injection same with _ same
      have := clear.meant_mentions mentions same
      simp only [inward, Expr.subst, Subst.extend_last] at this
      injection this with _ levels_
      exact absurd (congrArg (Metalean.Level.eval fun _ => 0) levels_) (by simp)
    · exact first is
include at_ sane right read declared fielded
/-- A type of one case stands with its fields: each is what the case was given, has the type the case gives it, and all of them make up a value. -/
theorem single_stands (zeroed : world.Zeroed) {single : Single} (known : world.single pattern.type = some single) : single.Stands E M world pattern.type pattern.level := by
  obtain ⟨case, one, rfl⟩ := single_is declared known
  obtain ⟨holds, lone⟩ := lone_of right one
  have spoken := text_right (ζ := ζ) sane right
  have given_ := fun {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {arguments : List (Expr ζ ℓ n)} {l : Metalean.Level ℓ} => type_given (Γ := Γ) at_ sane right read good (levels := levels) (arguments := arguments) (l := l)
  -- a case given as many as it takes, where that has a type
  have cased_ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {parameters fields : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (long : parameters.length = pattern.params) (count : fields.length = pattern.cases[case].fields) (typed : E[Γ] ⊢ M.call pattern.cases[case].id levels (parameters ++ fields) : A) :
      E[Γ] ⊢ M.call pattern.cases[case].id levels (parameters ++ fields) : M.call pattern.type levels parameters ∧ E[Γ] ⊢ (listed (parameters ++ fields) : Subst ζ ℓ (0 + pattern.params + pattern.cases[case].fields) n) ⊣ ((pattern.text ζ).whole case){by_place pattern.template.levels levels} ∧
        E[Γ] ⊢ M.call pattern.cases[case].id levels (parameters ++ fields) ≡ Template.made η (by_place _ levels) case (listed (parameters ++ fields)) .prop : M.call pattern.type levels parameters := by
    obtain ⟨_, head⟩ := appList_head typed
    obtain ⟨levels_, is⟩ := reads_long (read.case_ case) sane good head
    have type_ : M.constant pattern.type levels = Template.type_word (pattern.text ζ) η (by_place _ levels) := by rw [read.type, ite_eq_left levels_]
    have function_ := closed_anywhere (Γ := Γ) (Template.case_word_typed (levels := by_place pattern.template.levels levels) at_ sane spoken case)
    have all : (parameters ++ fields).length = 0 + pattern.params + pattern.cases[case].fields := by rw [List.length_append]; omega
    have call_is : M.call pattern.cases[case].id levels (parameters ++ fields) = Template.cased (pattern.text ζ) η (by_place pattern.template.levels levels) case (listed (parameters ++ fields)) .prop := by
      rw [Meanings.call, is, listed_fits all]; exact (ite_eq_right (c := pattern.template.holds case = true) (fun is => absurd (holds.symm.trans is) nofun)).symm
    have fit : E[Γ] ⊢ (listed (parameters ++ fields) : Subst ζ ℓ (0 + pattern.params + pattern.cases[case].fields) n) ⊣ ((pattern.text ζ).whole case){by_place pattern.template.levels levels} := by
      rw [Meanings.call, is, listed_fits all] at typed
      exact (closed_inverted sane good function_ typed).1
    have lead : Template.leading (t := pattern.template) (count := pattern.cases[case].fields) (listed (parameters ++ fields)) = (listed parameters : Subst ζ ℓ (0 + pattern.params) n) := funext fun p => by
      have low : p.val < 0 + pattern.params := p.isLt
      change (parameters ++ fields)[p.val]?.getD .prop = parameters[p.val]?.getD .prop
      rw [List.getElem?_append_left (by omega)]
    have made_ := Template.cased_is (held := .prop) at_ sane good spoken fit fun is => absurd (holds.symm.trans is) nofun
    have made_ := (congrArg (fun ps => Defeq E Γ _ _ (Template.kind η (by_place pattern.template.levels levels) ps)) lead).mp made_
    have params := lead ▸ Template.leading_same fit
    have call_type : M.call pattern.type levels parameters = Template.called (pattern.text ζ) η (by_place _ levels) (listed parameters) := by rw [Meanings.call, type_, listed_fits (count := 0 + pattern.params) (by omega)]; rfl
    have made_' := Defeq.defeqDF (Template.called_is at_ spoken params).symm made_
    rw [call_is, call_type]; exact ⟨made_'.left, fit, made_'⟩
  have projection := fun apart place low {ℓ n : Nat} => fielded.type apart _ one place low (ℓ := ℓ) (n := n)
  have total : pattern.cases[case].fields + pattern.cases[case].holds.toNat = pattern.cases[case].fields := by rw [holds]; rfl
  -- a value of the type at these parameters
  have value_ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {parameters : List (Expr ζ ℓ n)} {e : Expr ζ ℓ n} (typed : E[Γ] ⊢ e : M.call pattern.type levels parameters) :
      levels.length = pattern.names.length ∧ E[Γ] ⊢ (listed parameters : Subst ζ ℓ (0 + pattern.params) n) ⊣ (pattern.text ζ).params{by_place pattern.template.levels levels} ∧ E[Γ] ⊢ e : Template.kind η (by_place pattern.template.levels levels) (listed parameters) ∧
        E[Γ] ⊢ M.call pattern.type levels parameters ≡ Template.kind η (by_place pattern.template.levels levels) (listed parameters) typ := by
    obtain ⟨_, lies⟩ := typed.regular
    obtain ⟨levels_, _, call_is, params, _⟩ := given_ good lies
    have is := Template.called_is (η := η) at_ spoken params
    rw [call_is] at typed ⊢
    exact ⟨levels_, params, .defeqDF is typed, .ofDefEq is⟩
  exact {
    ranks := fun _ _ _ _ _ typed is => by rw [typed.level_of zeroed declared.type_is gathered_ends is]; exact fun _ => rfl
    proof := fun zero _ _ _ good levels parameters l typed => by rw [(given_ good typed).2.2.2.2]; exact zero.meant _
    long := fun good _ _ _ typed => (given_ good typed).2.1
    case_ := fun good levels parameters fields A long count typed => (cased_ good long (count.trans total) typed).1
    field := fun {ℓ n Γ} good levels parameters fields place value A long count is typed => by
      have count : fields.length = pattern.cases[case].fields := count.trans total
      have long : parameters.length = pattern.params := long
      have low : place < pattern.cases[case].fields := by have := (List.getElem?_eq_some_iff.mp is).1; omega
      cases apart : pattern.above with
      | true => exact (untyped_is sane good (fielded.hidden apart _ _ ▸ typed)).elim
      | false =>
      have lone := lone apart
      have projection := fun place low {ℓ n : Nat} => projection apart place low (ℓ := ℓ) (n := n)
      rw [projection place low] at typed ⊢
      obtain ⟨_, of_⟩ := field_of sane good typed
      obtain ⟨of_, fit, made_⟩ := cased_ good long count of_
      have first := field_same sane good (e' := Template.made η (by_place pattern.template.levels levels) case (listed (parameters ++ fields)) .prop) (fun other => (of_.uniqTy sane good other).conv made_) typed
      have second := Template.field_computes (t := pattern.template) (case := case) (held := .prop) at_ sane good lone ⟨place, low⟩ fit
      have there : (listed (parameters ++ fields) : Subst ζ ℓ (0 + pattern.params + pattern.cases[case].fields) n) (Fin.natAdd (0 + pattern.params) ⟨place, low⟩) = value := by
        change (parameters ++ fields)[0 + pattern.params + place]?.getD .prop = value
        rw [List.getElem?_append_right (by omega), show 0 + pattern.params + place - parameters.length = place by rw [show parameters.length = pattern.params from long]; omega, is]; rfl
      have second := there ▸ second
      exact first.trans ((second.left.uniqTy sane good first.right).conv second)
    unfolds := fun {ℓ n Γ} good levels parameters e place T long typed unfolds => by
      obtain ⟨levels_, params, of_, _⟩ := value_ good typed
      have type_is : (pattern.case_type pattern.cases[case]).under pattern.params = Term.rest pattern.cases[case].fields pattern.cases[case].field (pattern.at_type pattern.cases[case].fields) pattern.cases[case].fields := by
        rw [case_type, under_gathered, ite_eq_right (c := pattern.cases[case].holds = true) (fun is => absurd (holds.symm.trans is) nofun), rest_gathered]
      change Unfolds E Γ _ _ 0 place (((pattern.case_type pattern.cases[case]).under pattern.params).meant M (by_name pattern.names levels) (fun _ => .prop) (put 0 parameters fun _ => .prop)) T at unfolds
      rw [type_is] at unfolds
      obtain ⟨low, is⟩ := Unfolds.is (done := 0) (fun domain more same => by
        have read_ := at_type_read (given_ := by_name pattern.names levels) (free := fun _ => .prop) read (after_params (part := fun done => M.projection pattern.type (done + 1) e) long pattern.cases[case].fields)
        rw [own_levels_is right.distinct levels_] at read_
        have := (Template.called_is (η := η) at_ spoken params)
        have this := (congrArg (fun e => Defeq E Γ e (Template.kind η (by_place pattern.template.levels levels) (listed parameters)) _) (read_.symm.trans same)).mp this
        exact Template.kind_never sane good (.ofDefEq this.symm)) (Nat.zero_add _) unfolds
      cases apart : pattern.above with
      | true => exact (hidden_unfolds sane right good long levels_ params ((right.single _ one).2 apart) low (right.above apart) unfolds).elim
      | false =>
      have lone := lone apart
      have projection := fun place low {ℓ n : Nat} => projection apart place low (ℓ := ℓ) (n := n)
      rw [projection place low]
      have there := Template.field_congruent (t := pattern.template) at_ sane lone case ⟨place, low⟩ params of_
      have same : T = (pattern.text ζ).taken_of (by_place pattern.template.levels levels) (listed parameters) case ⟨place, low⟩ e := by
        obtain ⟨_, loose, bare, _⟩ := right.said.fields _ (List.getElem_mem case.isLt) place low
        rw [is, Nat.zero_add]
        refine Eq.trans ?_ (Template.Text.taken_of_is (t := pattern.template) case ⟨place, low⟩).symm
        refine Eq.trans ?_ ((congrArg (Expr.subst _) (field_at (M := M) right.said levels_ case ⟨place, low⟩ (free := fun _ => .prop))).trans Term.meant_subst).symm
        refine Term.meant_congr (by simp [bare]) fun index below => ?_
        have reach : index < place + pattern.params := Nat.lt_of_lt_of_le below loose
        by_cases inner : index < place
        · rw [after_is, ite_eq_left inner]
          obtain ⟨before, rfl⟩ : ∃ before : Fin place, index = place - 1 - before := ⟨⟨place - 1 - index, by omega⟩, by simp only; omega⟩
          rw [show place - 1 - (place - 1 - before.val) = before by omega]
          refine Eq.trans (projection before (Nat.lt_trans before.isLt low) e) ?_
          refine Eq.symm ((congrArg (Expr.subst _) (Links.deeper_at before)).trans ?_)
          exact Fin.append_right _ _ before
        · obtain ⟨p, rfl⟩ : ∃ p : Fin pattern.params, index = place + (pattern.params - 1 - p) := ⟨⟨pattern.params - 1 - (index - place), by omega⟩, by simp only; omega⟩
          refine Eq.trans ?_ (congrArg (Expr.subst _) (Links.deeper_past.trans ((congrArg (Expr.wkN · place) (Links.deeper_at p)).trans (Expr.var_wkN _ _)))).symm
          exact (after_params long place p).trans (Fin.append_left _ _ (Fin.natAdd 0 p)).symm
      rw [same]; exact there.left
    eta := fun plain _ _ _ _ good levels parameters e long typed => by
      have apart := (right.plain plain).1
      have lone := lone apart
      have projection := fun place low {ℓ n : Nat} => projection apart place low (ℓ := ℓ) (n := n)
      obtain ⟨levels_, params, of_, same⟩ := value_ good typed
      have whole := same.symm.conv (Template.eta_cased (t := pattern.template) at_ sane good spoken lone case params of_)
      refine (congrArg (fun other => Defeq E _ e other _) ?_).mp whole
      change _ = M.call pattern.cases[case].id levels (parameters ++ (List.range (pattern.cases[case].fields + pattern.cases[case].holds.toNat)).map _)
      rw [total, Meanings.call, read.case_, ite_eq_left levels_]
      refine (ite_eq_right (c := pattern.template.holds case = true) (fun is => absurd (holds.symm.trans is) nofun)).trans (appList_fits (by rw [List.length_append, List.length_map, List.length_range, show parameters.length = pattern.params from long]; exact congrArg (· + _) (Nat.zero_add _).symm) fun v => ?_).symm
      induction v using Fin.addCases with
      | left p =>
        have low : p.val < parameters.length := by rw [show parameters.length = pattern.params from long]; exact Nat.lt_of_lt_of_eq p.isLt (Nat.zero_add _)
        refine Eq.trans (List.getElem?_append_left low) ?_
        refine (List.getElem?_eq_getElem low).trans (congrArg some ?_)
        rw [Fin.append_left, listed, List.getElem?_eq_getElem low]; rfl
      | right f =>
        have at_ : (Fin.natAdd (0 + pattern.params) f).val = parameters.length + f.val := by rw [Fin.val_natAdd, show parameters.length = pattern.params from long]; omega
        refine Eq.trans (congrArg (fun index => (parameters ++ _)[index]?) at_) ?_
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range (show f.val < pattern.cases[case].fields from f.isLt), Fin.append_right]
        exact congrArg some (projection f f.isLt e) }
include alone in
theorem type_stands (zeroed : world.Zeroed) : Stands E M world pattern.type :=
  stands_where (facts := pattern.facts) (declared.kinds type_among) (alone.shortcut _ type_among) (alone.text _ type_among)
    (fun _ known _ _ _ good _ _ typed => by cases declared.type_is.symm.trans known; exact (reads_long read.type sane good typed).1)
    (fun _ known _ levels long => by
      cases declared.type_is.symm.trans known
      rw [header_read right.said long, read.type, ite_eq_left long]
      exact Template.type_typed at_ (text_right sane right))
    (fun _ _ _ same => absurd same.symm right.type_apart.1)
    (fun _ _ _ known kind k of => absurd (of ▸ type_among) (alone.proofs _ _ _ known kind k))
    (fun _ known is => absurd is (alone.counts _ known _ type_among))
    (fun _ known => ⟨_, single_stands at_ sane right declared read fielded zeroed known⟩)
    (fielded.part _ type_among)
include alone in
/-- Every constant it declares stands. -/
theorem all_stand (zeroed : world.Zeroed) : ∀ id ∈ pattern.ids, Stands E M world id := fun id among => by
  obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
  simp only [added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at inside
  rcases inside with (rfl | ⟨shape, inside, rfl⟩) | rfl
  · exact type_stands at_ sane right declared alone read fielded zeroed
  · obtain ⟨place, low, rfl⟩ := List.getElem_of_mem inside
    exact case_stands at_ sane right declared alone read fielded ⟨place, low⟩
  · exact recursor_stands at_ sane right declared alone read fielded
end Pattern
/-- It is said in every environment alike. -/
def Pattern.declarable (pattern : Pattern) : Declarable := ⟨pattern.template.sig, fun ζ => (pattern.text ζ).block⟩
theorem Pattern.declarable_right {pattern : Pattern} (right : pattern.Right) : pattern.declarable.Right where
  well := fun _ sane => Template.Text.block_right (text_right sane right)
  still := fun {ζ ζ'} within => by
    have params : (pattern.text ζ).params.map within = (pattern.text ζ').params := by
      refine (Ctx.ofEntries_map _ within).trans (congrArg Ctx.ofEntries (funext fun place => ?_))
      obtain ⟨clear, _, bare, _⟩ := right.said.params place place.isLt
      refine (clear.meant_map (M' := nowhere)).trans (Term.meant_congr (by simp [bare]) fun index _ => congrFun deeper_map index)
    have fields : ∀ case place, ((pattern.text ζ).field case place).map within = (pattern.text ζ').field case place := fun case place => by
      obtain ⟨clear, _, bare, _⟩ := right.said.fields _ (List.getElem_mem case.isLt) place place.isLt
      exact (clear.meant_map (M' := nowhere)).trans (Term.meant_congr (by simp [bare]) fun index _ => (congrFun deeper_map index).trans (congrArg (fun bound => Links.deeper bound place index) deeper_map))
    change ((pattern.text ζ).block).map within = (pattern.text ζ').block
    simp only [Template.Text.block, Inductive.map, Ctor.map, Field.map]
    rw [params]
    congr 1
    · exact Chain.none_is
    · funext _ case; congr 1
      · funext place; exact congrArg (Metalean.Field.mk · _) (fields case place)
      · funext _; exact congrArg PosField.leaf Chain.none_is
      · exact Chain.none_is
#print axioms Pattern.all_stand
end Language.Kernel
