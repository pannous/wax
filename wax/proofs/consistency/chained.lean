/- Worlds with types whose cases hold nothing or one value of the type itself, types with parameters, equalities, texts and the counts' literals: an environment of MetaLean that declares them all, and that each of their constants stands there. -/
import links_stand
import patterns_laid
import texts
import equality_stands
namespace Language.Kernel
open Metalean

variable {world : World} {all : Dependences} {chains : List Links} {layers : List Layer} {equalities : List Equating} {links : Links}
/-! ### What the constants of such a type name -/

theorem Links.over_rests {function : Bool} {body : Term} {id : Int} (is : (links.over function body).rests world id) : links.motive.rests world id ∨ (∃ place, (links.minor place).rests world id) ∨ body.rests world id := by
  have folded : ∀ {places : List Nat}, (places.foldr (fun place body => (if function then Term.lambda else Term.pi) (links.minor place) body) body).rests world id → (∃ place, (links.minor place).rests world id) ∨ body.rests world id := fun {places} => by
    induction places with
    | nil => exact .inr
    | cons place rest ih => cases function <;> exact fun is => is.elim (fun is => .inl ⟨_, is⟩) ih
  cases function <;> exact is.imp_right folded
theorem Links.minor_rests {place : Nat} {id : Int} (is : (links.minor place).rests world id) : id ∈ links.ids := by
  unfold Links.minor at is
  split at is
  · next known =>
    obtain ⟨low, is_⟩ := List.getElem?_eq_some_iff.mp known
    have among := Links.case_among (links := links) ⟨place, low⟩
    simp only [Fin.getElem_fin, is_] at among
    simp only [Links.word, Term.rests, false_or, or_false] at is
    rcases is with rfl | rfl
    · exact Links.type_among
    · exact among
  · next known =>
    obtain ⟨low, is_⟩ := List.getElem?_eq_some_iff.mp known
    have among := Links.case_among (links := links) ⟨place, low⟩
    simp only [Fin.getElem_fin, is_] at among
    simp only [Links.word, Term.rests, false_or] at is
    exact is ▸ among
  · exact is.elim
theorem Links.motive_rests {id : Int} (is : links.motive.rests world id) : id ∈ links.ids := by
  simp only [Links.motive, Links.word, Term.rests, or_false] at is; exact is ▸ Links.type_among
theorem Links.case_type_rests {holds : Bool} {id : Int} (is : (links.case_type holds).rests world id) : id ∈ links.ids := by
  cases holds <;> simp only [Links.case_type, Links.word, Bool.false_eq_true, ↓reduceIte, Term.rests, or_self] at is <;> exact is ▸ Links.type_among
theorem Links.recursor_type_rests {id : Int} (is : links.recursor_type.rests world id) : id ∈ links.ids := by
  rcases Links.over_rests is with is | ⟨_, is⟩ | is
  · exact Links.motive_rests is
  · exact Links.minor_rests is
  · simp only [Links.word, Term.rests, or_false] at is; exact is ▸ Links.type_among
theorem Links.rule_rests {rule : Term} (among : rule ∈ links.facts.rules) {id : Int} (is : rule.rests world id) : id ∈ links.ids := by
  obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
  simp only [Links.facts, List.getElem_mapIdx, Links.rule] at is
  rcases Links.over_rests is with is | ⟨_, is⟩ | is
  · exact Links.motive_rests is
  · exact Links.minor_rests is
  · split at is
    · simp only [Links.word, Term.rests, false_or] at is
      rcases is with is | is
      · exact is ▸ Links.type_among
      · rcases Term.applied_rests.mp is with is | ⟨one, among, is⟩
        · exact is ▸ Links.recursor_among
        · simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at among
          rcases among with (rfl | ⟨_, _, rfl⟩) | rfl <;> exact is.elim
    · exact is.elim
/-- Each declaration is of one of these types, or stands by itself: so do the values among the layers. -/
theorem World.Linked.told (linked : world.Linked chains layers equalities) (lets : world.Lets (grounds chains layers equalities)) {id : Int} {declared : Declared} (known : world.declared id = some declared) :
    (∃ links ∈ chains, id ∈ links.ids) ∨ (∃ pattern, .types pattern ∈ layers ∧ id ∈ pattern.ids) ∨ (∃ equating ∈ equalities, id ∈ equating.ids) ∨ declared.Lone := by
  rcases lets _ _ known with (is | ⟨pattern | one, among, inside⟩ | is) | lone
  · exact .inl is
  · exact .inr (.inl ⟨pattern, among, inside⟩)
  · cases List.mem_singleton.mp inside
    obtain ⟨there, lone, _⟩ := linked.valued one among
    cases there.symm.trans known; exact .inr (.inr (.inr lone))
  · exact .inr (.inr (.inl is))
  · exact .inr (.inr (.inr lone))
theorem World.Linked.single (linked : world.Linked chains layers equalities) {id : Int} {single : Single} (known : world.single id = some single) : (∃ links ∈ chains, id = links.type ∧ ∃ case, links.cases = [(case, false)] ∧ single = ⟨0, case, 0, links.names, links.word links.type, links.plain⟩) ∨
    ∃ pattern, .types pattern ∈ layers ∧ ∃ case : pattern.Case, id = (pattern.kin case.1).type ∧ single = ⟨pattern.params, (pattern.shape case).id, (pattern.shape case).size, pattern.names, pattern.case_type case.1 (pattern.shape case), pattern.plain⟩ :=
  (linked.blocks id fun none_ => by simp [World.single, none_] at known).imp
    (fun ⟨links, among, same⟩ => ⟨links, among, same, Links.single_is (linked.stand _ among).2 (linked.stand _ among).1 (same ▸ known)⟩)
    fun other => other.elim (fun ⟨pattern, among, same⟩ => let ⟨s, same⟩ := Pattern.types_are same; let ⟨_, case, at_, _, is⟩ := Pattern.single_is (linked.patterned _ among).1 (linked.patterned _ among).2 s (same ▸ known); ⟨pattern, among, case, at_ ▸ same, is⟩)
      fun ⟨equating, among, same⟩ => by subst same; simp [World.single, (linked.equated _ among).2.block, Equating.block, Block.single] at known
theorem World.Linked.recursor (linked : world.Linked chains layers equalities) (lets : world.Lets (grounds chains layers equalities)) {id : Int} {declared : Declared} {facts : Recursor} (known : world.declared id = some declared) (kind : declared.kind = .recursor facts) :
    (∃ links ∈ chains, id = links.recursor ∧ facts = links.facts) ∨ (∃ pattern, .types pattern ∈ layers ∧ ∃ s : Fin pattern.kinds.length, id = (pattern.kin s).recursor ∧ facts = pattern.facts s (pattern.kin s)) ∨ ∃ equating ∈ equalities, id = equating.recursor ∧ facts = equating.facts := by
  rcases linked.told lets known with ⟨links, among, inside⟩ | ⟨pattern, among, inside⟩ | ⟨equating, among, inside⟩ | lone
  · rcases (linked.stand _ among).2.kinds inside _ known with ⟨is, _⟩ | ⟨_, _, is⟩ | ⟨is, rfl⟩
    · rw [kind] at is; cases is
    · rw [kind] at is; cases is
    · cases kind; exact .inl ⟨links, among, is, rfl⟩
  · rcases (linked.patterned _ among).2.kinds inside known with ⟨_, is⟩ | ⟨_, _, is⟩ | ⟨s, is, same⟩
    · rw [kind] at is; cases is
    · rw [kind] at is; cases is
    · cases kind.symm.trans same; exact .inr (.inl ⟨pattern, among, s, is, rfl⟩)
  · rcases (linked.equated _ among).2.kinds inside _ known with is | ⟨_, _, is⟩ | ⟨is, same⟩
    · rw [kind] at is; cases is
    · rw [kind] at is; cases is
    · cases kind.symm.trans same; exact .inr (.inr ⟨equating, among, is, rfl⟩)
  · exact absurd kind (lone.bare _)
/-- The constants of the counts are those of one of these types, and so are the truths. -/
theorem World.Linked.counts_ground (linked : world.Linked chains layers equalities) {counting : Counting} (known : world.counting = some counting) {id : Int} (is : counting.number.uses id ∨ counting.zero.uses id ∨ counting.successor.uses id) : grounds chains layers equalities id := by
  obtain ⟨links, among, zero, successor, _, _, _, number_, zero_, successor_, _⟩ := linked.counts _ known
  rw [number_, zero_, successor_] at is
  rcases is with rfl | rfl | rfl
  · exact .inl ⟨links, among, Links.type_among⟩
  · exact .inl ⟨links, among, Links.case_among zero⟩
  · exact .inl ⟨links, among, Links.case_among successor⟩
theorem World.Linked.truths_ground (linked : world.Linked chains layers equalities) {yes no : Term} (known : world.truths = some (yes, no)) {id : Int} (is : yes.rests world id ∨ no.rests world id) : grounds chains layers equalities id := by
  obtain ⟨links, among, one, two, _, _, _, rfl, rfl⟩ := linked.truths _ _ known
  rcases is with rfl | rfl
  · exact .inl ⟨links, among, Links.case_among one⟩
  · exact .inl ⟨links, among, Links.case_among two⟩
/-- No constant of these types is the type of the texts. -/
theorem World.Linked.text_apart (linked : world.Linked chains layers equalities) {id : Int} (is : world.text = some (.constant id [])) : ¬ grounds chains layers equalities id := fun inside => by
  obtain ⟨_, same, known, blockless⟩ := linked.texts _ is
  cases same
  rcases inside with ⟨links, among, inside⟩ | ⟨pattern | one, among, inside⟩ | ⟨equating, among, inside⟩
  · have stands := (linked.stand _ among).2
    rcases stands.kinds inside _ known with ⟨_, rfl⟩ | ⟨_, _, is⟩ | ⟨_, is⟩
    · rw [stands.block] at blockless; cases blockless
    · cases is
    · cases congrArg Declared.kind is
  · obtain ⟨_, stands⟩ := linked.patterned _ among
    rcases stands.kinds inside known with ⟨type, _⟩ | ⟨_, _, is⟩ | ⟨_, _, is⟩
    · rw [stands.block _ type] at blockless; cases blockless
    · cases is
    · cases is
  · cases List.mem_singleton.mp inside
    obtain ⟨there, _, kind⟩ := linked.valued one among
    rw [Option.some.inj (there.symm.trans known)] at kind; rcases kind with kind | kind <;> cases kind
  · have stands := (linked.equated _ among).2
    simp only [Equating.ids, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · rw [stands.block] at blockless; cases blockless
    · cases stands.case_is.symm.trans known
    · cases stands.recursor_is.symm.trans known
theorem World.Linked.zeroed (linked : world.Linked chains layers equalities) : world.Zeroed := fun _ known => let ⟨_, _, _, _, _, _, _, _, zero, _⟩ := linked.counts _ known; ⟨_, zero⟩
theorem apart_places (apart : chains.Pairwise fun one other => ∀ id ∈ one.ids, id ∉ other.ids) {one other : Fin chains.length} {id : Int} (first : id ∈ chains[one].ids) (second : id ∈ chains[other].ids) : one = other := by
  rcases Nat.lt_trichotomy one other with low | same | low
  · exact absurd second (List.pairwise_iff_getElem.mp apart _ _ one.isLt other.isLt low _ first)
  · exact Fin.ext same
  · exact absurd first (List.pairwise_iff_getElem.mp apart _ _ other.isLt one.isLt low _ second)
/-- Two of these types that share a constant are one. -/
theorem World.Linked.once (linked : world.Linked chains layers equalities) {one other : Links} (among : one ∈ chains) (among' : other ∈ chains) {id : Int} (inside : id ∈ one.ids) (inside' : id ∈ other.ids) : one = other := by
  obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
  obtain ⟨place', low', rfl⟩ := List.getElem_of_mem among'
  cases apart_places linked.apart (one := ⟨place, low⟩) (other := ⟨place', low'⟩) inside inside'; rfl
theorem World.Linked.once_patterned (linked : world.Linked chains layers equalities) {one other : Pattern} (among : .types one ∈ layers) (among' : .types other ∈ layers) {id : Int} (inside : id ∈ one.ids) (inside' : id ∈ other.ids) : one = other := by
  cases linked.laid.once _ among _ among' id inside inside'; rfl
theorem World.Linked.once_equated (linked : world.Linked chains layers equalities) {one other : Equating} (among : one ∈ equalities) (among' : other ∈ equalities) {id : Int} (inside : id ∈ one.ids) (inside' : id ∈ other.ids) : one = other := by
  by_contra not
  obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
  obtain ⟨place', low', rfl⟩ := List.getElem_of_mem among'
  rcases Nat.lt_trichotomy place place' with less | same | less
  · exact List.pairwise_iff_getElem.mp linked.equalities_apart _ _ low low' less _ inside inside'
  · subst same; exact not rfl
  · exact List.pairwise_iff_getElem.mp linked.equalities_apart _ _ low' low less _ inside' inside
theorem World.Linked.zero_apart (linked : world.Linked chains layers equalities) (among : links ∈ chains) : ∀ counting, world.counting = some counting → ∀ levels, counting.zero ≠ .constant links.type levels := fun _ known _ same => by
  obtain ⟨other, among', zero, _, _, _, _, _, zero_, _⟩ := linked.counts _ known
  rw [zero_] at same
  injection same with same
  obtain rfl := linked.once among among' Links.type_among (same ▸ Links.case_among zero)
  exact (linked.stand _ among).1.type_apart.2 zero same
theorem names_own {names : List String} {name : String} (is : name ∈ (names.map Level.parameter).flatMap Level.parameters) : name ∈ names := by simpa [Level.parameters] using is
theorem Links.names_levels {name : String} (is : name ∈ links.names) : name ∈ links.levels := by unfold Links.levels; split <;> simp [is]
theorem Links.into_own {name : String} (is : name ∈ links.into.parameters) : name ∈ links.levels := by
  unfold Links.into at is; unfold Links.levels
  split at is
  · next anywhere => rw [ite_eq_left anywhere]; simp only [Level.parameters, List.mem_singleton] at is; simp [is]
  · cases is
theorem Links.over_own {function : Bool} {body : Term} (own : ∀ name ∈ body.parameters, name ∈ links.levels) : ∀ name ∈ (links.over function body).parameters, name ∈ links.levels := fun name is => by
  have motive : ∀ name ∈ links.motive.parameters, name ∈ links.levels := fun name is => by
    simp only [Links.motive, Links.word, Term.parameters, List.mem_append] at is
    exact is.elim (fun is => Links.names_levels (names_own is)) Links.into_own
  have minor : ∀ place, ∀ name ∈ (links.minor place).parameters, name ∈ links.levels := fun place name is => by
    unfold Links.minor at is
    split at is
    · simp only [Links.word, Term.parameters, List.mem_append, List.not_mem_nil, false_or, or_false] at is
      exact Links.names_levels (is.elim names_own names_own)
    · simp only [Links.word, Term.parameters, List.mem_append, List.not_mem_nil, false_or] at is
      exact Links.names_levels (names_own is)
    · simp [Term.parameters, Level.parameters] at is
  have folded : ∀ {places : List Nat}, ∀ name ∈ (places.foldr (fun place body => (if function then Term.lambda else Term.pi) (links.minor place) body) body).parameters, name ∈ links.levels := fun {places} => by
    induction places with
    | nil => exact own
    | cons place rest ih => cases function <;> exact fun name is => (List.mem_append.mp is).elim (minor _ _) (ih _)
  cases function <;> exact (List.mem_append.mp is).elim (motive _) (folded _)
theorem Links.recursor_type_own : ∀ name ∈ links.recursor_type.parameters, name ∈ links.levels := Links.over_own fun name is => by
  simp only [Links.word, Term.parameters, List.mem_append, List.not_mem_nil, or_false] at is; exact Links.names_levels (names_own is)
theorem Links.rule_own {rule : Term} (among : rule ∈ links.facts.rules) : ∀ name ∈ rule.parameters, name ∈ links.levels := by
  obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
  simp only [Links.facts, List.getElem_mapIdx, Links.rule]
  have given_ : ∀ {arguments : List Term} {f : Term} {name : String}, name ∈ (f.applied arguments).parameters → name ∈ f.parameters ∨ ∃ one ∈ arguments, name ∈ one.parameters := fun {arguments} => by
    induction arguments with
    | nil => exact fun is => .inl is
    | cons one rest ih => intro f name is; rcases ih (f := .apply f one) is with is | ⟨other, among, is⟩
                          · exact (List.mem_append.mp is).imp id fun is => ⟨one, List.mem_cons_self, is⟩
                          · exact .inr ⟨other, List.mem_cons_of_mem _ among, is⟩
  refine Links.over_own fun name is => ?_
  split at is
  · simp only [Links.word, Term.parameters, List.mem_append, List.not_mem_nil, false_or] at is
    rcases is with is | is
    · exact Links.names_levels (names_own is)
    · rcases given_ is with is | ⟨one, among, is⟩
      · exact names_own is
      · simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at among
        rcases among with (rfl | ⟨_, _, rfl⟩) | rfl <;> cases is
  · cases is
theorem World.Linked.owned (linked : world.Linked chains layers equalities) (lets : world.Lets (grounds chains layers equalities)) : world.Owned where
  types := fun id declared known => by
    rcases linked.told lets known with ⟨links, among, inside⟩ | ⟨pattern, among, inside⟩ | ⟨equating, among, inside⟩ | lone
    · obtain ⟨entry, there, rfl⟩ := List.mem_map.mp inside
      cases ((linked.stand _ among).2.each _ there).symm.trans known
      simp only [Links.added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at there
      rcases there with (rfl | ⟨case, _, rfl⟩) | rfl
      · exact (linked.stand _ among).1.own
      · intro name is
        cases holds : case.2 <;> simp only [Links.case_type, holds, Bool.false_eq_true, ↓reduceIte, Links.word, Term.parameters, List.mem_append, or_self] at is <;> exact names_own is
      · exact Links.recursor_type_own
    · exact Pattern.declared_owns (linked.patterned _ among).1 (linked.patterned _ among).2 inside known
    · exact Equating.type_own (linked.equated _ among).2 inside known
    · exact lone.type
  values := fun id declared value known kind => by
    rcases linked.told lets known with ⟨links, among, inside⟩ | ⟨pattern, among, inside⟩ | ⟨equating, among, inside⟩ | lone
    · rcases (linked.stand _ among).2.kinds inside _ known with ⟨is, _⟩ | ⟨_, _, is⟩ | ⟨_, rfl⟩ <;> first | (rw [kind] at is; cases is) | cases kind
    · rcases (linked.patterned _ among).2.kinds inside known with ⟨_, is⟩ | ⟨_, _, is⟩ | ⟨_, _, is⟩ <;> (rw [kind] at is; cases is)
    · rcases (linked.equated _ among).2.kinds inside _ known with is | ⟨_, _, is⟩ | ⟨_, is⟩ <;> (rw [kind] at is; cases is)
    · exact lone.value _ kind
  rules := fun _ declared _ known kind rule among' => by
    rcases linked.recursor lets known kind with ⟨links, among, is, rfl⟩ | ⟨pattern, among, s, is, rfl⟩ | ⟨equating, among, is, rfl⟩ <;> subst is
    · cases (linked.stand _ among).2.recursor_is.symm.trans known; exact Links.rule_own among'
    · cases ((linked.patterned _ among).2.recursor_is s).symm.trans known; exact Pattern.rule_owns (linked.patterned _ among).1.said s among'
    · cases (linked.equated _ among).2.recursor_is.symm.trans known; exact Equating.rule_own among'
  counting := fun _ known => by
    obtain ⟨_, _, _, _, _, _, _, number_, zero_, successor_, truths⟩ := linked.counts _ known
    obtain ⟨_, _, _, _, _, _, _, yes_, no_⟩ := linked.truths _ _ truths
    exact ⟨⟨_, _, _, number_, zero_, successor_⟩, by rw [yes_]; rfl, by rw [no_]; rfl⟩
  signs := fun _ _ known => by obtain ⟨_, _, rfl, rfl⟩ := linked.signs _ _ known; exact ⟨rfl, rfl⟩
  truths := fun _ _ known => by obtain ⟨_, _, _, _, _, _, _, rfl, rfl⟩ := linked.truths _ _ known; exact ⟨rfl, rfl⟩
  text := fun _ known => let ⟨id, is, _⟩ := linked.texts _ known; ⟨id, is⟩
  singles := fun _ _ known => by
    rcases linked.single known with ⟨links, _, _, _, _, rfl⟩ | ⟨pattern, among, case, _, rfl⟩
    · exact fun _ => names_own
    · exact Pattern.case_type_owns (linked.patterned _ among).1.said case

/-! ### What they are read as -/

variable {ζ : Sigs}
open Classical in
/-- A constant of such a type, read as MetaLean's. -/
noncomputable def Links.reading (links : Links) (η : Head ζ (.inductive links.chain.sig)) (id : Int) {ℓ : Nat} (levels : List (Metalean.Level ℓ)) : Expr ζ ℓ 0 :=
  if id = links.type then if levels.length = links.names.length then Chain.kind η (by_place _ levels) else untyped
  else if id = links.recursor then if levels.length = links.levels.length then Chain.recursor η (by_place _ (links.inner_levels levels)) (links.inner_into levels) else untyped
  else if case : ∃ place : Fin links.cases.length, links.cases[place].1 = id then if levels.length = links.names.length then Chain.word η (by_place _ levels) case.choose else untyped
  else untyped
theorem Links.Right.once (right : links.Right) {one other : Fin links.cases.length} (same : links.cases[one].1 = links.cases[other].1) : one = other ∧ links.cases[one].1 ≠ links.recursor := by
  have := right.apart
  simp only [Links.ids, Links.added, List.map_cons, List.map_append, List.map_map, List.cons_append, List.nodup_cons, List.nodup_append, List.map_nil] at this
  refine ⟨Fin.ext ((List.Nodup.getElem_inj this.2.1 (hi := by simp) (hj := by simp)).mp (by simpa using same)), this.2.2.2 _ (List.mem_map.mpr ⟨_, List.getElem_mem one.isLt, rfl⟩) _ (by simp)⟩
theorem Links.reading_is (right : links.Right) {η : Head ζ (.inductive links.chain.sig)} {M : Meanings ζ} (constants : ∀ id ∈ links.ids, ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = links.reading η id levels) (projection : ∀ id ∈ links.ids, ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped) : links.Read M η where
  type := fun levels => (constants _ Links.type_among levels).trans (ite_eq_left rfl)
  case_ := fun place _ levels => by
    have some_ : ∃ other : Fin links.cases.length, links.cases[other].1 = links.cases[place].1 := ⟨place, rfl⟩
    rw [constants _ (Links.case_among place), Links.reading, ite_eq_right (right.type_apart.2 place), ite_eq_right (right.once rfl).2, dite_eq_left some_, (right.once some_.choose_spec).1]
  recursor := fun levels => by rw [constants _ Links.recursor_among, Links.reading, ite_eq_right right.type_apart.1, ite_eq_left rfl]
  projection := projection
/-- What the words that are of no such type are read as: the type of the texts, a text, what joins and compares them, and the counts. -/
structure Others (ζ : Sigs) where
  texts : {ℓ : Nat} → Expr ζ ℓ 0
  text : String → {ℓ : Nat} → Expr ζ ℓ 0
  operation : Texts → {ℓ : Nat} → Expr ζ ℓ 0
  number : Nat → {ℓ : Nat} → Expr ζ ℓ 0
open Classical in
/-- Each constant of the types without parameters and of the equalities read by the type it belongs to, and the others so. -/
noncomputable def readings (world : World) (chains : List Links) (heads : (place : Fin chains.length) → Head ζ (.inductive chains[place].chain.sig)) (equalities : List Equating) (same : Head ζ (.inductive Eq.sig)) (others : Others ζ) : Meanings ζ where
  constant id _ levels := if own : ∃ place : Fin chains.length, id ∈ chains[place].ids then chains[own.choose].reading (heads own.choose) id levels
    else if own : ∃ equating ∈ equalities, id ∈ equating.ids then own.choose.reading same id levels
    else if operates : ∃ operation declared, world.declared id = some declared ∧ declared.kind = .texts operation ∧ levels.length = declared.levels.length then others.operation operates.choose
    else if world.text = some (.constant id []) ∧ levels.length = 0 then others.texts else untyped
  number count _ := others.number count
  text value _ := others.text value
  projection _ _ _ _ _ := untyped
  projection_subst := by intros; simp [untyped, Expr.subst]
variable {same : Head ζ (.inductive Eq.sig)} {others : Others ζ} {heads : (place : Fin chains.length) → Head ζ (.inductive chains[place].chain.sig)}
theorem readings_own (linked : world.Linked chains layers equalities) {place : Fin chains.length} {id : Int} (inside : id ∈ chains[place].ids) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} : (readings world chains heads equalities same others).constant id levels = chains[place].reading (heads place) id levels := by
  have own : ∃ place : Fin chains.length, id ∈ chains[place].ids := ⟨place, inside⟩
  refine (dite_eq_left own).trans ?_
  exact congrArg (fun place : Fin chains.length => chains[place].reading (heads place) id levels) (apart_places linked.apart own.choose_spec inside)
theorem readings_equating (linked : world.Linked chains layers equalities) {equating : Equating} (among : equating ∈ equalities) {id : Int} (inside : id ∈ equating.ids) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} : (readings world chains heads equalities same others).constant id levels = equating.reading same id levels := by
  have own : ∃ equating ∈ equalities, id ∈ equating.ids := ⟨equating, among, inside⟩
  refine (dite_eq_right fun ⟨place, inside'⟩ => linked.beside _ among _ inside (.inl ⟨_, List.getElem_mem place.isLt, inside'⟩)).trans ((dite_eq_left own).trans ?_)
  rw [linked.once_equated own.choose_spec.1 among own.choose_spec.2 inside]
open Classical in
/-- What is of no such type is read by none. -/
theorem readings_apart {id : Int} (apart : ¬ grounds chains [] equalities id) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} {rest : Expr ζ ℓ 0} (is : (if operates : ∃ operation declared, world.declared id = some declared ∧ declared.kind = .texts operation ∧ levels.length = declared.levels.length then others.operation operates.choose
    else if world.text = some (.constant id []) ∧ levels.length = 0 then others.texts else untyped) = rest) : (readings world chains heads equalities same others).constant id levels = rest :=
  (dite_eq_right fun ⟨place, inside⟩ => apart (.inl ⟨_, List.getElem_mem place.isLt, inside⟩)).trans ((dite_eq_right fun ⟨_, among, inside⟩ => apart (.inr (.inr ⟨_, among, inside⟩))).trans is)
theorem readings_operation {id : Int} (apart : ¬ grounds chains [] equalities id) {declared : Declared} {operation : Texts} (known : world.declared id = some declared) (kind : declared.kind = .texts operation) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} (long : levels.length = declared.levels.length) :
    (readings world chains heads equalities same others).constant id levels = others.operation operation := by
  have operates : ∃ operation declared, world.declared id = some declared ∧ declared.kind = .texts operation ∧ levels.length = declared.levels.length := ⟨_, _, known, kind, long⟩
  refine readings_apart apart ((dite_eq_left operates).trans (congrArg (others.operation ·) ?_))
  obtain ⟨_, known', kind', _⟩ := operates.choose_spec
  cases known.symm.trans known'; exact Kind.texts.inj (kind'.symm.trans kind)
theorem readings_none {id : Int} (apart : ¬ grounds chains [] equalities id) (untold : world.text ≠ some (.constant id [])) {declared : Declared} (known : world.declared id = some declared) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} (short : levels.length ≠ declared.levels.length) :
    (readings world chains heads equalities same others).constant id levels = untyped :=
  readings_apart apart ((dite_eq_right fun ⟨_, _, known', _, long⟩ => short (by cases known.symm.trans known'; exact long)).trans (ite_eq_right fun is => untold is.1))
theorem readings_text (linked : world.Linked chains layers equalities) {id : Int} (is : world.text = some (.constant id [])) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} : (readings world chains heads equalities same others).constant id levels = if levels.length = 0 then others.texts else untyped := by
  obtain ⟨_, same, known, _⟩ := linked.texts _ is
  cases same
  refine readings_apart (fun inside => linked.text_apart is (inside.imp_right fun is => is.imp_left fun ⟨_, none_, _⟩ => nomatch none_)) ((dite_eq_right fun ⟨_, _, known', kind, _⟩ => by cases known.symm.trans known'; cases kind).trans ?_)
  simp [is]

/-! ### The words that are of no such type -/

/-- A literal is its first case, or its second around the literal before it. -/
theorem numbers_read (linked : world.Linked chains layers equalities) : ∃ number : Nat → {ℓ : Nat} → Expr ζ ℓ 0, (world.counting = none → ∀ count {ℓ : Nat}, (number count : Expr ζ ℓ 0) = untyped) ∧ ∀ counting, world.counting = some counting → ∃ (place : Fin chains.length) (zero successor : Fin chains[place].cases.length),
    chains[place].names = [] ∧ chains[place].cases[zero].2 = false ∧ chains[place].cases[successor].2 = true ∧ counting.number = .constant chains[place].type [] ∧ counting.zero = .constant chains[place].cases[zero].1 [] ∧ counting.successor = .constant chains[place].cases[successor].1 [] ∧
      ∀ {ℓ : Nat}, (number 0 : Expr ζ ℓ 0) = Chain.word (heads place) (by_place _ []) zero ∧ ∀ count, (number (count + 1) : Expr ζ ℓ 0) = .app (Chain.word (heads place) (by_place _ []) successor) (number count) := by
  cases is : world.counting with
  | none => exact ⟨fun _ => untyped, fun _ _ {_} => rfl, nofun⟩
  | some counting =>
    obtain ⟨links, among, zero, successor, names, holds, holds', number_, zero_, successor_, _⟩ := linked.counts _ is
    obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
    refine ⟨fun count {_} => count.rec (Chain.word (heads ⟨place, low⟩) (by_place _ []) zero) fun _ before => .app (Chain.word (heads ⟨place, low⟩) (by_place _ []) successor) before, nofun, fun _ same => ?_⟩
    cases same
    exact ⟨⟨place, low⟩, zero, successor, names, holds, holds', number_, zero_, successor_, rfl, fun _ => rfl⟩
/-- Whether two texts are the same, told by these two cases. -/
def comparison (η : Head ζ (.inductive (Chain.lettered letters).sig)) (truth : Head ζ (.inductive links.chain.sig)) (yes no : Fin links.chain.cases) {ℓ n : Nat} : Expr ζ ℓ n :=
  Chain.comparing η (links.chain.level{(by_place _ [] : Fin links.chain.levels → Metalean.Level ℓ)}) (Chain.kind truth (by_place _ [])) (Chain.word truth (by_place _ []) yes) (Chain.word truth (by_place _ []) no)
theorem comparison_closed {truth : Head ζ (.inductive links.chain.sig)} {yes no : Fin links.chain.cases} {ℓ n : Nat} {η : Head ζ (.inductive (Chain.lettered letters).sig)} : (comparison η truth yes no : Expr ζ ℓ 0).wkClosed = (comparison η truth yes no : Expr ζ ℓ n) := by
  rw [← Expr.subst_closed _ (fun v => v.elim0), comparison, Chain.comparing_subst, Chain.kind_subst, Chain.word_subst, Chain.word_subst]; rfl
/-- Without level parameters a word of such a type is a constant alone. -/
theorem Links.word_bare (names : links.names = []) {id : Int} : Term.constant id [] = links.word id := by rw [Links.word, names]; rfl
theorem Links.levels_bare (names : links.names = []) {ℓ : Nat} {given_ : String → Metalean.Level ℓ} : links.own_levels given_ = [] := by simp [Links.own_levels, names]
/-- What joins two texts, and what compares them with the truths of the world. -/
theorem operations_read (linked : world.Linked chains layers equalities) (η : Head ζ (.inductive (Chain.lettered letters).sig)) : ∃ operation : Texts → {ℓ : Nat} → Expr ζ ℓ 0, (∀ {ℓ : Nat}, (operation .joined : Expr ζ ℓ 0) = Chain.joining η) ∧ (world.truths = none → ∀ {ℓ : Nat}, (operation .equal : Expr ζ ℓ 0) = Chain.joining η) ∧ ∀ yes no, world.truths = some (yes, no) → ∃ (place : Fin chains.length) (one two : Fin chains[place].cases.length),
    chains[place].names = [] ∧ chains[place].cases[one].2 = false ∧ chains[place].cases[two].2 = false ∧ yes = .constant chains[place].cases[one].1 [] ∧ no = .constant chains[place].cases[two].1 [] ∧
      ∀ {ℓ : Nat}, (operation .equal : Expr ζ ℓ 0) = comparison η (heads place) one two := by
  cases is : world.truths with
  | none => exact ⟨fun _ {_} => Chain.joining η, rfl, fun _ {_} => rfl, nofun⟩
  | some both =>
    obtain ⟨links, among, one, two, names, holds, holds', yes_, no_⟩ := linked.truths _ _ is
    obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
    refine ⟨fun what {_} => match what with | .joined => Chain.joining η | .equal => comparison η (heads ⟨place, low⟩) one two, rfl, nofun, fun _ _ same => ?_⟩
    cases same
    exact ⟨⟨place, low⟩, one, two, names, holds, holds', yes_, no_, rfl⟩
/-- The type of the texts stands. -/
theorem text_stands {E : Env ζ} (sane : E ⊢ ok) (linked : world.Linked chains layers equalities) (lets : world.Lets (grounds chains layers equalities)) {η : Head ζ (.inductive (Chain.lettered letters).sig)} (at_ : (E.get η).block = (Chain.lettered letters).block ζ) {M : Meanings ζ} {id : Int} (is : world.text = some (.constant id []))
    (constant : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = if levels.length = 0 then Chain.texts η else untyped) (text : ∀ value {ℓ : Nat}, (M.text value : Expr ζ ℓ 0) = Chain.spelled η (letters_of value)) (projection : ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped) : Stands ℓ E M world id := by
  obtain ⟨_, same, known, blockless⟩ := linked.texts _ is
  cases same
  have apart := linked.text_apart is
  have only {other : Declared} (is : world.declared id = some other) : other = ⟨[], .sort (.successor .zero), .postulate⟩ := Option.some.inj (is.symm.trans known)
  have never {other : Declared} {Any : Prop} (is : world.declared id = some other) (kind : other.kind ≠ .postulate) : Any := absurd (congrArg Declared.kind (only is)) kind
  exact {
    long := fun other is _ _ good levels _ typed => by
      cases only is
      by_contra short
      rw [constant, ite_eq_right (show ¬ levels.length = 0 from short), Links.untyped_closed] at typed; exact untyped_is sane good typed
    type := fun other is levels long => by
      cases only is
      rw [constant, ite_eq_left (show levels.length = 0 from long)]; exact Chain.texts_typed at_
    value := fun _ _ is kind => never is (by simp [kind])
    iota := fun _ _ is kind => never is (by simp [kind])
    proofs := fun _ _ _ known kind _ of => by
      rcases linked.recursor lets known kind with ⟨links, among, _, rfl⟩ | ⟨pattern, among, s, _, rfl⟩ | ⟨equating, among, _, rfl⟩
      · exact absurd (.inl ⟨links, among, by rw [← of]; exact Links.type_among⟩) apart
      · exact absurd (.inr (.inl ⟨.types pattern, among, by rw [← of]; exact Pattern.type_among s⟩)) apart
      · exact absurd (.inr (.inr ⟨equating, among, by rw [← of]; exact Equating.type_among⟩)) apart
    quotient := fun _ _ _ is kind => never is (by simp [kind])
    joined := fun _ is kind => never is (by simp [kind])
    compared := fun _ _ _ is kind => never is (by simp [kind])
    shortcut := fun _ _ known => absurd known (linked.shortcuts _ _)
    counts := fun _ known is => absurd (linked.counts_ground known (.inl (by rw [is]; rfl))) apart
    texts := fun _ _ value => by
      rw [text, Term.means, Term.meant, List.map_nil, constant]; exact Chain.spelled_typed at_ sane .nil
    single := fun _ known => by simp [World.single, blockless] at known
    part := fun field => .inl (projection field) }

variable {E : Env ζ} {M : Meanings ζ} {ℓ n : Nat} {η : Head ζ (.inductive (Chain.lettered letters).sig)}
/-- An expression each weakening of which is itself. -/
theorem closed_is {e : {n : Nat} → Expr ζ ℓ n} (still : ∀ {n m : Nat} {σ : Subst ζ ℓ n m}, (e (n := n)).subst σ = e) : (e (n := 0)).wkClosed = e (n := n) := by rw [← Expr.subst_closed _ (fun v => v.elim0)]; exact still
/-- What joins and compares texts does so in MetaLean. -/
theorem operated (sane : E ⊢ ok) (linked : world.Linked chains layers equalities) (at_ : (E.get η).block = (Chain.lettered letters).block ζ) (each : ∀ place, (E.get (heads place)).block = chains[place].chain.block ζ) (read : ∀ place : Fin chains.length, chains[place].Read M (heads place)) {operation : Texts → {ℓ : Nat} → Expr ζ ℓ 0}
    (joins : ∀ {ℓ : Nat}, (operation .joined : Expr ζ ℓ 0) = Chain.joining η)
    (compares : ∀ yes no, world.truths = some (yes, no) → ∃ (place : Fin chains.length) (one two : Fin chains[place].cases.length), chains[place].names = [] ∧ chains[place].cases[one].2 = false ∧ chains[place].cases[two].2 = false ∧ yes = .constant chains[place].cases[one].1 [] ∧ no = .constant chains[place].cases[two].1 [] ∧
      ∀ {ℓ : Nat}, (operation .equal : Expr ζ ℓ 0) = comparison η (heads place) one two)
    (texts : ∀ id, world.text = some (.constant id []) → ∀ {ℓ : Nat}, (M.constant id [] : Expr ζ ℓ 0) = Chain.texts η) (text : ∀ value {ℓ : Nat}, (M.text value : Expr ζ ℓ 0) = Chain.spelled η (letters_of value))
    {id : Int} {declared : Declared} {what : Texts} (constant : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = if levels.length = declared.levels.length then operation what else untyped) : Operated E M world id declared what := by
  have text_ := fun {ℓ n : Nat} value => (congrArg (Expr.wkClosed (n := n)) (text value (ℓ := ℓ))).trans (closed_is (e := Chain.spelled η (letters_of value)) Chain.spelled_subst)
  have joining_ := fun {ℓ n : Nat} => (congrArg (Expr.wkClosed (n := n)) (joins (ℓ := ℓ))).trans (closed_is (e := Chain.joining η) Chain.joining_subst)
  have conversion {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b A B : Expr ζ ℓ n} (good : E[Γ] ⊢ ok) (typed : E[Γ] ⊢ a : A) (is : E[Γ] ⊢ a ≡ b : B) : E[Γ] ⊢ a ≡ b : A := (is.left.uniqTy sane good typed).conv is
  have levels_ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {levels : List (Metalean.Level ℓ)} {arguments : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (good : E[Γ] ⊢ ok) (typed : E[Γ] ⊢ M.call id levels arguments : A) : levels.length = declared.levels.length := by
    by_contra short
    obtain ⟨_, head⟩ := appList_head typed
    rw [constant, ite_eq_right short, Links.untyped_closed] at head; exact untyped_is sane good head
  -- the truths, in each context
  have truths_ {yes no : Term} (known : world.truths = some (yes, no)) : ∃ (place : Fin chains.length) (one two : Fin chains[place].cases.length), chains[place].names = [] ∧ chains[place].cases[one].2 = false ∧ yes = .constant chains[place].cases[one].1 [] ∧ no = .constant chains[place].cases[two].1 [] ∧ (∀ {ℓ n : Nat}, (operation .equal : Expr ζ ℓ 0).wkClosed = (comparison η (heads place) one two : Expr ζ ℓ n)) ∧
      ∀ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → E[Γ] ⊢ Chain.word (heads place) (by_place _ []) one : Chain.kind (heads place) (by_place _ []) ∧ E[Γ] ⊢ Chain.word (heads place) (by_place _ []) two : Chain.kind (heads place) (by_place _ []) := by
    obtain ⟨place, one, two, names, holds, holds', yes_, no_, is⟩ := compares _ _ known
    refine ⟨place, one, two, names, holds, yes_, no_, fun {ℓ n} => (congrArg (Expr.wkClosed (n := n)) (is (ℓ := ℓ))).trans comparison_closed, fun good => ?_⟩
    have a := Chain.word_typed (levels := by_place _ []) (each place) sane good one
    have b := Chain.word_typed (levels := by_place _ []) (each place) sane good two
    rw [ite_eq_right (by rw [show chains[place].chain.holds one = false from holds]; decide)] at a
    rw [ite_eq_right (by rw [show chains[place].chain.holds two = false from holds']; decide)] at b
    exact ⟨a, b⟩
  exact {
    none_ := fun levels short => by rw [constant, ite_eq_right short]
    type := fun type truth text_is truth_is ℓ levels long => by
      obtain ⟨tid, rfl, _⟩ := linked.texts _ text_is
      have texts_ := fun {n : Nat} {ℓ : Nat} => (congrArg (Expr.wkClosed (n := n)) (texts _ text_is (ℓ := ℓ))).trans (closed_is (e := Chain.texts η) Chain.texts_subst)
      rw [constant, ite_eq_left long]
      cases what with
      | joined =>
        rw [joins]
        have := Chain.joining_typed (ℓ := ℓ) (Γ := #t[]) at_ sane .nil
        rw [arrow_is, Chain.texts_wk, Chain.texts_wk] at this
        rw [show (Texts.type .joined (.constant tid []) truth).means M (by_name declared.levels levels) (fun _ => .prop) = _ from congrArg₂ Expr.forallE texts_ (congrArg₂ Expr.forallE texts_ texts_)]
        exact this
      | equal =>
        obtain ⟨yes_id, no, _, truths, there⟩ := truth_is
        obtain ⟨place, one, two, names, holds, same, _, is, both⟩ := truths_ truths
        injection same with same
        subst same
        have known := (linked.stand _ (List.getElem_mem place.isLt)).2.case_is one
        have truth_ : truth = chains[place].word chains[place].type := (congrArg Declared.type (Option.some.inj (there.symm.trans known))).trans (congrArg chains[place].case_type holds)
        have := Chain.comparing_typed (ℓ := ℓ) (Γ := #t[]) at_ sane (Chain.kind_typed (each place)) (both .nil).1 (both .nil).2 .nil
        rw [show (operation .equal : Expr ζ _ 0) = comparison η (heads place) one two from is (n := 0)]
        rw [arrow_is, Chain.texts_wk, Chain.kind_wk, Chain.kind_wk] at this
        rw [truth_]
        rw [show (Texts.type .equal (.constant tid []) (chains[place].word chains[place].type)).means M (by_name declared.levels levels) (fun _ => .prop) = _ from
          congrArg₂ Expr.forallE texts_ (congrArg₂ Expr.forallE texts_ ((read place).type_word.trans (by rw [Links.levels_bare names])))]
        exact this
    joined := fun is _ _ _ good levels one other A typed => by
      subst is
      have long := levels_ good typed
      refine conversion good typed (B := Chain.texts η) ?_
      rw [Meanings.call, constant, ite_eq_left long, joining_, text_, text_, text_, letters_joined]
      exact Chain.joining_computes at_ sane good _ _
    compared := fun is yes no truths _ _ _ good levels one other A typed given_ free => by
      subst is
      have long := levels_ good typed
      obtain ⟨place, a, b, names, _, yes_, no_, is, both⟩ := truths_ truths
      have case_ : ∀ case : Fin chains[place].cases.length, (Term.constant chains[place].cases[case].1 []).means M given_ free = Chain.word (heads place) (by_place _ []) case := fun case => by
        rw [Links.word_bare names]; exact ((read place).case_word case).trans (by rw [Links.levels_bare names])
      refine conversion good typed (B := Chain.kind (heads place) (by_place _ [])) ?_
      have := Chain.comparing_computes at_ sane (Chain.kind_typed (each place)) (both good).1 (both good).2 good (letters_of one) (letters_of other)
      rw [Meanings.call, constant, ite_eq_left long, is, text_, text_]
      rw [yes_, no_]
      by_cases same : one = other
      · rw [ite_eq_left (letters_same.mpr same)] at this
        rw [ite_eq_left same, case_]; exact this
      · rw [ite_eq_right (letters_same.not.mpr same)] at this
        rw [ite_eq_right same, case_]; exact this }
theorem World.Linked.alone (linked : world.Linked chains layers equalities) (lets : world.Lets (grounds chains layers equalities)) {place : Fin chains.length} : chains[place].Alone world where
  blocks := fun id inside apart => by
    by_contra known
    rcases linked.blocks id known with ⟨other, among, is⟩ | ⟨pattern, among, is⟩ | ⟨equating, among, is⟩
    · obtain ⟨place', low, rfl⟩ := List.getElem_of_mem among
      have := apart_places linked.apart (one := place) (other := ⟨place', low⟩) inside (by rw [is]; exact Links.type_among)
      subst this; exact apart is
    · exact linked.between _ (List.getElem_mem place.isLt) _ among _ inside (Pattern.types_among is)
    · exact linked.beside _ among _ (is ▸ Equating.type_among) (.inl ⟨_, List.getElem_mem place.isLt, inside⟩)
  shortcut := fun _ _ => linked.shortcuts _
  text := fun id inside is => linked.text_apart is (.inl ⟨_, List.getElem_mem place.isLt, inside⟩)
  proofs := fun _ _ _ known kind k of => by
    rcases linked.recursor lets known kind with ⟨other, among, _, rfl⟩ | ⟨_, among, s, _, rfl⟩ | ⟨equating, among, _, rfl⟩
    · obtain ⟨place', low, rfl⟩ := List.getElem_of_mem among
      have := apart_places linked.apart (one := place) (other := ⟨place', low⟩) of Links.type_among
      subst this; exact ⟨rfl, ((linked.stand _ among).1.k k).1⟩
    · exact absurd (Pattern.type_among s) (linked.between _ (List.getElem_mem place.isLt) _ among _ of)
    · exact absurd (.inl ⟨_, List.getElem_mem place.isLt, of⟩) (linked.beside _ among _ Equating.type_among)
theorem World.Linked.alone_patterned (linked : world.Linked chains layers equalities) (lets : world.Lets (grounds chains layers equalities)) {pattern : Pattern} (among : .types pattern ∈ layers) : pattern.Alone world where
  blocks := fun id inside apart => by
    by_contra known
    rcases linked.blocks id known with ⟨links, among', is⟩ | ⟨other, among', is⟩ | ⟨equating, among', is⟩
    · exact linked.between _ among' _ among _ (is ▸ Links.type_among) inside
    · obtain rfl := linked.once_patterned among' among (Pattern.types_among is) inside; exact apart is
    · exact linked.beside _ among' _ (is ▸ Equating.type_among) (.inr ⟨_, among, inside⟩)
  shortcut := fun _ _ => linked.shortcuts _
  text := fun id inside is => linked.text_apart is (.inr (.inl ⟨_, among, inside⟩))
  proofs := fun _ _ _ known kind k inside => by
    rcases linked.recursor lets known kind with ⟨links, among', _, rfl⟩ | ⟨_, among', s, _, rfl⟩ | ⟨equating, among', _, rfl⟩
    · exact absurd inside (linked.between _ among' _ among _ Links.type_among)
    · obtain rfl := linked.once_patterned among' among (Pattern.type_among s) inside
      exact ⟨Pattern.type_of_types s, ((linked.patterned _ among).1.k k).1⟩
    · exact absurd (.inr ⟨_, among, inside⟩) (linked.beside _ among' _ Equating.type_among)
  counts := fun _ known id inside is => by
    obtain ⟨links, among', _, _, _, _, _, number_, _⟩ := linked.counts _ known
    rw [number_] at is; injection is with is
    exact linked.between _ among' _ among _ (is ▸ Links.type_among) inside

theorem World.Linked.alone_equated (linked : world.Linked chains layers equalities) (lets : world.Lets (grounds chains layers equalities)) {equating : Equating} (among : equating ∈ equalities) : equating.Alone world where
  blocks := fun id inside apart => by
    by_contra known
    rcases linked.blocks id known with ⟨links, among', is⟩ | ⟨pattern, among', is⟩ | ⟨other, among', is⟩
    · exact linked.beside _ among _ inside (.inl ⟨_, among', is ▸ Links.type_among⟩)
    · exact linked.beside _ among _ inside (.inr ⟨_, among', Pattern.types_among is⟩)
    · obtain rfl := linked.once_equated among' among (is ▸ Equating.type_among) inside; exact apart is
  shortcut := fun _ _ => linked.shortcuts _
  text := fun id inside is => linked.text_apart is (.inr (.inr ⟨_, among, inside⟩))
  proofs := fun _ _ _ known kind k of => by
    rcases linked.recursor lets known kind with ⟨links, among', _, rfl⟩ | ⟨_, among', s, _, rfl⟩ | ⟨other, among', _, rfl⟩
    · exact absurd (.inl ⟨_, among', Links.type_among⟩) (linked.beside _ among _ of)
    · exact absurd (.inr ⟨_, among', Pattern.type_among s⟩) (linked.beside _ among _ of)
    · obtain rfl := linked.once_equated among' among Equating.type_among of; rfl
  counts := fun _ known id inside is => by
    obtain ⟨links, among', _, _, _, _, _, number_, _⟩ := linked.counts _ known
    rw [number_] at is; injection is with is
    exact linked.beside _ among _ inside (.inl ⟨_, among', is ▸ Links.type_among⟩)

theorem World.Linked.blocks_ground (linked : world.Linked chains layers equalities) {id : Int} (blocked : world.block id ≠ none) : grounds chains layers equalities id :=
  (linked.blocks id blocked).imp (fun ⟨links, among, is⟩ => ⟨links, among, is ▸ Links.type_among⟩) (Or.imp (fun ⟨pattern, among, is⟩ => ⟨.types pattern, among, Pattern.types_among is⟩) fun ⟨equating, among, is⟩ => ⟨equating, among, is ▸ Equating.type_among⟩)
/-- What the rest of the world speaks of: the constants of its types, and the type of the texts. -/
def World.stem (world : World) (chains : List Links) (layers : List Layer) (equalities : List Equating) (id : Int) : Prop :=
  ((∃ links ∈ chains, id ∈ links.ids) ∨ (∃ pattern, .types pattern ∈ layers ∧ id ∈ pattern.ids) ∨ ∃ equating ∈ equalities, id ∈ equating.ids) ∨ world.text = some (.constant id [])
theorem World.stem_ground {id : Int} (is : world.stem chains layers equalities id) : world.ground chains layers equalities id := is.imp_left (Or.imp_right (Or.imp_left fun ⟨pattern, among, inside⟩ => ⟨.types pattern, among, inside⟩))
/-- No value is among them. -/
theorem World.Linked.valued_apart (linked : world.Linked chains layers equalities) {one : Valued} (among : .value one ∈ layers) : ¬ world.stem chains layers equalities one.id := by
  have inside : one.id ∈ Layer.ids (.value one) := List.mem_singleton_self _
  rintro ((⟨links, among', inside'⟩ | ⟨pattern, among', inside'⟩ | ⟨equating, among', inside'⟩) | is)
  · exact linked.between _ among' _ among _ inside' inside
  · exact nomatch linked.laid.once _ among _ among' _ inside inside'
  · exact linked.beside _ among' _ inside' (.inr ⟨_, among, inside⟩)
  · exact linked.text_apart is (.inr (.inl ⟨_, among, inside⟩))
theorem World.Linked.stemmed (linked : world.Linked chains layers equalities) (lets : world.Lets (grounds chains layers equalities)) : world.Based (world.stem chains layers equalities) where
  recursors := fun _ _ _ known kind => by
    rcases linked.recursor lets known kind with ⟨links, among, _, rfl⟩ | ⟨pattern, among, s, _, rfl⟩ | ⟨equating, among, _, rfl⟩
    · exact .inl (.inl ⟨links, among, Links.type_among⟩)
    · exact .inl (.inr (.inl ⟨pattern, among, Pattern.type_among s⟩))
    · exact .inl (.inr (.inr ⟨equating, among, Equating.type_among⟩))
  singles := fun id known => .inl ((linked.blocks id fun none_ => known (by simp [World.single, none_])).imp (fun ⟨links, among, is⟩ => ⟨links, among, is ▸ Links.type_among⟩) (Or.imp (fun ⟨pattern, among, is⟩ => ⟨pattern, among, Pattern.types_among is⟩) fun ⟨equating, among, is⟩ => ⟨equating, among, is ▸ Equating.type_among⟩))
  shortcuts := fun _ _ known => absurd known (linked.shortcuts _ _)
  counts := fun _ known id is => by
    obtain ⟨links, among, _, _, _, _, _, number_, _⟩ := linked.counts _ known
    rw [number_] at is; cases is; exact .inl (.inl ⟨links, among, Links.type_among⟩)
  texts := fun _ known id is => by obtain ⟨_, rfl, _⟩ := linked.texts _ known; exact .inr (by rw [known, show id = _ from is])
theorem World.Linked.based (linked : world.Linked chains layers equalities) (lets : world.Lets (grounds chains layers equalities)) : world.Based (world.ground chains layers equalities) := (linked.stemmed lets).wider fun _ => World.stem_ground
/-- MetaLean's equality, as one of the types an environment is asked to declare. -/
def equality_declarable : Declarable := ⟨Eq.sig, fun _ => Eq.block⟩
theorem equality_declarable_right : equality_declarable.Right := ⟨fun E _ => Eq.wf E, Eq.block_map⟩
/-- Where each of these types without parameters, the equality and the texts are declared in an environment, and what the counts and what joins or compares texts are there. -/
structure Placed (world : World) (chains : List Links) {ζ : Sigs} (E : Env ζ) where
  sane : E ⊢ ok
  text : Head ζ (.inductive (Chain.lettered letters).sig)
  text_at : (E.get text).block = (Chain.lettered letters).block ζ
  same : Head ζ (.inductive Eq.sig)
  same_at : (E.get same).block = Eq.block
  heads : (place : Fin chains.length) → Head ζ (.inductive chains[place].chain.sig)
  each : ∀ place, (E.get (heads place)).block = chains[place].chain.block ζ
  number : Nat → {ℓ : Nat} → Expr ζ ℓ 0
  uncounted : world.counting = none → ∀ count {ℓ : Nat}, (number count : Expr ζ ℓ 0) = untyped
  numbers : ∀ counting, world.counting = some counting → ∃ (place : Fin chains.length) (zero successor : Fin chains[place].cases.length),
    chains[place].names = [] ∧ chains[place].cases[zero].2 = false ∧ chains[place].cases[successor].2 = true ∧ counting.number = .constant chains[place].type [] ∧ counting.zero = .constant chains[place].cases[zero].1 [] ∧ counting.successor = .constant chains[place].cases[successor].1 [] ∧
      ∀ {ℓ : Nat}, (number 0 : Expr ζ ℓ 0) = Chain.word (heads place) (by_place _ []) zero ∧ ∀ count, (number (count + 1) : Expr ζ ℓ 0) = .app (Chain.word (heads place) (by_place _ []) successor) (number count)
  operation : Texts → {ℓ : Nat} → Expr ζ ℓ 0
  joins : ∀ {ℓ : Nat}, (operation .joined : Expr ζ ℓ 0) = Chain.joining text
  untrue : world.truths = none → ∀ {ℓ : Nat}, (operation .equal : Expr ζ ℓ 0) = Chain.joining text
  compares : ∀ yes no, world.truths = some (yes, no) → ∃ (place : Fin chains.length) (one two : Fin chains[place].cases.length),
    chains[place].names = [] ∧ chains[place].cases[one].2 = false ∧ chains[place].cases[two].2 = false ∧ yes = .constant chains[place].cases[one].1 [] ∧ no = .constant chains[place].cases[two].1 [] ∧
      ∀ {ℓ : Nat}, (operation .equal : Expr ζ ℓ 0) = comparison text (heads place) one two
/-- What the words of the world are read as there, but for those of the other types. -/
noncomputable def Placed.words {E : Env ζ} (placed : Placed world chains E) (equalities : List Equating) : Meanings ζ :=
  readings world chains placed.heads equalities placed.same ⟨Chain.texts placed.text, fun value {_} => Chain.spelled placed.text (letters_of value), placed.operation, placed.number⟩
/-- An environment without axioms of its own that declares them all. -/
theorem World.Linked.placed_first (linked : world.Linked chains layers equalities) : ∃ (ζ : Sigs) (E : Env ζ), (∃ since : Env.Prefix ClassicalEnv.E E, since.Forall (¬IsAxiom ·)) ∧ Nonempty (Placed world chains E) := by
  obtain ⟨_, _, grown, each⟩ := Declarable.declared (fun links : Links => links.chain.declarable) chains (fun links _ => links.chain.declarable_right) ClassicalEnv.wf₇ ⟨.refl, .refl⟩
  obtain ⟨_, _, grown', each'⟩ := Declarable.declared (fun chain : Chain => chain.declarable) [.lettered letters] (fun chain _ => chain.declarable_right) grown.sane grown.since
  obtain ⟨ζ, E, last, each''⟩ := Declarable.declared id [equality_declarable] (fun one among => List.mem_singleton.mp among ▸ equality_declarable_right) grown'.sane grown'.since
  obtain ⟨text, text_at⟩ := last.keeps _ (Chain.lettered letters).declarable_right (each' _ (List.mem_singleton_self _))
  obtain ⟨same, same_at⟩ : ∃ same : Head ζ (.inductive Eq.sig), (E.get same).block = Eq.block := each'' _ (List.mem_singleton_self _)
  obtain ⟨heads, each⟩ : ∃ heads : (place : Fin chains.length) → Head ζ (.inductive chains[place].chain.sig), ∀ place, (E.get (heads place)).block = chains[place].chain.block ζ :=
    Classical.axiomOfChoice fun place : Fin chains.length => last.keeps _ chains[place].chain.declarable_right (grown'.keeps _ chains[place].chain.declarable_right (each _ (List.getElem_mem place.isLt)))
  obtain ⟨number, uncounted, numbers⟩ := numbers_read (heads := heads) linked
  obtain ⟨operation, joins, untrue, compares⟩ := operations_read (heads := heads) linked text
  exact ⟨ζ, E, last.since, ⟨⟨last.sane, text, text_at, same, same_at, heads, each, number, uncounted, numbers, operation, joins, untrue, compares⟩⟩⟩
/-- Each recursor that the first of these types bring takes apart a type of theirs. -/
theorem World.Linked.recursors_ground (linked : world.Linked chains layers equalities) {older : List Layer} (laid : world.Laid chains equalities older) {id : Int} {declared : Declared} {facts : Recursor} (is : world.ground chains older equalities id) (known : world.declared id = some declared) (kind : declared.kind = .recursor facts) : world.ground chains older equalities facts.of := by
  rcases is with (⟨links, among, inside⟩ | ⟨pattern | one, among, inside⟩ | ⟨equating, among, inside⟩) | is
  · rcases (linked.stand _ among).2.kinds inside _ known with ⟨is, _⟩ | ⟨_, _, is⟩ | ⟨_, rfl⟩
    · rw [kind] at is; cases is
    · rw [kind] at is; cases is
    · cases kind; exact .inl (.inl ⟨links, among, Links.type_among⟩)
  · obtain ⟨_, _, _, _, _, declared, _⟩ := laid.each _ among
    rcases declared.kinds inside known with ⟨_, is⟩ | ⟨_, _, is⟩ | ⟨s, _, is⟩
    · rw [kind] at is; cases is
    · rw [kind] at is; cases is
    · cases kind.symm.trans is; exact .inl (.inr (.inl ⟨.types pattern, among, Pattern.type_among s⟩))
  · cases List.mem_singleton.mp inside
    obtain ⟨_, _, _, _, there, ⟨_, by_, licensed⟩, _⟩ := laid.each _ among
    cases there.symm.trans known
    exact absurd kind ((Declared.lone_by by_ licensed.owns).bare _)
  · rcases (linked.equated _ among).2.kinds inside _ known with is | ⟨_, _, is⟩ | ⟨_, is⟩
    · rw [kind] at is; cases is
    · rw [kind] at is; cases is
    · cases kind.symm.trans is; exact .inl (.inr (.inr ⟨equating, among, Equating.type_among⟩))
  · obtain ⟨_, same, there, _⟩ := linked.texts _ is
    cases same; cases known.symm.trans there; cases kind
/-- The world with none but the first of its types is as whole as it is, and each of its constants stands where these do. -/
theorem World.Linked.only_stands (linked : world.Linked chains layers equalities) (shut : world.Shut) {older : List Layer} (laid : world.Laid chains equalities older) {E : Env ζ} {M : Meanings ζ} (sane : E ⊢ ok) (part : ∀ id field, (∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped) ∨ ∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = .proj (field - 1).toNat e)
    (stands : ∀ id, world.ground chains older equalities id → Stands ℓ E M world id) : (world.only (world.ground chains older equalities)).Shut ∧ ∀ id, Stands ℓ E M (world.only (world.ground chains older equalities)) id := by
  let ground := world.ground chains older equalities
  have within : (world.only ground).Within world := World.only_within
  have blocked : ∀ id, (world.only ground).single id ≠ none → ground id := fun id is => by
    obtain ⟨_, is⟩ := Option.ne_none_iff_exists'.mp is
    obtain ⟨_, is, _⟩ := Option.bind_eq_some_iff.mp is
    exact (World.only_block.mp is).1
  have based : (world.only ground).Based ground := {
    recursors := fun id declared facts known kind => let ⟨is, known⟩ := World.only_declared.mp known; linked.recursors_ground laid is known kind
    singles := blocked
    shortcuts := fun _ _ => False.elim
    counts := fun _ known id is => by
      obtain ⟨links, among, _, _, _, _, _, number_, _⟩ := linked.counts _ known
      rw [number_] at is; cases is
      exact .inl (.inl ⟨links, among, Links.type_among⟩)
    texts := fun _ known id is => by obtain ⟨_, rfl, _⟩ := linked.texts _ known; cases is; exact .inr known }
  refine ⟨within.shut (fun id is => ?_) shut, fun id => ?_⟩
  · obtain ⟨_, known⟩ := Option.ne_none_iff_exists'.mp is
    obtain ⟨_, _, there, _⟩ := linked.settled.whole.structures _ _ (within.single known)
    rw [World.only_declared.mpr ⟨blocked id is, there⟩]; nofun
  · by_cases is : ground id
    · exact (stands id is).narrower within
    · exact based.stands is (part id) (fun _ known => absurd (World.only_declared.mp known).1 is) sane
/-- A field is read as MetaLean's of its place, or as nothing. -/
theorem Formed.part {E : Env ζ} {base M : Meanings ζ} (formed : Formed E base layers M) (none_ : ∀ id field {ℓ n : Nat} (e : Expr ζ ℓ n), base.projection id field e = untyped) (id field : Int) : (∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped) ∨ ∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = .proj (field - 1).toNat e := by
  induction formed with
  | none => exact .inl fun {_ _} e => none_ id field e
  | value _ ih => exact ih
  | @more pattern _ M η _ _ _ ih =>
    simp only [Meanings.adding]
    split
    · split
      · exact .inr fun {_ _} _ => rfl
      · exact .inl fun {_ _} _ => rfl
    · exact ih
theorem World.Linked.unfielded (linked : world.Linked chains layers equalities) {E : Env ζ} {placed : Placed world chains E} {M : Meanings ζ} (formed : Formed E (placed.words equalities) layers M) : ∀ id, world.single id = none → ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped := fun id none_ field {_ _} e => by
  by_cases inside : ∃ pattern, .types pattern ∈ layers ∧ id ∈ pattern.types
  · obtain ⟨pattern, among, type⟩ := inside
    obtain ⟨_, forms⟩ := formed.each linked.laid _ among
    refine (forms.projection id type field e).trans (ite_eq_right fun ⟨_, kin, inside, is, bare, shape, one, _⟩ => ?_)
    obtain ⟨right, declared⟩ := linked.patterned _ among
    obtain ⟨s, same⟩ := Pattern.types_are type
    obtain ⟨place, low, rfl⟩ := List.getElem_of_mem inside
    obtain rfl := right.types_once ⟨place, low⟩ s (by rw [← same, ← is, Pattern.kin_is low])
    rw [← Pattern.kin_is low] at bare one
    have known := Pattern.is_single right declared ⟨place, low⟩ bare one
    rw [← same, none_] at known; cases known
  · exact formed.only id (fun pattern among same => inside ⟨pattern, among, same⟩) (fun _ {_ _} _ => rfl) field e
/-- These types stand there, however the constants of no ground are read, and what joins or compares texts does once it is read so. It is so of those declared first, whatever more the world has. -/
theorem World.Linked.grounded (linked : world.Linked chains layers equalities) (lets : world.Lets (grounds chains layers equalities)) {older : List Layer} (laid : world.Laid chains equalities older) (less : ∀ layer ∈ older, layer ∈ layers) (shut : world.Shut) {E : Env ζ} (placed : Placed world chains E) (steady : (placed.words equalities).Steady (world.ground chains [] equalities)) {M : Meanings ζ} (formed : Formed E (placed.words equalities) older M)
    (constant : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0) (reads : ∀ id, world.ground chains older equalities id → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), constant id levels = M.constant id levels) :
    (∀ id, world.ground chains older equalities id → Stands ℓ E (M.but constant) world id) ∧ ∀ id declared operation, world.declared id = some declared → declared.kind = .texts operation →
      (∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), constant id levels = M.constant id levels) → Operated E (M.but constant) world id declared operation := by
  have steady_ := formed.steady laid steady
  have each_ := formed.each laid
  have apart_ := @Formed.apart _ _ _ _ _ formed
  have literals := formed.literals
  have only := formed.only
  obtain ⟨sane, text, text_at, same, same_at, heads, each, number, uncounted, numbers, operation, joins, untrue, compares⟩ := placed
  let N := Meanings.but M constant
  have start : ∀ {id}, world.ground chains [] equalities id → world.ground chains older equalities id := fun is => is.imp_left fun is => is.imp_right fun is => is.imp_left fun ⟨_, none_, _⟩ => nomatch none_
  have away : ∀ {id}, world.ground chains [] equalities id → ∀ layer ∈ older, id ∉ layer.ids := fun is layer among inside => (laid.each layer among).1 _ inside is
  have first := fun id (is : world.ground chains [] equalities id) {ℓ : Nat} (levels : List (Metalean.Level ℓ)) => (reads id (start is) levels).trans ((apart_ (away is)).1 levels)
  have projection : ∀ id, (∀ pattern, .types pattern ∈ older → id ∉ pattern.types) → ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), N.projection id field e = untyped := fun id apart => only id apart fun _ {_ _} _ => rfl
  have read : ∀ place : Fin chains.length, chains[place].Read N (heads place) := fun place => Links.reading_is (linked.stand _ (List.getElem_mem place.isLt)).1
    (fun id inside {_} levels => (first _ (.inl (.inl ⟨_, List.getElem_mem place.isLt, inside⟩)) levels).trans (readings_own linked inside))
    fun _ inside => projection _ fun _ among same => linked.between _ (List.getElem_mem place.isLt) _ (less _ among) _ inside (Pattern.types_among same)
  have text_is : ∀ {id}, world.text = some (.constant id []) → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), N.constant id levels = if levels.length = 0 then Chain.texts text else untyped :=
    fun {_} is {_} levels => (first _ (.inr is) levels).trans (readings_text linked is)
  have counted : ∀ place : Fin chains.length, chains[place].Counted N world := fun place => ⟨fun counting known id inside is => by
    obtain ⟨other, zero, successor, names, holds, holds', number_, zero_, successor_, reads⟩ := numbers _ known
    rw [number_] at is
    injection is with is
    subst is
    cases apart_places linked.apart inside Links.type_among
    have word_ := fun (case : Fin chains[place].cases.length) {ℓ : Nat} => ((read place).case_ case ([] : List (Metalean.Level ℓ))).trans (ite_eq_left (by rw [names]; rfl))
    refine ⟨rfl, names, zero, successor, holds, holds', zero_, successor_, fun {_} => ⟨(literals.1 _).trans (reads.1.trans (word_ zero).symm), fun count => (literals.1 _).trans ((reads.2 count).trans ?_)⟩⟩
    rw [word_ successor]; exact congrArg _ (literals.1 count).symm⟩
  have alike : M.Alike le_rfl N (world.ground chains older equalities) := {
    constant := fun id is _ levels => (Expr.map_refl _).trans (reads id is levels).symm
    number := fun _ {_} => Expr.map_refl _
    text := fun _ {_} => Expr.map_refl _
    projection := fun _ _ _ {_ _} _ => (Expr.map_refl _).trans (by rw [Expr.map_refl]; rfl) }
  have names_ : ∀ layer ∈ older, layer.Names (world.ground chains older equalities) := fun layer among => let ⟨_, _, before, _, fits⟩ := laid.each layer among; fits.names.wider before
  have read_ : ∀ layer ∈ older, layer.Read E N := fun layer among => (each_ layer among).alike (names_ layer among) alike ⟨fun id inside => alike.constant id (.inl (.inr (.inl ⟨_, among, inside⟩))), alike.number, alike.text, fun id inside => alike.projection id (.inl (.inr (.inl ⟨_, among, inside⟩)))⟩
  have keeps : N.Steady (world.ground chains older equalities) := ⟨fun id is _ _ levels put_ => ((congrArg (fun e : Expr ζ _ 0 => e{put_}) (reads id is levels)).trans (steady_.constant id is levels put_)).trans (reads id is _).symm, steady_.number, steady_.text, steady_.projection⟩
  have part : ∀ id field, (∀ {ℓ n : Nat} (e : Expr ζ ℓ n), N.projection id field e = untyped) ∨ ∀ {ℓ n : Nat} (e : Expr ζ ℓ n), N.projection id field e = .proj (field - 1).toNat e := formed.part fun _ _ {_ _} _ => rfl
  -- one after the other: a value stands once what lets it in does
  have stands_ : ∀ early, world.Laid chains equalities early → (∀ layer ∈ early, layer ∈ older) → ∀ id, world.ground chains early equalities id → Stands ℓ E N world id := fun early laid_ => by
    induction laid_ with
    | none =>
      intro _ id based
      rcases based with (⟨links, among, inside⟩ | ⟨_, none_, _⟩ | ⟨equating, among, inside⟩) | is
      · obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
        obtain ⟨right, declared⟩ := linked.stand _ among
        exact Links.all_stand (each ⟨place, low⟩) sane right declared (linked.alone lets (place := ⟨place, low⟩)) (read ⟨place, low⟩) (counted ⟨place, low⟩) linked.zeroed id inside
      · cases none_
      · obtain ⟨right, declared⟩ := linked.equated _ among
        exact Equating.all_stand same_at sane right declared (linked.alone_equated lets among) (Equating.reading_is right fun id inside {_} levels => (first _ (.inl (.inr (.inr ⟨_, among, inside⟩))) levels).trans (readings_equating linked among inside)) (fun id inside => projection id fun _ among' is => linked.beside _ among _ inside (.inr ⟨_, less _ among', Pattern.types_among is⟩)) id inside
      · exact text_stands sane linked lets text_at is (text_is is) (fun value {_} => literals.2 value) (projection id fun _ among same => linked.text_apart is (.inr (.inl ⟨_, less _ among, Pattern.types_among same⟩)))
    | @more layer before laid_ apart fits ih =>
      intro within id is
      have ih := ih fun layer among => within layer (List.mem_cons_of_mem _ among)
      rcases World.ground_more.mp is with inside | is
      case inr => exact ih id is
      have among : layer ∈ older := within layer List.mem_cons_self
      cases layer with
      | types pattern =>
      obtain ⟨right, declared, _⟩ := fits
      obtain ⟨η, forms⟩ := read_ _ among
      have said : pattern.Spoken N := ⟨right.said, _, keeps, (names_ _ among).2⟩
      have fielded : pattern.Fielded N := {
        type := fun apart s bare shape one place low {_ _} e => (forms.projection _ (Pattern.type_of_types s) _ e).trans ((ite_eq_left ⟨apart, _, Pattern.kin_among s, rfl, bare, shape, one, by omega, by omega⟩).trans (by rw [show ((place : Int) + 1 - 1).toNat = place by omega]))
        hidden := fun above s _ {_ _} e => (forms.projection _ (Pattern.type_of_types s) _ e).trans (ite_eq_right fun ⟨apart, _⟩ => absurd (above.symm.trans apart) nofun)
        part := fun id inside field => by
          by_cases same : id ∈ pattern.types
          · by_cases is : pattern.Taken id field
            · exact .inr fun {_ _} e => (forms.projection id same field e).trans (ite_eq_left is)
            · exact .inl fun {_ _} e => (forms.projection id same field e).trans (ite_eq_right is)
          · refine .inl fun {_ _} e => projection id (fun other among' is => same ?_) field e
            rwa [← linked.once_patterned (less _ among') (less _ among) (Pattern.types_among is) inside] }
      exact Pattern.all_stand (forms.stays.here sane) sane right said declared (linked.alone_patterned lets (less _ among)) (Pattern.reading_is right forms.constant) fielded forms.numbered linked.zeroed id inside
      | value one =>
      cases List.mem_singleton.mp inside
      obtain ⟨declared, ⟨law, by_, licensed⟩, _⟩ := fits
      obtain ⟨shut_, all_⟩ := linked.only_stands shut laid_ sane part ih
      have read : one.Read N := read_ _ among
      have typed := (licensed.stood shut_ all_ sane · |>.2 _ rfl)
      refine (linked.stemmed lets).stands (linked.valued_apart (less _ among)) (part one.id) (fun other known => ?_) sane
      cases declared.symm.trans known
      have given_ : ∀ levels : List (Metalean.Level ℓ), levels.length = one.declared.levels.length → N.constant one.id levels = one.value.means N (by_name one.declared.levels levels) fun _ => .prop := fun levels long => (read levels).trans (ite_eq_left long)
      refine ⟨fun levels short => (read levels).trans (ite_eq_right short), fun levels long => (given_ levels long).symm ▸ typed _, fun value kind levels long => ?_, (Declared.lone_by by_ licensed.owns).bare, fun part_ _ kind => ?_, fun operation kind => ?_⟩
      · rw [kind] at by_; cases by_; exact given_ levels long
      · rw [kind] at by_; cases by_
      · rw [kind] at by_; cases by_
  refine ⟨stands_ older laid fun _ => id, fun id declared what known kind here => ?_⟩
  have apart : ¬ grounds chains layers equalities id := fun inside => by
    rcases inside with ⟨links, among, inside⟩ | ⟨pattern | one, among, inside⟩ | ⟨equating, among, inside⟩
    · rcases (linked.stand _ among).2.kinds inside _ known with ⟨is, _⟩ | ⟨_, _, is⟩ | ⟨_, rfl⟩ <;> first | (rw [kind] at is; cases is) | cases kind
    · rcases (linked.patterned _ among).2.kinds inside known with ⟨_, is⟩ | ⟨_, _, is⟩ | ⟨_, _, is⟩ <;> (rw [kind] at is; cases is)
    · cases List.mem_singleton.mp inside
      obtain ⟨there, _, is⟩ := linked.valued one among
      cases there.symm.trans known; rw [kind] at is; rcases is with is | is <;> cases is
    · rcases (linked.equated _ among).2.kinds inside _ known with is | ⟨_, _, is⟩ | ⟨_, is⟩ <;> (rw [kind] at is; cases is)
  have untold : world.text ≠ some (.constant id []) := fun is => by
    obtain ⟨_, same, known', _⟩ := linked.texts _ is
    cases same; cases known.symm.trans known'; cases kind
  have bare : ¬ grounds chains [] equalities id := fun inside => apart (inside.imp_right fun is => is.imp_left fun ⟨_, none_, _⟩ => nomatch none_)
  refine operated (heads := heads) sane linked text_at each read joins compares (fun id is {_} => text_is is []) (fun value {_} => literals.2 value) fun {_} levels => ((here levels).trans ((apart_ fun pattern among inside => apart (.inr (.inl ⟨_, less _ among, inside⟩))).1 levels)).trans ?_
  split
  · next long => exact readings_operation bare known kind long
  · next short => exact readings_none bare untold known short
#print axioms World.Linked.grounded
end Language.Kernel
