/- Worlds of declarations, promises, types whose cases hold nothing or one value of the type itself, the texts and the counts' literals prove no falsehood. -/
import links_stand
import patterns_name
import linked
import texts
import equality_stands
import timed
import consistent
namespace Language.Kernel
open Metalean

variable {world : World} {all : Dependences} {chains : List Links} {patterns : List Pattern} {equalities : List Equating} {links : Links}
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
theorem World.Linked.single (linked : world.Linked chains patterns equalities) {id : Int} {single : Single} (known : world.single id = some single) : (∃ links ∈ chains, id = links.type ∧ ∃ case, links.cases = [(case, false)] ∧ single = ⟨0, case, 0, links.names, links.word links.type, links.plain⟩) ∨
    ∃ pattern ∈ patterns, id = pattern.type ∧ ∃ case : Fin pattern.cases.length, single = ⟨pattern.params, pattern.cases[case].id, pattern.cases[case].fields + pattern.cases[case].holds.toNat, pattern.names, pattern.case_type pattern.cases[case], pattern.plain⟩ :=
  (linked.blocks id fun none_ => by simp [World.single, none_] at known).imp
    (fun ⟨links, among, same⟩ => ⟨links, among, same, Links.single_is (linked.stand _ among).2 (linked.stand _ among).1 (same ▸ known)⟩)
    fun other => other.elim (fun ⟨pattern, among, same⟩ => ⟨pattern, among, same, let ⟨case, _, is⟩ := Pattern.single_is (linked.patterned _ among).2.1 (same ▸ known); ⟨case, is⟩⟩)
      fun ⟨equating, among, same⟩ => by subst same; simp [World.single, (linked.equated _ among).2.block, Equating.block, Block.single] at known
theorem World.Linked.recursor (linked : world.Linked chains patterns equalities) (lets : world.Lets (grounds chains patterns equalities)) {id : Int} {declared : Declared} {facts : Recursor} (known : world.declared id = some declared) (kind : declared.kind = .recursor facts) :
    (∃ links ∈ chains, id = links.recursor ∧ facts = links.facts) ∨ (∃ pattern ∈ patterns, id = pattern.recursor ∧ facts = pattern.facts) ∨ ∃ equating ∈ equalities, id = equating.recursor ∧ facts = equating.facts := by
  rcases lets _ _ known with (⟨links, among, inside⟩ | ⟨pattern, among, inside⟩ | ⟨equating, among, inside⟩) | ⟨_, _, by_, _⟩
  · rcases (linked.stand _ among).2.kinds inside _ known with ⟨is, _⟩ | ⟨_, _, is⟩ | ⟨is, rfl⟩
    · rw [kind] at is; cases is
    · rw [kind] at is; cases is
    · cases kind; exact .inl ⟨links, among, is, rfl⟩
  · rcases (linked.patterned _ among).2.1.kinds inside _ known with is | ⟨_, _, is⟩ | ⟨is, same⟩
    · rw [kind] at is; cases is
    · rw [kind] at is; cases is
    · cases kind.symm.trans same; exact .inr (.inl ⟨pattern, among, is, rfl⟩)
  · rcases (linked.equated _ among).2.kinds inside _ known with is | ⟨_, _, is⟩ | ⟨is, same⟩
    · rw [kind] at is; cases is
    · rw [kind] at is; cases is
    · cases kind.symm.trans same; exact .inr (.inr ⟨equating, among, is, rfl⟩)
  · rw [kind] at by_; cases by_
/-- The constants of the counts are those of one of these types, and so are the truths. -/
theorem World.Linked.counts_ground (linked : world.Linked chains patterns equalities) {counting : Counting} (known : world.counting = some counting) {id : Int} (is : counting.number.uses id ∨ counting.zero.uses id ∨ counting.successor.uses id) : grounds chains patterns equalities id := by
  obtain ⟨links, among, zero, successor, _, _, _, number_, zero_, successor_, _⟩ := linked.counts _ known
  rw [number_, zero_, successor_] at is
  rcases is with rfl | rfl | rfl
  · exact .inl ⟨links, among, Links.type_among⟩
  · exact .inl ⟨links, among, Links.case_among zero⟩
  · exact .inl ⟨links, among, Links.case_among successor⟩
theorem World.Linked.truths_ground (linked : world.Linked chains patterns equalities) {yes no : Term} (known : world.truths = some (yes, no)) {id : Int} (is : yes.rests world id ∨ no.rests world id) : grounds chains patterns equalities id := by
  obtain ⟨links, among, one, two, _, _, _, rfl, rfl⟩ := linked.truths _ _ known
  rcases is with rfl | rfl
  · exact .inl ⟨links, among, Links.case_among one⟩
  · exact .inl ⟨links, among, Links.case_among two⟩
/-- No constant of these types is the type of the texts. -/
theorem World.Linked.text_apart (linked : world.Linked chains patterns equalities) {id : Int} (is : world.text = some (.constant id [])) : ¬ grounds chains patterns equalities id := fun inside => by
  obtain ⟨_, same, known, blockless⟩ := linked.texts _ is
  cases same
  rcases inside with ⟨links, among, inside⟩ | ⟨pattern, among, inside⟩ | ⟨equating, among, inside⟩
  · have stands := (linked.stand _ among).2
    rcases stands.kinds inside _ known with ⟨_, rfl⟩ | ⟨_, _, is⟩ | ⟨_, is⟩
    · rw [stands.block] at blockless; cases blockless
    · cases is
    · cases congrArg Declared.kind is
  · obtain ⟨_, stands, some_⟩ := linked.patterned _ among
    obtain ⟨one, there, rfl⟩ := List.mem_map.mp inside
    have is := (stands.each _ there).symm.trans known
    simp only [Pattern.added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at there
    rcases there with (rfl | ⟨_, _, rfl⟩) | rfl
    · rw [stands.block] at blockless; cases blockless
    · cases congrArg Declared.kind (Option.some.inj is)
    · cases congrArg Declared.kind (Option.some.inj is)
  · have stands := (linked.equated _ among).2
    simp only [Equating.ids, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · rw [stands.block] at blockless; cases blockless
    · cases stands.case_is.symm.trans known
    · cases stands.recursor_is.symm.trans known
theorem World.Linked.zeroed (linked : world.Linked chains patterns equalities) : world.Zeroed := fun _ known => let ⟨_, _, _, _, _, _, _, _, zero, _⟩ := linked.counts _ known; ⟨_, zero⟩
theorem apart_places (apart : chains.Pairwise fun one other => ∀ id ∈ one.ids, id ∉ other.ids) {one other : Fin chains.length} {id : Int} (first : id ∈ chains[one].ids) (second : id ∈ chains[other].ids) : one = other := by
  rcases Nat.lt_trichotomy one other with low | same | low
  · exact absurd second (List.pairwise_iff_getElem.mp apart _ _ one.isLt other.isLt low _ first)
  · exact Fin.ext same
  · exact absurd first (List.pairwise_iff_getElem.mp apart _ _ other.isLt one.isLt low _ second)
/-- Two of these types that share a constant are one. -/
theorem World.Linked.once (linked : world.Linked chains patterns equalities) {one other : Links} (among : one ∈ chains) (among' : other ∈ chains) {id : Int} (inside : id ∈ one.ids) (inside' : id ∈ other.ids) : one = other := by
  obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
  obtain ⟨place', low', rfl⟩ := List.getElem_of_mem among'
  cases apart_places linked.apart (one := ⟨place, low⟩) (other := ⟨place', low'⟩) inside inside'; rfl
theorem World.Linked.once_patterned (linked : world.Linked chains patterns equalities) {one other : Pattern} (among : one ∈ patterns) (among' : other ∈ patterns) {id : Int} (inside : id ∈ one.ids) (inside' : id ∈ other.ids) : one = other := by
  by_contra not
  obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
  obtain ⟨place', low', rfl⟩ := List.getElem_of_mem among'
  rcases Nat.lt_trichotomy place place' with less | same | less
  · exact List.pairwise_iff_getElem.mp linked.distinct _ _ low low' less _ inside inside'
  · subst same; exact not rfl
  · exact List.pairwise_iff_getElem.mp linked.distinct _ _ low' low less _ inside' inside
theorem World.Linked.once_equated (linked : world.Linked chains patterns equalities) {one other : Equating} (among : one ∈ equalities) (among' : other ∈ equalities) {id : Int} (inside : id ∈ one.ids) (inside' : id ∈ other.ids) : one = other := by
  by_contra not
  obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
  obtain ⟨place', low', rfl⟩ := List.getElem_of_mem among'
  rcases Nat.lt_trichotomy place place' with less | same | less
  · exact List.pairwise_iff_getElem.mp linked.equalities_apart _ _ low low' less _ inside inside'
  · subst same; exact not rfl
  · exact List.pairwise_iff_getElem.mp linked.equalities_apart _ _ low' low less _ inside' inside
theorem World.Linked.zero_apart (linked : world.Linked chains patterns equalities) (among : links ∈ chains) : ∀ counting, world.counting = some counting → ∀ levels, counting.zero ≠ .constant links.type levels := fun _ known _ same => by
  obtain ⟨other, among', zero, _, _, _, _, _, zero_, _⟩ := linked.counts _ known
  rw [zero_] at same
  injection same with same
  obtain rfl := linked.once among among' Links.type_among (same ▸ Links.case_among zero)
  exact (linked.stand _ among).1.type_apart.2 zero same
/-- What such a world is read from: the constants of its types, and the type of the texts. -/
def World.ground (world : World) (chains : List Links) (patterns : List Pattern) (equalities : List Equating) (id : Int) : Prop := grounds chains patterns equalities id ∨ world.text = some (.constant id [])
theorem World.Linked.told (linked : world.Linked chains patterns []) (stepped : world.Stepped all (grounds chains patterns [])) : world.Told all (world.ground chains patterns []) where
  toStepped := stepped.wider ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, id, id, id, id, id⟩ rfl fun _ => .inl
  brings := fun one id based brings => by
    cases brings with
    | type known is =>
      rcases based with (⟨links, among, inside⟩ | ⟨pattern, among, inside⟩ | ⟨_, never, _⟩) | text
      · have stands := (linked.stand _ among).2
        obtain ⟨entry, there, rfl⟩ := List.mem_map.mp inside
        cases (stands.each _ there).symm.trans known
        simp only [Links.added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at there
        rcases there with (rfl | ⟨_, _, rfl⟩) | rfl
        · exact is.elim
        · exact .inl (.inl ⟨links, among, Links.case_type_rests is⟩)
        · exact .inl (.inl ⟨links, among, Links.recursor_type_rests is⟩)
      · obtain ⟨right, stands, _⟩ := linked.patterned _ among
        exact .inl (.inr (.inl ⟨pattern, among, (Pattern.declared_keeps right stands inside known).rests _ is⟩))
      · cases never
      · obtain ⟨_, same, known', _⟩ := linked.texts _ text
        cases same; cases known.symm.trans known'; exact is.elim
    | value known kind =>
      rcases based with (⟨links, among, inside⟩ | ⟨pattern, among, inside⟩ | ⟨_, never, _⟩) | text
      · rcases (linked.stand _ among).2.kinds inside _ known with ⟨is, _⟩ | ⟨_, _, is⟩ | ⟨_, rfl⟩ <;> first | (rw [kind] at is; cases is) | cases kind
      · rcases (linked.patterned _ among).2.1.kinds inside _ known with is | ⟨_, _, is⟩ | ⟨_, is⟩ <;> (rw [kind] at is; cases is)
      · cases never
      · obtain ⟨_, same, known', _⟩ := linked.texts _ text
        cases same; cases known.symm.trans known'; cases kind
    | rule known kind rule is =>
      rcases linked.recursor stepped.lets known kind with ⟨links, among, _, rfl⟩ | ⟨pattern, among, _, rfl⟩ | ⟨_, never, _⟩
      · exact .inl (.inl ⟨links, among, Links.rule_rests rule is⟩)
      · exact .inl (.inr (.inl ⟨pattern, among, (Pattern.rule_keeps (linked.patterned _ among).1.said rule).rests _ is⟩))
      · cases never
    | proof known kind k _ case_ =>
      rcases linked.recursor stepped.lets known kind with ⟨links, among, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, never, _⟩
      · obtain ⟨low, is⟩ := List.getElem?_eq_some_iff.mp case_
        simp only [Links.facts, List.getElem_map] at is
        exact .inl (.inl ⟨links, among, is ▸ Links.case_among ⟨0, by simpa [Links.facts] using low⟩⟩)
      · cases k
      · cases never
    | case known =>
      rcases linked.single known with ⟨links, among, _, case, cases_, rfl⟩ | ⟨pattern, among, _, case, rfl⟩
      · exact .inl (.inl ⟨links, among, by have := Links.case_among (links := links) ⟨0, by simp [cases_]⟩; simpa [cases_] using this⟩)
      · exact .inl (.inr (.inl ⟨pattern, among, Pattern.case_among case⟩))
    | owner known =>
      rcases linked.single known with ⟨links, among, rfl, _⟩ | ⟨pattern, among, rfl, _⟩
      · exact .inl (.inl ⟨links, among, Links.type_among⟩)
      · exact .inl (.inr (.inl ⟨pattern, among, Pattern.type_among⟩))
    | fields known is =>
      rcases linked.single known with ⟨links, among, _, _, _, rfl⟩ | ⟨pattern, among, _, case, rfl⟩
      · exact .inl (.inl ⟨links, among, by rw [show id = links.type from is]; exact Links.type_among⟩)
      · exact .inl (.inr (.inl ⟨pattern, among, (Pattern.case_type_keeps (linked.patterned _ among).1.said (List.getElem_mem case.isLt)).rests _ is⟩))
    | counts known _ is => exact .inl (linked.counts_ground known is)
    | shortcut known | signs known => exact absurd known (linked.shortcuts _ _)
    | truths _ _ known is => exact .inl (linked.truths_ground known is)
    | texts _ _ known is => obtain ⟨_, rfl, _⟩ := linked.texts _ known; exact .inr (by rw [known, show id = _ from is])
  counts := fun _ known _ is => .inl (linked.counts_ground known is)
  texts := fun _ known id is => by obtain ⟨_, rfl, _⟩ := linked.texts _ known; exact .inr (by rw [known, show id = _ from is])
  truths := fun _ _ known _ is => .inl (linked.truths_ground known is)
  recursors := fun _ _ _ known kind k => by
    rcases linked.recursor stepped.lets known kind with ⟨links, among, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, never, _⟩
    · refine ⟨.inl (.inl ⟨links, among, Links.type_among⟩), fun case h levels arguments type case_ typed => ?_⟩
      obtain ⟨_, id, cases_⟩ := (linked.stand _ among).1.k k
      have stands := (linked.stand _ among).2
      have : case = id := by simpa [Links.facts, cases_] using case_.symm
      subst this
      have known := stands.case_is ⟨0, by simp [cases_]⟩
      simp only [cases_, Fin.getElem_fin, List.getElem_cons_zero, Links.case_type, Bool.false_eq_true, ↓reduceIte] at known
      exact typed.case_alone linked.zeroed (linked.zero_apart among) stands.type_is known
    · cases k
    · cases never
  singles := fun id known => by
    obtain ⟨single, known⟩ := Option.ne_none_iff_exists'.mp known
    rcases linked.single known with ⟨links, among, rfl, _⟩ | ⟨pattern, among, rfl, _⟩
    · exact .inl (.inl ⟨links, among, Links.type_among⟩)
    · exact .inl (.inr (.inl ⟨pattern, among, Pattern.type_among⟩))
  shortcuts := fun _ _ known => absurd known (linked.shortcuts _ _)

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
theorem World.Linked.owned (linked : world.Linked chains patterns equalities) (lets : world.Lets (grounds chains patterns equalities)) : world.Owned where
  types := fun id declared known => by
    rcases lets _ _ known with (⟨links, among, inside⟩ | ⟨pattern, among, inside⟩ | ⟨equating, among, inside⟩) | ⟨_, _, _, owns⟩
    · obtain ⟨entry, there, rfl⟩ := List.mem_map.mp inside
      cases ((linked.stand _ among).2.each _ there).symm.trans known
      simp only [Links.added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at there
      rcases there with (rfl | ⟨case, _, rfl⟩) | rfl
      · exact (linked.stand _ among).1.own
      · intro name is
        cases holds : case.2 <;> simp only [Links.case_type, holds, Bool.false_eq_true, ↓reduceIte, Links.word, Term.parameters, List.mem_append, or_self] at is <;> exact names_own is
      · exact Links.recursor_type_own
    · exact (Pattern.declared_keeps (linked.patterned _ among).1 (linked.patterned _ among).2.1 inside known).own
    · exact Equating.type_own (linked.equated _ among).2 inside known
    · exact owns _ (by simp)
  values := fun id declared value known kind => by
    by_cases based : grounds chains patterns equalities id
    · rcases based with ⟨links, among, inside⟩ | ⟨pattern, among, inside⟩ | ⟨equating, among, inside⟩
      · rcases (linked.stand _ among).2.kinds inside _ known with ⟨is, _⟩ | ⟨_, _, is⟩ | ⟨_, rfl⟩ <;> first | (rw [kind] at is; cases is) | cases kind
      · rcases (linked.patterned _ among).2.1.kinds inside _ known with is | ⟨_, _, is⟩ | ⟨_, is⟩ <;> (rw [kind] at is; cases is)
      · rcases (linked.equated _ among).2.kinds inside _ known with is | ⟨_, _, is⟩ | ⟨_, is⟩ <;> (rw [kind] at is; cases is)
    · obtain ⟨_, _, by_, owns⟩ := (lets _ _ known).resolve_left based
      rw [kind] at by_; cases by_; exact owns _ (by simp)
  rules := fun _ declared _ known kind rule among' => by
    rcases linked.recursor lets known kind with ⟨links, among, is, rfl⟩ | ⟨pattern, among, is, rfl⟩ | ⟨equating, among, is, rfl⟩ <;> subst is
    · cases (linked.stand _ among).2.recursor_is.symm.trans known; exact Links.rule_own among'
    · cases (linked.patterned _ among).2.1.recursor_is.symm.trans known; exact (Pattern.rule_keeps (world := world) (linked.patterned _ among).1.said among').own
    · cases (linked.equated _ among).2.recursor_is.symm.trans known; exact Equating.rule_own among'
  counting := fun _ known => by
    obtain ⟨_, _, _, _, _, _, _, number_, zero_, successor_, truths⟩ := linked.counts _ known
    obtain ⟨_, _, _, _, _, _, _, yes_, no_⟩ := linked.truths _ _ truths
    exact ⟨⟨_, _, _, number_, zero_, successor_⟩, by rw [yes_]; rfl, by rw [no_]; rfl⟩
  signs := by simp [linked.signs]
  truths := fun _ _ known => by obtain ⟨_, _, _, _, _, _, _, rfl, rfl⟩ := linked.truths _ _ known; exact ⟨rfl, rfl⟩
  text := fun _ known => let ⟨id, is, _⟩ := linked.texts _ known; ⟨id, is⟩
  singles := fun _ _ known => by
    rcases linked.single known with ⟨links, _, _, _, _, rfl⟩ | ⟨pattern, among, _, case, rfl⟩
    · exact fun _ => names_own
    · exact (Pattern.case_type_keeps (world := world) (linked.patterned _ among).1.said (List.getElem_mem case.isLt)).own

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
/-- Each constant of these types read by the type it belongs to, and the others so. -/
noncomputable def readings (world : World) (chains : List Links) (heads : (place : Fin chains.length) → Head ζ (.inductive chains[place].chain.sig)) (patterns : List Pattern) (forms : (pattern : Pattern) → pattern ∈ patterns → Head ζ (.inductive pattern.template.sig)) (equalities : List Equating) (same : Head ζ (.inductive Eq.sig)) (others : Others ζ) : Meanings ζ where
  constant id _ levels := if own : ∃ place : Fin chains.length, id ∈ chains[place].ids then chains[own.choose].reading (heads own.choose) id levels
    else if own : ∃ pattern, ∃ _ : pattern ∈ patterns, id ∈ pattern.ids then own.choose.reading (forms _ own.choose_spec.choose) id levels
    else if own : ∃ equating ∈ equalities, id ∈ equating.ids then own.choose.reading same id levels
    else if operates : ∃ operation declared, world.declared id = some declared ∧ declared.kind = .texts operation ∧ levels.length = declared.levels.length then others.operation operates.choose
    else if world.text = some (.constant id []) ∧ levels.length = 0 then others.texts else untyped
  number count _ := others.number count
  text value _ := others.text value
  projection id field _ _ e := if ∃ pattern ∈ patterns, id = pattern.type ∧ pattern.above = false ∧ ∃ shape, pattern.cases = [shape] ∧ 0 < field ∧ field ≤ shape.fields then .proj (field - 1).toNat e else untyped
  projection_subst := by intros; split <;> simp [untyped, Expr.subst]
variable {same : Head ζ (.inductive Eq.sig)} {others : Others ζ} {heads : (place : Fin chains.length) → Head ζ (.inductive chains[place].chain.sig)} {forms : (pattern : Pattern) → pattern ∈ patterns → Head ζ (.inductive pattern.template.sig)}
theorem readings_own (linked : world.Linked chains patterns equalities) {place : Fin chains.length} {id : Int} (inside : id ∈ chains[place].ids) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} : (readings world chains heads patterns forms equalities same others).constant id levels = chains[place].reading (heads place) id levels := by
  have own : ∃ place : Fin chains.length, id ∈ chains[place].ids := ⟨place, inside⟩
  refine (dite_eq_left own).trans ?_
  exact congrArg (fun place : Fin chains.length => chains[place].reading (heads place) id levels) (apart_places linked.apart own.choose_spec inside)
theorem readings_pattern (linked : world.Linked chains patterns equalities) {pattern : Pattern} (among : pattern ∈ patterns) {id : Int} (inside : id ∈ pattern.ids) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} : (readings world chains heads patterns forms equalities same others).constant id levels = pattern.reading (forms pattern among) id levels := by
  have own : ∃ pattern, ∃ _ : pattern ∈ patterns, id ∈ pattern.ids := ⟨pattern, among, inside⟩
  refine (dite_eq_right fun ⟨place, inside'⟩ => linked.between _ (List.getElem_mem place.isLt) _ among _ inside' inside).trans ((dite_eq_left own).trans ?_)
  have is := linked.once_patterned own.choose_spec.choose among own.choose_spec.choose_spec inside
  have general : ∀ (other : Pattern) (among' : other ∈ patterns), other = pattern → other.reading (forms other among') id levels = pattern.reading (forms pattern among) id levels := by rintro _ _ rfl; rfl
  exact general _ _ is
theorem readings_equating (linked : world.Linked chains patterns equalities) {equating : Equating} (among : equating ∈ equalities) {id : Int} (inside : id ∈ equating.ids) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} : (readings world chains heads patterns forms equalities same others).constant id levels = equating.reading same id levels := by
  have own : ∃ equating ∈ equalities, id ∈ equating.ids := ⟨equating, among, inside⟩
  refine (dite_eq_right fun ⟨place, inside'⟩ => linked.beside _ among _ inside (.inl ⟨_, List.getElem_mem place.isLt, inside'⟩)).trans ((dite_eq_right fun ⟨_, among', inside'⟩ => linked.beside _ among _ inside (.inr ⟨_, among', inside'⟩)).trans ((dite_eq_left own).trans ?_))
  rw [linked.once_equated own.choose_spec.1 among own.choose_spec.2 inside]
open Classical in
/-- What is of no such type is read by none. -/
theorem readings_apart {id : Int} (apart : ¬ grounds chains patterns equalities id) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} {rest : Expr ζ ℓ 0} (is : (if operates : ∃ operation declared, world.declared id = some declared ∧ declared.kind = .texts operation ∧ levels.length = declared.levels.length then others.operation operates.choose
    else if world.text = some (.constant id []) ∧ levels.length = 0 then others.texts else untyped) = rest) : (readings world chains heads patterns forms equalities same others).constant id levels = rest :=
  (dite_eq_right fun ⟨place, inside⟩ => apart (.inl ⟨_, List.getElem_mem place.isLt, inside⟩)).trans ((dite_eq_right fun ⟨_, among, inside⟩ => apart (.inr (.inl ⟨_, among, inside⟩))).trans ((dite_eq_right fun ⟨_, among, inside⟩ => apart (.inr (.inr ⟨_, among, inside⟩))).trans is))
theorem readings_operation {id : Int} (apart : ¬ grounds chains patterns equalities id) {declared : Declared} {operation : Texts} (known : world.declared id = some declared) (kind : declared.kind = .texts operation) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} (long : levels.length = declared.levels.length) :
    (readings world chains heads patterns forms equalities same others).constant id levels = others.operation operation := by
  have operates : ∃ operation declared, world.declared id = some declared ∧ declared.kind = .texts operation ∧ levels.length = declared.levels.length := ⟨_, _, known, kind, long⟩
  refine readings_apart apart ((dite_eq_left operates).trans (congrArg (others.operation ·) ?_))
  obtain ⟨_, known', kind', _⟩ := operates.choose_spec
  cases known.symm.trans known'; exact Kind.texts.inj (kind'.symm.trans kind)
theorem readings_none {id : Int} (apart : ¬ grounds chains patterns equalities id) (untold : world.text ≠ some (.constant id [])) {declared : Declared} (known : world.declared id = some declared) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} (short : levels.length ≠ declared.levels.length) :
    (readings world chains heads patterns forms equalities same others).constant id levels = untyped :=
  readings_apart apart ((dite_eq_right fun ⟨_, _, known', _, long⟩ => short (by cases known.symm.trans known'; exact long)).trans (ite_eq_right fun is => untold is.1))
theorem readings_text (linked : world.Linked chains patterns equalities) {id : Int} (is : world.text = some (.constant id [])) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} : (readings world chains heads patterns forms equalities same others).constant id levels = if levels.length = 0 then others.texts else untyped := by
  obtain ⟨_, same, known, _⟩ := linked.texts _ is
  cases same
  refine readings_apart (linked.text_apart is) ((dite_eq_right fun ⟨_, _, known', kind, _⟩ => by cases known.symm.trans known'; cases kind).trans ?_)
  simp [is]

/-! ### The words that are of no such type -/

/-- A literal is its first case, or its second around the literal before it. -/
theorem numbers_read (linked : world.Linked chains patterns equalities) : ∃ number : Nat → {ℓ : Nat} → Expr ζ ℓ 0, (world.counting = none → ∀ count {ℓ : Nat}, (number count : Expr ζ ℓ 0) = untyped) ∧ ∀ counting, world.counting = some counting → ∃ (place : Fin chains.length) (zero successor : Fin chains[place].cases.length),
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
theorem operations_read (linked : world.Linked chains patterns equalities) (η : Head ζ (.inductive (Chain.lettered letters).sig)) : ∃ operation : Texts → {ℓ : Nat} → Expr ζ ℓ 0, (∀ {ℓ : Nat}, (operation .joined : Expr ζ ℓ 0) = Chain.joining η) ∧ (world.truths = none → ∀ {ℓ : Nat}, (operation .equal : Expr ζ ℓ 0) = Chain.joining η) ∧ ∀ yes no, world.truths = some (yes, no) → ∃ (place : Fin chains.length) (one two : Fin chains[place].cases.length),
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
theorem text_stands {E : Env ζ} (sane : E ⊢ ok) (linked : world.Linked chains patterns equalities) (lets : world.Lets (grounds chains patterns equalities)) {η : Head ζ (.inductive (Chain.lettered letters).sig)} (at_ : (E.get η).block = (Chain.lettered letters).block ζ) {M : Meanings ζ} {id : Int} (is : world.text = some (.constant id []))
    (constant : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = if levels.length = 0 then Chain.texts η else untyped) (text : ∀ value {ℓ : Nat}, (M.text value : Expr ζ ℓ 0) = Chain.spelled η (letters_of value)) (projection : ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped) : Stands E M world id := by
  obtain ⟨_, same, known, blockless⟩ := linked.texts _ is
  cases same
  have apart := linked.text_apart is
  have only {other : Declared} (is : world.declared id = some other) : other = ⟨[], .sort (.successor .zero), .postulate⟩ := Option.some.inj (is.symm.trans known)
  have never {other : Declared} {Any : Prop} (is : world.declared id = some other) (kind : other.kind ≠ .postulate) : Any := absurd (congrArg Declared.kind (only is)) kind
  exact {
    long := fun other is _ _ _ good levels _ typed => by
      cases only is
      by_contra short
      rw [constant, ite_eq_right (show ¬ levels.length = 0 from short), Links.untyped_closed] at typed; exact untyped_is sane good typed
    type := fun other is _ levels long => by
      cases only is
      rw [constant, ite_eq_left (show levels.length = 0 from long)]; exact Chain.texts_typed at_
    value := fun _ _ is kind => never is (by simp [kind])
    iota := fun _ _ is kind => never is (by simp [kind])
    proofs := fun _ _ _ known kind _ of => by
      rcases linked.recursor lets known kind with ⟨links, among, _, rfl⟩ | ⟨pattern, among, _, rfl⟩ | ⟨equating, among, _, rfl⟩
      · exact absurd (.inl ⟨links, among, by rw [← of]; exact Links.type_among⟩) apart
      · exact absurd (.inr (.inl ⟨pattern, among, by rw [← of]; exact Pattern.type_among⟩)) apart
      · exact absurd (.inr (.inr ⟨equating, among, by rw [← of]; exact Equating.type_among⟩)) apart
    quotient := fun _ _ _ is kind => never is (by simp [kind])
    joined := fun _ is kind => never is (by simp [kind])
    compared := fun _ _ _ is kind => never is (by simp [kind])
    shortcut := fun _ _ known => absurd known (linked.shortcuts _ _)
    counts := fun _ known is => absurd (linked.counts_ground known (.inl (by rw [is]; rfl))) apart
    texts := fun _ _ _ value => by
      rw [text, Term.means, Term.meant, List.map_nil, constant]; exact Chain.spelled_typed at_ sane .nil
    single := fun _ known => by simp [World.single, blockless] at known
    part := fun field => .inl (projection field) }

variable {E : Env ζ} {M : Meanings ζ} {ℓ n : Nat} {η : Head ζ (.inductive (Chain.lettered letters).sig)}
/-- An expression each weakening of which is itself. -/
theorem closed_is {e : {n : Nat} → Expr ζ ℓ n} (still : ∀ {n m : Nat} {σ : Subst ζ ℓ n m}, (e (n := n)).subst σ = e) : (e (n := 0)).wkClosed = e (n := n) := by rw [← Expr.subst_closed _ (fun v => v.elim0)]; exact still
/-- What joins and compares texts does so in MetaLean. -/
theorem operated (sane : E ⊢ ok) (linked : world.Linked chains patterns equalities) (at_ : (E.get η).block = (Chain.lettered letters).block ζ) (each : ∀ place, (E.get (heads place)).block = chains[place].chain.block ζ) (read : ∀ place : Fin chains.length, chains[place].Read M (heads place)) {operation : Texts → {ℓ : Nat} → Expr ζ ℓ 0}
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
theorem World.Linked.alone (linked : world.Linked chains patterns equalities) (lets : world.Lets (grounds chains patterns equalities)) {place : Fin chains.length} : chains[place].Alone world where
  blocks := fun id inside apart => by
    by_contra known
    rcases linked.blocks id known with ⟨other, among, is⟩ | ⟨pattern, among, is⟩ | ⟨equating, among, is⟩
    · obtain ⟨place', low, rfl⟩ := List.getElem_of_mem among
      have := apart_places linked.apart (one := place) (other := ⟨place', low⟩) inside (by rw [is]; exact Links.type_among)
      subst this; exact apart is
    · exact linked.between _ (List.getElem_mem place.isLt) _ among _ inside (is ▸ Pattern.type_among)
    · exact linked.beside _ among _ (is ▸ Equating.type_among) (.inl ⟨_, List.getElem_mem place.isLt, inside⟩)
  shortcut := fun _ _ => linked.shortcuts _
  text := fun id inside is => linked.text_apart is (.inl ⟨_, List.getElem_mem place.isLt, inside⟩)
  proofs := fun _ _ _ known kind k of => by
    rcases linked.recursor lets known kind with ⟨other, among, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨equating, among, _, rfl⟩
    · obtain ⟨place', low, rfl⟩ := List.getElem_of_mem among
      have := apart_places linked.apart (one := place) (other := ⟨place', low⟩) of Links.type_among
      subst this; exact ⟨rfl, ((linked.stand _ among).1.k k).1⟩
    · cases k
    · exact absurd (.inl ⟨_, List.getElem_mem place.isLt, of⟩) (linked.beside _ among _ Equating.type_among)
theorem World.Linked.alone_patterned (linked : world.Linked chains patterns equalities) (lets : world.Lets (grounds chains patterns equalities)) {pattern : Pattern} (among : pattern ∈ patterns) : pattern.Alone world where
  blocks := fun id inside apart => by
    by_contra known
    rcases linked.blocks id known with ⟨links, among', is⟩ | ⟨other, among', is⟩ | ⟨equating, among', is⟩
    · exact linked.between _ among' _ among _ (is ▸ Links.type_among) inside
    · obtain rfl := linked.once_patterned among' among (is ▸ Pattern.type_among) inside; exact apart is
    · exact linked.beside _ among' _ (is ▸ Equating.type_among) (.inr ⟨_, among, inside⟩)
  shortcut := fun _ _ => linked.shortcuts _
  text := fun id inside is => linked.text_apart is (.inr (.inl ⟨_, among, inside⟩))
  proofs := fun _ _ _ known kind k => by
    rcases linked.recursor lets known kind with ⟨links, among', _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨equating, among', _, rfl⟩
    · exact linked.between _ among' _ among _ Links.type_among
    · cases k
    · exact fun inside => linked.beside _ among' _ Equating.type_among (.inr ⟨_, among, inside⟩)
  counts := fun _ known id inside is => by
    obtain ⟨links, among', _, _, _, _, _, number_, _⟩ := linked.counts _ known
    rw [number_] at is; injection is with is
    exact linked.between _ among' _ among _ (is ▸ Links.type_among) inside

theorem World.Linked.alone_equated (linked : world.Linked chains patterns equalities) (lets : world.Lets (grounds chains patterns equalities)) {equating : Equating} (among : equating ∈ equalities) : equating.Alone world where
  blocks := fun id inside apart => by
    by_contra known
    rcases linked.blocks id known with ⟨links, among', is⟩ | ⟨pattern, among', is⟩ | ⟨other, among', is⟩
    · exact linked.beside _ among _ inside (.inl ⟨_, among', is ▸ Links.type_among⟩)
    · exact linked.beside _ among _ inside (.inr ⟨_, among', is ▸ Pattern.type_among⟩)
    · obtain rfl := linked.once_equated among' among (is ▸ Equating.type_among) inside; exact apart is
  shortcut := fun _ _ => linked.shortcuts _
  text := fun id inside is => linked.text_apart is (.inr (.inr ⟨_, among, inside⟩))
  proofs := fun _ _ _ known kind k of => by
    rcases linked.recursor lets known kind with ⟨links, among', _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨other, among', _, rfl⟩
    · exact absurd (.inl ⟨_, among', Links.type_among⟩) (linked.beside _ among _ of)
    · cases k
    · obtain rfl := linked.once_equated among' among Equating.type_among of; rfl
  counts := fun _ known id inside is => by
    obtain ⟨links, among', _, _, _, _, _, number_, _⟩ := linked.counts _ known
    rw [number_] at is; injection is with is
    exact linked.beside _ among _ inside (.inl ⟨_, among', is ▸ Links.type_among⟩)

theorem World.Linked.blocks_ground (linked : world.Linked chains patterns equalities) {id : Int} (blocked : world.block id ≠ none) : grounds chains patterns equalities id :=
  (linked.blocks id blocked).imp (fun ⟨links, among, is⟩ => ⟨links, among, is ▸ Links.type_among⟩) (Or.imp (fun ⟨pattern, among, is⟩ => ⟨pattern, among, is ▸ Pattern.type_among⟩) fun ⟨equating, among, is⟩ => ⟨equating, among, is ▸ Equating.type_among⟩)
theorem World.Linked.based (linked : world.Linked chains patterns equalities) (lets : world.Lets (grounds chains patterns equalities)) : world.Based (world.ground chains patterns equalities) where
  recursors := fun _ _ _ known kind => by
    rcases linked.recursor lets known kind with ⟨links, among, _, rfl⟩ | ⟨pattern, among, _, rfl⟩ | ⟨equating, among, _, rfl⟩
    · exact .inl (.inl ⟨links, among, Links.type_among⟩)
    · exact .inl (.inr (.inl ⟨pattern, among, Pattern.type_among⟩))
    · exact .inl (.inr (.inr ⟨equating, among, Equating.type_among⟩))
  singles := fun id known => .inl (linked.blocks_ground fun none_ => known (by simp [World.single, none_]))
  shortcuts := fun _ _ known => absurd known (linked.shortcuts _ _)
  counts := fun _ known _ is => .inl (linked.counts_ground known (.inl is))
  texts := fun _ known id is => by obtain ⟨_, rfl, _⟩ := linked.texts _ known; exact .inr (by rw [known, show id = _ from is])
/-- MetaLean's equality, as one of the types an environment is asked to declare. -/
def equality_declarable : Declarable := ⟨Eq.sig, fun _ => Eq.block⟩
theorem equality_declarable_right : equality_declarable.Right := ⟨fun E _ => Eq.wf E, Eq.block_map⟩
/-- Where each of these types is declared in an environment, and what the counts and what joins or compares texts are there. -/
structure Placed (world : World) (chains : List Links) (patterns : List Pattern) {ζ : Sigs} (E : Env ζ) where
  sane : E ⊢ ok
  text : Head ζ (.inductive (Chain.lettered letters).sig)
  text_at : (E.get text).block = (Chain.lettered letters).block ζ
  same : Head ζ (.inductive Eq.sig)
  same_at : (E.get same).block = Eq.block
  heads : (place : Fin chains.length) → Head ζ (.inductive chains[place].chain.sig)
  each : ∀ place, (E.get (heads place)).block = chains[place].chain.block ζ
  forms : (pattern : Pattern) → pattern ∈ patterns → Head ζ (.inductive pattern.template.sig)
  formed : ∀ (pattern : Pattern) (among : pattern ∈ patterns), (E.get (forms pattern among)).block = (pattern.text ζ).block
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
/-- What the words of the world are read as there. -/
noncomputable def Placed.words {E : Env ζ} (placed : Placed world chains patterns E) (equalities : List Equating) : Meanings ζ :=
  readings world chains placed.heads patterns placed.forms equalities placed.same ⟨Chain.texts placed.text, fun value {_} => Chain.spelled placed.text (letters_of value), placed.operation, placed.number⟩
/-- An environment without axioms of its own that declares them all. -/
theorem World.Linked.placed (linked : world.Linked chains patterns equalities) : ∃ (ζ : Sigs) (E : Env ζ), (∃ since : Env.Prefix ClassicalEnv.E E, since.Forall (¬IsAxiom ·)) ∧ Nonempty (Placed world chains patterns E) := by
  -- an environment that declares each of these types, those of both kinds, the equality and the texts
  obtain ⟨_, _, grown, each⟩ := Declarable.declared (fun links : Links => links.chain.declarable) chains (fun links _ => links.chain.declarable_right) ClassicalEnv.wf₇ ⟨.refl, .refl⟩
  obtain ⟨_, _, grown', each'⟩ := Declarable.declared (fun chain : Chain => chain.declarable) [.lettered letters] (fun chain _ => chain.declarable_right) grown.sane grown.since
  obtain ⟨_, _, grown'', each''⟩ := Declarable.declared id [equality_declarable] (fun one among => List.mem_singleton.mp among ▸ equality_declarable_right) grown'.sane grown'.since
  obtain ⟨ζ, E, last, patterned⟩ := Declarable.declared Pattern.declarable patterns (fun pattern among => Pattern.declarable_right (linked.patterned _ among).1) grown''.sane grown''.since
  have sane := last.sane
  obtain ⟨text, text_at⟩ := last.keeps _ (Chain.lettered letters).declarable_right (grown''.keeps _ (Chain.lettered letters).declarable_right (each' _ (List.mem_singleton_self _)))
  obtain ⟨same, same_at⟩ : ∃ same : Head ζ (.inductive Eq.sig), (E.get same).block = Eq.block := last.keeps _ equality_declarable_right (each'' _ (List.mem_singleton_self _))
  obtain ⟨heads, each⟩ : ∃ heads : (place : Fin chains.length) → Head ζ (.inductive chains[place].chain.sig), ∀ place, (E.get (heads place)).block = chains[place].chain.block ζ :=
    Classical.axiomOfChoice fun place : Fin chains.length => last.keeps _ chains[place].chain.declarable_right (grown''.keeps _ chains[place].chain.declarable_right (grown'.keeps _ chains[place].chain.declarable_right (each _ (List.getElem_mem place.isLt))))
  let forms : (pattern : Pattern) → pattern ∈ patterns → Head ζ (.inductive pattern.template.sig) := fun pattern among => (patterned pattern among).choose
  have formed : ∀ (pattern : Pattern) (among : pattern ∈ patterns), (E.get (forms pattern among)).block = (pattern.text ζ).block := fun pattern among => (patterned pattern among).choose_spec
  obtain ⟨number, uncounted, numbers⟩ := numbers_read (heads := heads) linked
  obtain ⟨operation, joins, untrue, compares⟩ := operations_read (heads := heads) linked text
  exact ⟨ζ, E, last.since, ⟨⟨sane, text, text_at, same, same_at, heads, each, forms, formed, number, uncounted, numbers, operation, joins, untrue, compares⟩⟩⟩
theorem World.Linked.unfielded (linked : world.Linked chains patterns equalities) {E : Env ζ} (placed : Placed world chains patterns E) : ∀ id, world.single id = none → ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), (placed.words equalities).projection id field e = untyped := fun id none_ field {_ _} e => ite_eq_right fun ⟨pattern, among, is, _, shape, one, _⟩ => by
    have := (linked.patterned _ among).2.1.block
    subst is
    rw [World.single, this] at none_
    simp [Block.single, Pattern.block, one] at none_
/-- The ground stands there, however the constants of no ground are read, and what joins or compares texts does once it is read so. -/
theorem World.Linked.grounded (linked : world.Linked chains patterns equalities) (lets : world.Lets (grounds chains patterns equalities)) {E : Env ζ} (placed : Placed world chains patterns E) (constant : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0)
    (reads : ∀ id, world.ground chains patterns equalities id → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), constant id levels = (placed.words equalities).constant id levels) :
    (∀ id, world.ground chains patterns equalities id → Stands E ((placed.words equalities).but constant) world id) ∧ ∀ id declared operation, world.declared id = some declared → declared.kind = .texts operation →
      (∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), constant id levels = (placed.words equalities).constant id levels) → Operated E ((placed.words equalities).but constant) world id declared operation := by
  obtain ⟨sane, text, text_at, same, same_at, heads, each, forms, formed, number, uncounted, numbers, operation, joins, untrue, compares⟩ := placed
  let M := Meanings.but (Placed.words ⟨sane, text, text_at, same, same_at, heads, each, forms, formed, number, uncounted, numbers, operation, joins, untrue, compares⟩ equalities) constant
  have projection : ∀ id, (∀ pattern ∈ patterns, id ≠ pattern.type) → ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped := fun _ apart _ {_ _} _ => ite_eq_right fun ⟨_, among, is, _⟩ => apart _ among is
  have read : ∀ place : Fin chains.length, chains[place].Read M (heads place) := fun place => Links.reading_is (linked.stand _ (List.getElem_mem place.isLt)).1
    (fun id inside {_} levels => (reads _ (.inl (.inl ⟨_, List.getElem_mem place.isLt, inside⟩)) levels).trans (readings_own linked inside))
    fun _ inside => projection _ fun _ among same => linked.between _ (List.getElem_mem place.isLt) _ among _ inside (same ▸ Pattern.type_among)
  have text_is : ∀ {id}, world.text = some (.constant id []) → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = if levels.length = 0 then Chain.texts text else untyped :=
    fun {_} is {_} levels => (reads _ (.inr is) levels).trans (readings_text linked is)
  have counted : ∀ place : Fin chains.length, chains[place].Counted M world := fun place => ⟨fun counting known id inside is => by
    obtain ⟨other, zero, successor, names, holds, holds', number_, zero_, successor_, reads⟩ := numbers _ known
    rw [number_] at is
    injection is with is
    subst is
    cases apart_places linked.apart inside Links.type_among
    have word_ := fun (case : Fin chains[place].cases.length) {ℓ : Nat} => ((read place).case_ case ([] : List (Metalean.Level ℓ))).trans (ite_eq_left (by rw [names]; rfl))
    refine ⟨rfl, names, zero, successor, holds, holds', zero_, successor_, fun {_} => ⟨reads.1.trans (word_ zero).symm, fun count => (reads.2 count).trans ?_⟩⟩
    rw [word_ successor]; rfl⟩
  have formed_ : ∀ (pattern : Pattern) (among : pattern ∈ patterns), pattern.Read M (forms pattern among) := fun pattern among => Pattern.reading_is (linked.patterned _ among).1
    fun id inside {_} levels => (reads _ (.inl (.inr (.inl ⟨_, among, inside⟩))) levels).trans (readings_pattern linked among inside)
  have fielded : ∀ pattern ∈ patterns, pattern.Fielded M := fun pattern among => {
    type := fun apart shape one place low {_ _} e => (ite_eq_left ⟨pattern, among, rfl, apart, shape, one, by omega, by omega⟩).trans (by rw [show ((place : Int) + 1 - 1).toNat = place by omega])
    hidden := fun above _ {_ _} _ => ite_eq_right fun ⟨_, among', same, apart, _⟩ => by
      obtain rfl := linked.once_patterned among among' Pattern.type_among (same ▸ Pattern.type_among)
      exact absurd (above.symm.trans apart) nofun
    part := fun id _ field => by
      by_cases is : ∃ pattern ∈ patterns, id = pattern.type ∧ pattern.above = false ∧ ∃ shape, pattern.cases = [shape] ∧ 0 < field ∧ field ≤ shape.fields
      · exact .inr fun {_ _} _ => ite_eq_left is
      · exact .inl fun {_ _} _ => ite_eq_right is }
  refine ⟨fun id based => ?_, fun id declared what known kind here => ?_⟩
  · rcases based with (⟨links, among, inside⟩ | ⟨pattern, among, inside⟩ | ⟨equating, among, inside⟩) | is
    · obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
      obtain ⟨right, declared⟩ := linked.stand _ among
      exact Links.all_stand (each ⟨place, low⟩) sane right declared (linked.alone lets (place := ⟨place, low⟩)) (read ⟨place, low⟩) (counted ⟨place, low⟩) linked.zeroed id inside
    · obtain ⟨right, declared, _⟩ := linked.patterned _ among
      exact Pattern.all_stand (formed _ among) sane right declared (linked.alone_patterned lets among) (formed_ _ among) (fielded _ among) linked.zeroed id inside
    · obtain ⟨right, declared⟩ := linked.equated _ among
      exact Equating.all_stand same_at sane right declared (linked.alone_equated lets among) (Equating.reading_is right fun id inside {_} levels => (reads _ (.inl (.inr (.inr ⟨_, among, inside⟩))) levels).trans (readings_equating linked among inside)) (fun id inside => projection id fun _ among' is => linked.beside _ among _ inside (.inr ⟨_, among', is ▸ Pattern.type_among⟩)) id inside
    · exact text_stands sane linked lets text_at is (text_is is) (fun _ {_} => rfl) (projection id fun _ among same => linked.text_apart is (.inr (.inl ⟨_, among, same ▸ Pattern.type_among⟩)))
  · have apart : ¬ grounds chains patterns equalities id := fun inside => by
      rcases inside with ⟨links, among, inside⟩ | ⟨pattern, among, inside⟩ | ⟨equating, among, inside⟩
      · rcases (linked.stand _ among).2.kinds inside _ known with ⟨is, _⟩ | ⟨_, _, is⟩ | ⟨_, rfl⟩ <;> first | (rw [kind] at is; cases is) | cases kind
      · rcases (linked.patterned _ among).2.1.kinds inside _ known with is | ⟨_, _, is⟩ | ⟨_, is⟩ <;> (rw [kind] at is; cases is)
      · rcases (linked.equated _ among).2.kinds inside _ known with is | ⟨_, _, is⟩ | ⟨_, is⟩ <;> (rw [kind] at is; cases is)
    have untold : world.text ≠ some (.constant id []) := fun is => by
      obtain ⟨_, same, known', _⟩ := linked.texts _ is
      cases same; cases known.symm.trans known'; cases kind
    refine operated (heads := heads) sane linked text_at each read joins compares (fun id is {_} => text_is is []) (fun _ {_} => rfl) fun {_} levels => (here levels).trans ?_
    split
    · next long => exact readings_operation apart known kind long
    · next short => exact readings_none apart untold known short

/-- No term is a proof of `∀ A: Prop, A` in a world of definitions, laws, opaque values, types whose cases hold nothing or one value of the type itself, types with parameters, texts and the counts' literals, some of them promised first, where a value of its type vouches for whatever else is only supposed. -/
theorem consistent_linked {vouching : Int → Option Term} (linked : world.Linked chains patterns []) (stepped : world.Stepped all (grounds chains patterns [])) (vouched : world.Vouched all (fun id => world.block id ≠ none ∨ world.text = some (.constant id [])) vouching) : ¬ ∃ proof, Typed world .none proof falsehood := by
  have told := linked.told (vouched.stepped stepped)
  have valued := vouched.valued (ground := world.ground chains patterns []) fun id => Or.imp_left linked.blocks_ground
  obtain ⟨ζ, E, ⟨since, axiomless⟩, ⟨placed⟩⟩ := linked.placed
  have shut : world.Shut := linked.settled.shut (linked.owned stepped.lets)
  obtain ⟨based, operated⟩ := linked.grounded stepped.lets placed (told.constants (placed.words [])) fun _ is {_} _ => told.ground_is (.inl is)
  exact consistent_standing since axiomless placed.sane shut (told.stands placed.sane shut valued (linked.unfielded placed) based fun id declared what known kind => operated id declared what known kind fun {_} _ => told.ground_is (.inr ⟨_, _, known, kind⟩))
#print axioms consistent_linked
/-- No term is a proof of `∀ A: Prop, A` in such a world with equalities too, whose declarations came one after the other: none has taken the place of a promise after something else was let in by that. -/
theorem consistent_timed {values : Int → Option Term} {before : Int → Int → Prop} (linked : world.Linked chains patterns equalities) (timed : world.Timed (grounds chains patterns equalities) values before) (supposes_nothing : ∀ id declared, world.declared id = some declared → declared.kind = .postulate → world.block id ≠ none ∨ world.text = some (.constant id [])) : ¬ ∃ proof, Typed world .none proof falsehood := by
  obtain ⟨ζ, E, ⟨since, axiomless⟩, ⟨placed⟩⟩ := linked.placed
  have lets := timed.lets
  have shut : world.Shut := linked.settled.shut (linked.owned timed.lets)
  have based := linked.based timed.lets
  have timed := timed.wider (more := world.ground chains patterns equalities) fun _ => .inl
  obtain ⟨stands, operated⟩ := linked.grounded lets placed (timed.constants (placed.words equalities)) fun _ is {_} _ => timed.ground_is (.inl is)
  exact consistent_standing since axiomless placed.sane shut (timed.stands placed.sane shut based (fun id apart => linked.unfielded placed id (by_contra fun is => apart (based.singles id is))) (fun id declared known kind => (supposes_nothing id declared known kind).imp linked.blocks_ground fun is => is) stands fun id declared what known kind => operated id declared what known kind fun {_} _ => timed.ground_is (.inr ⟨_, _, known, kind⟩))
#print axioms consistent_timed
/-- The same where nothing else is only supposed: what `World.Came.linked` gives. -/
theorem consistent_linked_plain (linked : world.Linked chains patterns []) (stepped : world.Stepped all (grounds chains patterns [])) (supposes_nothing : ∀ id declared, world.declared id = some declared → declared.kind = .postulate → world.block id ≠ none ∨ world.text = some (.constant id [])) : ¬ ∃ proof, Typed world .none proof falsehood :=
  consistent_linked linked stepped (stepped.vouched supposes_nothing)
#print axioms consistent_linked_plain
end Language.Kernel
