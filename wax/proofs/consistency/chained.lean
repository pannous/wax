/- Worlds of declarations, promises, types whose cases hold nothing or one value of the type itself, and the counts prove no falsehood. -/
import links_stand
import consistent
namespace Language.Kernel
open Metalean

/-- A world with such types, as let in one by one: the steps of declarations alone, that of a type of this kind with its recursor, and that of the counts. The declarations of a type are under ids of their own: a case and the recursor new, the type new or in the place of its promise. What they name is among them. -/
inductive World.CameChained : World → Dependences → (Int → Prop) → List Links → Prop
  | same : World.CameChained World.empty (fun _ => none) (fun _ => False) []
  | declares {world : World} {all : Dependences} {waits : Int → Prop} {chains : List Links} {id : Int} {declared : Declared} {own : Prop} {law : Bool} {offered : Option Term} : World.CameChained world all waits chains → world.Free id declared → (world.declared id ≠ none → waits id) → declared.kind.By law offered → Licensed world .none declared law offered →
      (∀ used, Uses (declared.type :: offered.toList) used → ¬ all.Reaches used id) → (world.with id declared).Settled → World.CameChained (world.with id declared) (all.with id ⟨Uses (declared.type :: offered.toList), own⟩) (fun other => waits other ∧ other ≠ id) chains
  | promises {world : World} {all : Dependences} {waits : Int → Prop} {chains : List Links} {id : Int} {declared : Declared} : World.CameChained world all waits chains → world.Free id declared → (world.declared id ≠ none → waits id) → declared.kind = .postulate → Licensed world .none declared false none →
      (∀ used, declared.type.uses used → ¬ all.Reaches used id) → (world.with id declared).Settled → World.CameChained (world.with id declared) (all.with id ⟨Uses [declared.type], True⟩) (fun other => waits other ∨ other = id) chains
  | chain {world larger : World} {all more : Dependences} {waits waits' : Int → Prop} {chains : List Links} {links : Links} : World.CameChained world all waits chains → links.Right → (∀ one ∈ links.added, world.Free one.1 one.2.1) → (∀ id ∈ links.ids, id ≠ links.type → world.declared id = none) →
      larger = world.grown links.added → (∀ id, id ∉ links.ids → more id = all id) → (∀ id ∈ links.ids, ∀ used, more.Names id used → id = links.recursor ∧ used ∈ links.ids ∧ used ≠ links.recursor) → larger.Settled → World.CameChained larger more waits' (links :: chains)

/-- What such a world holds: each type it was let in with, no two of them sharing an id, and no other type with cases, nor counts, texts, truths and what comes with them. -/
structure World.Linked (world : World) (chains : List Links) : Prop where
  settled : world.Settled
  stand : ∀ links ∈ chains, links.Right ∧ links.Declared world
  apart : chains.Pairwise fun one other => ∀ id ∈ one.ids, id ∉ other.ids
  blocks : ∀ id, world.block id ≠ none → ∃ links ∈ chains, id = links.type
  counts : world.counting = none
  texts : world.text = none
  truths : world.truths = none
  signs : world.signs = none
  shortcuts : ∀ id kind, ¬ world.shortcut id kind
/-- The constants of these types. -/
def grounds (chains : List Links) (id : Int) : Prop := ∃ links ∈ chains, id ∈ links.ids
variable {world larger : World} {all more : Dependences} {chains : List Links} {links : Links}
/-- None of them gives way to another declaration. -/
theorem World.Linked.kept (linked : world.Linked chains) {id : Int} {declared : Declared} (free : world.Free id declared) : ¬ grounds chains id := fun ⟨links, among, inside⟩ => by
  have stands := (linked.stand _ among).2
  obtain ⟨one, inside', rfl⟩ := List.mem_map.mp inside
  have known := stands.each _ inside'
  have := (free.1 _ known).1
  rcases stands.kinds inside _ known with ⟨_, is⟩ | ⟨_, _, is⟩ | ⟨_, is⟩
  · have := free.2; rw [is, stands.block] at this; cases this
  · rw [this] at is; cases is
  · have := (congrArg Declared.kind this).symm.trans (congrArg Declared.kind is); cases this
theorem World.Linked.with (linked : world.Linked chains) {id : Int} {declared : Declared} (free : world.Free id declared) (settled : (world.with id declared).Settled) : (world.with id declared).Linked chains where
  settled := settled
  stand := fun links among => ⟨(linked.stand _ among).1, fun one inside => by
    rw [World.with_apart fun same => linked.kept free ⟨links, among, by rw [← same]; exact List.mem_map_of_mem inside⟩]; exact (linked.stand _ among).2.each _ inside, (linked.stand _ among).2.block⟩
  apart := linked.apart
  blocks := linked.blocks
  counts := linked.counts
  texts := linked.texts
  truths := linked.truths
  signs := linked.signs
  shortcuts := linked.shortcuts

/-! ### A world grown by more declarations at once -/

theorem grown_apart : ∀ {added : List (Int × Entry)} {world : World} {id : Int}, id ∉ added.map (·.1) → (world.grown added).declared id = world.declared id ∧ (world.grown added).block id = world.block id
  | [], _, _, _ => ⟨rfl, rfl⟩
  | one :: added, world, id, apart => by
    simp only [List.map_cons, List.mem_cons, not_or] at apart
    obtain ⟨a, b⟩ := grown_apart (world := world.with one.1 one.2.1 one.2.2) apart.2
    exact ⟨a.trans (World.with_apart apart.1), b.trans (World.with_block_apart apart.1)⟩
theorem grown_here : ∀ {added : List (Int × Entry)} {world : World}, (added.map (·.1)).Nodup → ∀ one ∈ added, (world.grown added).declared one.1 = some one.2.1 ∧ (world.grown added).block one.1 = (match one.2.2 with | none => world.block one.1 | some block => some block)
  | first :: added, world, distinct, one, among => by
    simp only [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp among with rfl | among
    · obtain ⟨a, b⟩ := grown_apart (world := world.with one.1 one.2.1 one.2.2) distinct.1
      exact ⟨a.trans World.with_here, b.trans (by cases is : one.2.2 <;> simp [World.with])⟩
    · obtain ⟨a, b⟩ := grown_here (world := world.with first.1 first.2.1 first.2.2) distinct.2 one among
      have apart : one.1 ≠ first.1 := fun same => distinct.1 (same ▸ List.mem_map_of_mem among)
      exact ⟨a, b.trans (by rw [World.with_block_apart apart])⟩
theorem grown_rest : ∀ {added : List (Int × Entry)} {world : World}, (world.grown added).counting = world.counting ∧ (world.grown added).text = world.text ∧ (world.grown added).truths = world.truths ∧ (world.grown added).signs = world.signs ∧ (world.grown added).shortcut = world.shortcut ∧ (world.grown added).made = world.made
  | [], _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | one :: added, world => grown_rest (added := added) (world := world.with one.1 one.2.1 one.2.2)
theorem grown_within {added : List (Int × Entry)} (distinct : (added.map (·.1)).Nodup) (free : ∀ one ∈ added, world.Free one.1 one.2.1) : world.Within (world.grown added) where
  declared := fun {id names type kind} is => by
    by_cases among : id ∈ added.map (·.1)
    · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
      have := ((free _ inside).1 _ is).1
      injection this with a b c
      exact ⟨one.2.1.kind, by rw [(grown_here distinct _ inside).1, a, b], .inl c⟩
    · exact ⟨kind, by rw [(grown_apart among).1, is], .inr rfl⟩
  block := fun {id block} is => by
    by_cases among : id ∈ added.map (·.1)
    · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among; rw [(free _ inside).2] at is; cases is
    · rw [(grown_apart among).2, is]
  shortcut := fun is => by rw [grown_rest.2.2.2.2.1]; exact is
  counting := fun is => by rw [grown_rest.1]; exact is
  signs := fun is => by rw [grown_rest.2.2.2.1]; exact is
  text := fun is => by rw [grown_rest.2.1]; exact is
  truths := fun is => by rw [grown_rest.2.2.1]; exact is
  made := fun is => by rw [grown_rest.2.2.2.2.2]; exact is

/-! ### Every such world holds so -/

theorem World.Linked.chain (linked : world.Linked chains) (right : links.Right) (free : ∀ one ∈ links.added, world.Free one.1 one.2.1) (settled : (world.grown links.added).Settled) : (world.grown links.added).Linked (links :: chains) where
  settled := settled
  stand := fun other among => by
    rcases List.mem_cons.mp among with rfl | among
    · exact ⟨right, fun one inside => (grown_here right.apart _ inside).1, (grown_here right.apart _ List.mem_cons_self).2⟩
    · have apart : ∀ id ∈ other.ids, id ∉ links.added.map (·.1) := fun id inside inside' => by
        obtain ⟨one, there, rfl⟩ := List.mem_map.mp inside'; exact linked.kept (free _ there) ⟨other, among, inside⟩
      exact ⟨(linked.stand _ among).1, fun one inside => (grown_apart (apart _ (List.mem_map_of_mem inside))).1.trans ((linked.stand _ among).2.each _ inside), (grown_apart (apart _ Links.type_among)).2.trans (linked.stand _ among).2.block⟩
  apart := List.pairwise_cons.mpr ⟨fun other among id inside inside' => by obtain ⟨one, there, rfl⟩ := List.mem_map.mp inside; exact linked.kept (free _ there) ⟨other, among, inside'⟩, linked.apart⟩
  blocks := fun id known => by
    by_cases among : id ∈ links.added.map (·.1)
    · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
      have := (grown_here (world := world) right.apart _ inside).2
      simp only [Links.added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at inside
      rcases inside with (rfl | ⟨_, inside, rfl⟩) | rfl
      · exact ⟨links, List.mem_cons_self, rfl⟩
      · rw [this] at known; exact absurd (free (_, _, none) (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem inside)))).2 known
      · rw [this] at known; exact absurd (free (_, _, none) (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))).2 known
    · rw [(grown_apart among).2] at known
      obtain ⟨other, inside, is⟩ := linked.blocks _ known
      exact ⟨other, List.mem_cons_of_mem _ inside, is⟩
  counts := grown_rest.1.trans linked.counts
  texts := grown_rest.2.1.trans linked.texts
  truths := grown_rest.2.2.1.trans linked.truths
  signs := grown_rest.2.2.2.1.trans linked.signs
  shortcuts := by rw [grown_rest.2.2.2.2.1]; exact linked.shortcuts
theorem World.Stepped.chain (stepped : world.Stepped all (grounds chains)) (right : links.Right) (free : ∀ one ∈ links.added, world.Free one.1 one.2.1) (still : ∀ id, id ∉ links.ids → more id = all id) (names : ∀ id ∈ links.ids, ∀ used, more.Names id used → id = links.recursor ∧ used ∈ links.ids ∧ used ≠ links.recursor) :
    (world.grown links.added).Stepped more (grounds (links :: chains)) where
  each := fun id declared known => by
    by_cases among : id ∈ links.ids
    · exact .inl ⟨links, List.mem_cons_self, among⟩
    · rw [(grown_apart among).1] at known
      rcases stepped.each _ _ known with ⟨other, inside, among⟩ | ⟨law, offered, by_, licensed, all_names⟩
      · exact .inl ⟨other, List.mem_cons_of_mem _ inside, among⟩
      · exact .inr ⟨law, offered, by_, licensed.wider (grown_within right.apart free), fun used uses => by rw [Dependences.Names, still _ among]; exact all_names used uses⟩
  founded := by
    have leaf : ∀ id ∈ links.ids, id ≠ links.recursor → Acc (fun used id => more.Names id used) id := fun id among not => ⟨_, fun used is => absurd (names _ among _ is).1 not⟩
    have own : ∀ id ∈ links.ids, Acc (fun used id => more.Names id used) id := fun id among => ⟨_, fun used is => let ⟨_, inside, not⟩ := names _ among _ is; leaf _ inside not⟩
    refine ⟨fun id => ?_⟩
    induction stepped.founded.apply id with
    | intro id _ ih =>
      by_cases among : id ∈ links.ids
      · exact own _ among
      · exact ⟨_, fun used is => ih used (by rwa [Dependences.Names, still _ among] at is)⟩
theorem World.CameChained.holds {waits : Int → Prop} (came : world.CameChained all waits chains) : world.Linked chains ∧ world.Stepped all (grounds chains) := by
  induction came with
  | same =>
    refine ⟨⟨World.empty_settled, by simp, .nil, by simp [World.empty], rfl, rfl, rfl, rfl, fun _ _ => id⟩, by simp [World.empty], ⟨fun _ => ⟨_, fun _ names => by simp [Dependences.Names] at names⟩⟩⟩
  | declares _ free _ by_ licensed apart settled ih => exact ⟨ih.1.with free settled, ih.2.with free by_ licensed apart⟩
  | @promises _ _ _ _ _ declared _ free _ kind licensed apart settled ih =>
    exact ⟨ih.1.with free settled, ih.2.with (law := false) (offered := none) free (kind ▸ .supposed) licensed fun used ⟨term, among, uses⟩ => apart used (by simp at among; exact among ▸ uses)⟩
  | chain _ right free _ grown still names settled ih => subst grown; exact ⟨ih.1.chain right free settled, ih.2.chain right free still names⟩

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
theorem World.Linked.single (linked : world.Linked chains) {id : Int} {single : Single} (known : world.single id = some single) : ∃ links ∈ chains, id = links.type ∧ ∃ case, links.cases = [(case, false)] ∧ single = ⟨0, case, 0, links.names, links.word links.type, links.plain⟩ := by
  obtain ⟨links, among, rfl⟩ := linked.blocks id fun none_ => by simp [World.single, none_] at known
  exact ⟨links, among, rfl, Links.single_is (linked.stand _ among).2 (linked.stand _ among).1 known⟩
theorem World.Linked.recursor (linked : world.Linked chains) (stepped : world.Stepped all (grounds chains)) {id : Int} {declared : Declared} {facts : Recursor} (known : world.declared id = some declared) (kind : declared.kind = .recursor facts) : ∃ links ∈ chains, id = links.recursor ∧ facts = links.facts := by
  rcases stepped.each _ _ known with ⟨links, among, inside⟩ | ⟨_, _, by_, _⟩
  · rcases (linked.stand _ among).2.kinds inside _ known with ⟨is, _⟩ | ⟨_, _, is⟩ | ⟨is, rfl⟩
    · rw [kind] at is; cases is
    · rw [kind] at is; cases is
    · cases kind; exact ⟨links, among, is, rfl⟩
  · rw [kind] at by_; cases by_
theorem World.Linked.told (linked : world.Linked chains) (stepped : world.Stepped all (grounds chains)) : world.Told all (grounds chains) where
  toStepped := stepped
  brings := fun one id ⟨links, among, inside⟩ brings => by
    have stands := (linked.stand _ among).2
    cases brings with
    | type known is =>
      obtain ⟨entry, there, rfl⟩ := List.mem_map.mp inside
      cases (stands.each _ there).symm.trans known
      simp only [Links.added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at there
      rcases there with (rfl | ⟨_, _, rfl⟩) | rfl
      · exact is.elim
      · exact ⟨links, among, Links.case_type_rests is⟩
      · exact ⟨links, among, Links.recursor_type_rests is⟩
    | value known kind => rcases stands.kinds inside _ known with ⟨is, _⟩ | ⟨_, _, is⟩ | ⟨_, rfl⟩ <;> first | (rw [kind] at is; cases is) | cases kind
    | rule known kind rule is =>
      obtain ⟨links, among, _, rfl⟩ := linked.recursor stepped known kind
      exact ⟨links, among, Links.rule_rests rule is⟩
    | proof known kind _ _ case_ =>
      obtain ⟨links, among, _, rfl⟩ := linked.recursor stepped known kind
      obtain ⟨low, is⟩ := List.getElem?_eq_some_iff.mp case_
      simp only [Links.facts, List.getElem_map] at is
      exact ⟨links, among, is ▸ Links.case_among ⟨0, by simpa [Links.facts] using low⟩⟩
    | case known =>
      obtain ⟨links, among, _, case, cases_, rfl⟩ := linked.single known
      exact ⟨links, among, by have := Links.case_among (links := links) ⟨0, by simp [cases_]⟩; simpa [cases_] using this⟩
    | owner known => obtain ⟨links, among, rfl, _⟩ := linked.single known; exact ⟨links, among, Links.type_among⟩
    | fields known is => obtain ⟨links, among, _, _, _, rfl⟩ := linked.single known; exact ⟨links, among, by rw [show id = links.type from is]; exact Links.type_among⟩
    | counts known => rw [linked.counts] at known; cases known
    | shortcut known | signs known => exact absurd known (linked.shortcuts _ _)
    | truths _ _ known => rw [linked.truths] at known; cases known
    | texts _ _ known => rw [linked.texts] at known; cases known
  counts := by simp [linked.counts]
  texts := by simp [linked.texts]
  recursors := fun _ _ _ known kind k => by
    obtain ⟨links, among, _, rfl⟩ := linked.recursor stepped known kind
    refine ⟨⟨links, among, Links.type_among⟩, fun case h levels arguments type case_ typed => ?_⟩
    obtain ⟨_, id, cases_⟩ := (linked.stand _ among).1.k k
    have stands := (linked.stand _ among).2
    have : case = id := by simpa [Links.facts, cases_] using case_.symm
    subst this
    have known := stands.case_is ⟨0, by simp [cases_]⟩
    simp only [cases_, Fin.getElem_fin, List.getElem_cons_zero, Links.case_type, Bool.false_eq_true, ↓reduceIte] at known
    exact typed.case_alone (by simp [World.Zeroed, linked.counts]) (by simp [linked.counts]) stands.type_is known
  singles := fun id known => by
    obtain ⟨single, known⟩ := Option.ne_none_iff_exists'.mp known
    obtain ⟨links, among, rfl, _⟩ := linked.single known; exact ⟨links, among, Links.type_among⟩
  shortcuts := fun _ _ known => absurd known (linked.shortcuts _ _)
  operations := fun id _ _ known kind => by
    rcases stepped.each _ _ known with is | ⟨_, _, _, licensed, _⟩
    · exact is
    · obtain ⟨_, _, is, _⟩ := licensed.row _ kind; rw [linked.texts] at is; cases is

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
theorem World.Linked.owned (linked : world.Linked chains) (told : world.Told all (grounds chains)) (valued : world.Valued (grounds chains)) : world.Owned where
  types := fun id declared known => by
    rcases told.each _ _ known with ⟨links, among, inside⟩ | ⟨_, _, _, licensed, _⟩
    · obtain ⟨entry, there, rfl⟩ := List.mem_map.mp inside
      cases ((linked.stand _ among).2.each _ there).symm.trans known
      simp only [Links.added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at there
      rcases there with (rfl | ⟨case, _, rfl⟩) | rfl
      · exact (linked.stand _ among).1.own
      · intro name is
        cases holds : case.2 <;> simp only [Links.case_type, holds, Bool.false_eq_true, ↓reduceIte, Links.word, Term.parameters, List.mem_append, or_self] at is <;> exact names_own is
      · exact Links.recursor_type_own
    · exact licensed.owns _ (by simp)
  values := fun id declared value known kind => by
    by_cases based : grounds chains id
    · obtain ⟨links, among, inside⟩ := based
      rcases (linked.stand _ among).2.kinds inside _ known with ⟨is, _⟩ | ⟨_, _, is⟩ | ⟨_, rfl⟩ <;> first | (rw [kind] at is; cases is) | cases kind
    · obtain ⟨_, offers⟩ := told.offers valued known based; exact offers.value_is kind ▸ offers.own _ (by simp)
  rules := fun _ declared _ known kind rule among' => by
    obtain ⟨links, among, is, rfl⟩ := linked.recursor told.toStepped known kind
    subst is; cases (linked.stand _ among).2.recursor_is.symm.trans known; exact Links.rule_own among'
  counting := by simp [linked.counts]
  signs := by simp [linked.signs]
  truths := by simp [linked.truths]
  text := by simp [linked.texts]
  singles := fun _ _ known => by obtain ⟨links, _, _, _, _, rfl⟩ := linked.single known; exact fun _ => names_own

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
theorem Links.reading_is (right : links.Right) {η : Head ζ (.inductive links.chain.sig)} {M : Meanings ζ} (constants : ∀ id ∈ links.ids, ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = links.reading η id levels) (projection : ∀ id field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped) : links.Read M η where
  type := fun levels => (constants _ Links.type_among levels).trans (ite_eq_left rfl)
  case_ := fun place _ levels => by
    have some_ : ∃ other : Fin links.cases.length, links.cases[other].1 = links.cases[place].1 := ⟨place, rfl⟩
    rw [constants _ (Links.case_among place), Links.reading, ite_eq_right (right.type_apart.2 place), ite_eq_right (right.once rfl).2, dite_eq_left some_, (right.once some_.choose_spec).1]
  recursor := fun levels => by rw [constants _ Links.recursor_among, Links.reading, ite_eq_right right.type_apart.1, ite_eq_left rfl]
  projection := fun id _ => projection id
open Classical in
/-- Each constant of these types read by the type it belongs to. -/
noncomputable def readings (chains : List Links) (heads : (place : Fin chains.length) → Head ζ (.inductive chains[place].chain.sig)) : Meanings ζ where
  constant id _ levels := if own : ∃ place : Fin chains.length, id ∈ chains[place].ids then chains[own.choose].reading (heads own.choose) id levels else untyped
  number _ _ := untyped
  text _ _ := untyped
  projection _ _ _ _ _ := untyped
  projection_subst := rfl
theorem apart_places (apart : chains.Pairwise fun one other => ∀ id ∈ one.ids, id ∉ other.ids) {one other : Fin chains.length} {id : Int} (first : id ∈ chains[one].ids) (second : id ∈ chains[other].ids) : one = other := by
  rcases Nat.lt_trichotomy one other with low | same | low
  · exact absurd second (List.pairwise_iff_getElem.mp apart _ _ one.isLt other.isLt low _ first)
  · exact Fin.ext same
  · exact absurd first (List.pairwise_iff_getElem.mp apart _ _ other.isLt one.isLt low _ second)
theorem World.Linked.alone (linked : world.Linked chains) (stepped : world.Stepped all (grounds chains)) {place : Fin chains.length} : chains[place].Alone world where
  blocks := fun id inside apart => by
    by_contra known
    obtain ⟨other, among, is⟩ := linked.blocks id known
    obtain ⟨place', low, rfl⟩ := List.getElem_of_mem among
    have := apart_places linked.apart (one := place) (other := ⟨place', low⟩) inside (by rw [is]; exact Links.type_among)
    subst this; exact apart is
  shortcut := fun _ _ => linked.shortcuts _
  text := by simp [linked.texts]
  proofs := fun _ _ _ known kind k of => by
    obtain ⟨other, among, _, rfl⟩ := linked.recursor stepped known kind
    obtain ⟨place', low, rfl⟩ := List.getElem_of_mem among
    have := apart_places linked.apart (one := place) (other := ⟨place', low⟩) of Links.type_among
    subst this; exact ⟨rfl, ((linked.stand _ among).1.k k).1⟩
theorem positions {ι ι' : IndSig} {one : Head ζ (.inductive ι)} {other : Head ζ (.inductive ι')} (same : ι = ι') (heads : HEq one other) : one.position = other.position := by subst same; cases heads; rfl

/-- No term is a proof of `∀ A: Prop, A` in a world of definitions, laws, opaque values and types whose cases hold nothing or one value of the type itself, some of them promised first, where nothing else is only supposed. -/
theorem consistent_chained {waits : Int → Prop} (came : world.CameChained all waits chains) (supposes_nothing : ∀ id declared, world.declared id = some declared → declared.kind = .postulate → world.block id ≠ none) : ¬ ∃ proof, Typed world .none proof falsehood := by
  obtain ⟨linked, stepped⟩ := came.holds
  have told := linked.told stepped
  have valued : world.Valued (grounds chains) := fun id declared known kind => let ⟨links, among, is⟩ := linked.blocks id (supposes_nothing _ _ known kind); ⟨links, among, is ▸ Links.type_among⟩
  obtain ⟨ζ, E, since, axiomless, sane, heads, each, distinct⟩ := Chain.declared Links.chain chains
  have shut : world.Shut := linked.settled.shut (linked.owned told valued)
  have zeroed : world.Zeroed := by simp [World.Zeroed, linked.counts]
  let M := told.meanings (readings chains heads)
  have projection : ∀ id field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped := fun _ _ {_ _} _ => rfl
  have read : ∀ place : Fin chains.length, chains[place].Read M (heads place) := fun place => Links.reading_is (linked.stand _ (List.getElem_mem place.isLt)).1 (fun id inside {_} levels => by
    have own : ∃ place : Fin chains.length, id ∈ chains[place].ids := ⟨place, inside⟩
    rw [told.ground_is ⟨_, List.getElem_mem place.isLt, inside⟩]
    change (if own : ∃ place : Fin chains.length, id ∈ chains[place].ids then chains[own.choose].reading (heads own.choose) id levels else untyped) = _
    rw [dite_eq_left own]
    exact congrArg (fun place : Fin chains.length => chains[place].reading (heads place) id levels) (apart_places linked.apart own.choose_spec inside)) projection
  refine consistent_standing since axiomless sane shut (told.stands (words := readings chains heads) sane shut valued (fun _ _ _ _ _ _ => rfl) fun id ⟨links, among, inside⟩ => ?_)
  obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
  obtain ⟨right, declared⟩ := linked.stand _ among
  refine Links.all_stand (each ⟨place, low⟩) sane right declared (linked.alone stepped (place := ⟨place, low⟩)) (read ⟨place, low⟩) ⟨by simp [linked.counts]⟩ zeroed (fun other known {_ _ _} good levels levels' parameters long same => ?_) id inside
  obtain ⟨single, known⟩ := Option.ne_none_iff_exists'.mp known
  obtain ⟨other, among', rfl, _⟩ := linked.single known
  obtain ⟨place', low', rfl⟩ := List.getElem_of_mem among'
  have stands' := linked.stand _ among'
  obtain ⟨_, lies⟩ := same.right
  obtain ⟨long', rfl⟩ := Links.type_alone (each ⟨place', low'⟩) sane stands'.1 stands'.2 (linked.alone stepped (place := ⟨place', low'⟩)) (read ⟨place', low'⟩) ⟨by simp [linked.counts]⟩ good lies
  rw [show M.call chains[place'].type levels' [] = Chain.kind (heads ⟨place', low'⟩) (by_place _ levels') from Links.type_read (each ⟨place', low'⟩) sane stands'.1 stands'.2 (linked.alone stepped (place := ⟨place', low'⟩)) (read ⟨place', low'⟩) ⟨by simp [linked.counts]⟩ long'] at same
  obtain ⟨shape, heads_, _⟩ := TypeEq.ind_head (a₁ := Chain.args (heads ⟨place, low⟩) _) (a₂ := Chain.args (heads ⟨place', low'⟩) _) sane good same
  cases distinct _ _ (positions shape heads_); rfl
#print axioms consistent_chained
end Language.Kernel
