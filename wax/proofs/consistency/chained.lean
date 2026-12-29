/- Worlds of declarations, promises, types whose cases hold nothing or one value of the type itself, the texts and the counts' literals prove no falsehood. -/
import links_stand
import texts
import consistent
namespace Language.Kernel
open Metalean

/-- A world with such types, as let in one by one: the steps of declarations alone, that of a type of this kind with its recursor, those of the texts and of the counts, which leave a settled world. The declarations of a type are under ids of their own: a case and the recursor new, the type new or in the place of its promise. What they name is among them. -/
inductive World.CameChained : World → Dependences → (Int → Prop) → List Links → Prop
  | same : World.CameChained World.empty (fun _ => none) (fun _ => False) []
  | declares {world : World} {all : Dependences} {waits : Int → Prop} {chains : List Links} {id : Int} {declared : Declared} {own : Prop} {law : Bool} {offered : Option Term} : World.CameChained world all waits chains → world.Free id declared → (world.declared id ≠ none → waits id) → declared.kind.By law offered → Licensed world .none declared law offered →
      (∀ used, Uses (declared.type :: offered.toList) used → ¬ all.Reaches used id) → (world.with id declared).Settled → World.CameChained (world.with id declared) (all.with id ⟨Uses (declared.type :: offered.toList), own⟩) (fun other => waits other ∧ other ≠ id) chains
  | promises {world : World} {all : Dependences} {waits : Int → Prop} {chains : List Links} {id : Int} {declared : Declared} : World.CameChained world all waits chains → world.Free id declared → (world.declared id ≠ none → waits id) → declared.kind = .postulate → Licensed world .none declared false none →
      (∀ used, declared.type.uses used → ¬ all.Reaches used id) → (world.with id declared).Settled → World.CameChained (world.with id declared) (all.with id ⟨Uses [declared.type], True⟩) (fun other => waits other ∨ other = id) chains
  | chain {world larger : World} {all more : Dependences} {waits waits' : Int → Prop} {chains : List Links} {links : Links} : World.CameChained world all waits chains → links.Right → (∀ one ∈ links.added, world.Free one.1 one.2.1) → (∀ id ∈ links.ids, id ≠ links.type → world.declared id = none) →
      larger = world.grown links.added → (∀ id, id ∉ links.ids → more id = all id) → (∀ id ∈ links.ids, ∀ used, more.Names id used → id = links.recursor ∧ used ∈ links.ids ∧ used ≠ links.recursor) → larger.Settled → World.CameChained larger more waits' (links :: chains)
  | literals {world : World} {all : Dependences} {waits : Int → Prop} {chains : List Links} {yes no : Term} {text : Int} {declared : Declared} : World.CameChained world all waits chains → world.text = none → world.truths = none → world.declared text = some declared → declared.type = .sort (.successor .zero) → declared.kind = .postulate → world.block text = none → ¬ waits text → world.Truths yes no →
      { world with text := some (.constant text []), truths := some (yes, no) }.Settled → World.CameChained { world with text := some (.constant text []), truths := some (yes, no) } all waits chains
  | counts {world : World} {all : Dependences} {waits : Int → Prop} {chains : List Links} {counting : Counting} : World.CameChained world all waits chains → world.counting = none → counting.Of world → (world.numbering counting).Settled → World.CameChained (world.numbering counting) all waits chains

/-- What such a world holds: each type it was let in with, no two of them sharing an id, and no other type with cases. The truths are the two cases of one, the counts another, and the texts are of a type without cases. -/
structure World.Linked (world : World) (chains : List Links) : Prop where
  settled : world.Settled
  stand : ∀ links ∈ chains, links.Right ∧ links.Declared world
  apart : chains.Pairwise fun one other => ∀ id ∈ one.ids, id ∉ other.ids
  blocks : ∀ id, world.block id ≠ none → ∃ links ∈ chains, id = links.type
  counts : ∀ counting, world.counting = some counting → ∃ links ∈ chains, ∃ zero successor : Fin links.cases.length, links.names = [] ∧ links.cases[zero].2 = false ∧ links.cases[successor].2 = true ∧
    counting.number = .constant links.type [] ∧ counting.zero = .constant links.cases[zero].1 [] ∧ counting.successor = .constant links.cases[successor].1 [] ∧ world.truths = some (counting.yes, counting.no)
  texts : ∀ type, world.text = some type → ∃ id, type = .constant id [] ∧ world.declared id = some ⟨[], .sort (.successor .zero), .postulate⟩ ∧ world.block id = none
  truths : ∀ yes no, world.truths = some (yes, no) → ∃ links ∈ chains, ∃ one two : Fin links.cases.length, links.names = [] ∧ links.cases[one].2 = false ∧ links.cases[two].2 = false ∧ yes = .constant links.cases[one].1 [] ∧ no = .constant links.cases[two].1 []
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
  texts := fun type is => let ⟨other, same, known, blockless⟩ := linked.texts type is; have apart : other ≠ id := fun here => (free.1 _ (here ▸ known)).2 (is.trans (by rw [same, here])); ⟨other, same, (World.with_apart apart).trans known, blockless⟩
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
  counts := fun counting is => let ⟨other, among, rest⟩ := linked.counts counting (grown_rest.1.symm.trans is); ⟨other, List.mem_cons_of_mem _ among, by rw [grown_rest.2.2.1]; exact rest⟩
  texts := fun type is => by
    have is := grown_rest.2.1.symm.trans is
    obtain ⟨other, same, known, blockless⟩ := linked.texts type is
    have apart : other ∉ links.added.map (·.1) := fun inside => by
      obtain ⟨one, there, rfl⟩ := List.mem_map.mp inside; exact ((free _ there).1 _ known).2 (is.trans (by rw [same]))
    exact ⟨other, same, (grown_apart apart).1.trans known, (grown_apart apart).2.trans blockless⟩
  truths := fun yes no is => let ⟨other, among, rest⟩ := linked.truths yes no (grown_rest.2.2.1.symm.trans is); ⟨other, List.mem_cons_of_mem _ among, rest⟩
  signs := grown_rest.2.2.2.1.trans linked.signs
  shortcuts := by rw [grown_rest.2.2.2.2.1]; exact linked.shortcuts
/-- A type of two cases without level parameters is one of these types, with these cases. -/
theorem World.Linked.two (linked : world.Linked chains) {type one two : Int} {fields fields' : Nat} {of of' : Term} {plain : Bool} (is : world.block type = some ⟨[], 0, [⟨type, 0, [⟨one, fields, of⟩, ⟨two, fields', of'⟩]⟩], plain⟩) :
    ∃ links ∈ chains, type = links.type ∧ links.names = [] ∧ ∃ holds holds', links.cases = [(one, holds), (two, holds')] ∧ fields = holds.toNat ∧ fields' = holds'.toNat := by
  obtain ⟨links, among, rfl⟩ := linked.blocks _ (by rw [is]; nofun)
  have same := Option.some.inj (((linked.stand _ among).2.block).symm.trans is)
  simp only [Links.block, Block.mk.injEq, List.cons.injEq, Family.mk.injEq, true_and, and_true] at same
  obtain ⟨names, cases_, _⟩ := same
  refine ⟨links, among, rfl, names, ?_⟩
  rcases listed : links.cases with _ | ⟨⟨a, b⟩, _ | ⟨⟨c, d⟩, _ | ⟨_, _⟩⟩⟩ <;> simp [listed] at cases_
  obtain ⟨⟨rfl, rfl, _⟩, rfl, rfl, _⟩ := cases_
  exact ⟨b, d, rfl, rfl, rfl⟩
theorem World.Linked.literals (linked : world.Linked chains) {yes no : Term} {text : Int} {declared : Declared} (known : world.declared text = some declared) (type : declared.type = .sort (.successor .zero)) (kind : declared.kind = .postulate) (blockless : world.block text = none) (truths : world.Truths yes no) (uncounted : world.truths = none)
    (settled : { world with text := some (.constant text []), truths := some (yes, no) }.Settled) : { world with text := some (.constant text []), truths := some (yes, no) }.Linked chains where
  settled := settled
  stand := fun links among => ⟨(linked.stand links among).1, (linked.stand links among).2.each, (linked.stand links among).2.block⟩
  apart := linked.apart
  blocks := linked.blocks
  counts := fun _ is => by obtain ⟨_, _, _, _, _, _, _, _, _, _, is⟩ := linked.counts _ is; rw [uncounted] at is; cases is
  texts := fun _ is => by
    cases is
    have none_ : declared.levels = [] := List.length_eq_zero_iff.mp (settled.whole.literals _ rfl declared known).symm
    obtain ⟨_, _, _⟩ := declared
    subst type kind none_; exact ⟨_, rfl, known, blockless⟩
  truths := fun _ _ is => by
    cases is
    obtain ⟨_, _, _, _, rfl, rfl, is | is⟩ := truths <;> obtain ⟨links, among, _, names, holds, holds', cases_, a, b⟩ := linked.two is <;> cases holds <;> cases a <;> cases holds' <;> cases b
    · exact ⟨links, among, ⟨0, by simp [cases_]⟩, ⟨1, by simp [cases_]⟩, names, by simp [cases_], by simp [cases_], by simp [cases_], by simp [cases_]⟩
    · exact ⟨links, among, ⟨1, by simp [cases_]⟩, ⟨0, by simp [cases_]⟩, names, by simp [cases_], by simp [cases_], by simp [cases_], by simp [cases_]⟩
  signs := linked.signs
  shortcuts := linked.shortcuts
theorem World.Linked.numbering (linked : world.Linked chains) {counting : Counting} (of : counting.Of world) (settled : (world.numbering counting).Settled) : (world.numbering counting).Linked chains where
  settled := settled
  stand := fun links among => ⟨(linked.stand links among).1, (linked.stand links among).2.each, (linked.stand links among).2.block⟩
  apart := linked.apart
  blocks := linked.blocks
  counts := fun _ is => by
    cases is
    obtain ⟨_, _, _, _, number, zero, successor, truths, is⟩ := of
    obtain ⟨links, among, rfl, names, holds, holds', cases_, a, b⟩ := linked.two is
    cases holds <;> cases a
    cases holds' <;> cases b
    exact ⟨links, among, ⟨0, by simp [cases_]⟩, ⟨1, by simp [cases_]⟩, names, by simp [cases_], by simp [cases_], number, by simp [cases_, zero], by simp [cases_, successor], truths⟩
  texts := linked.texts
  truths := linked.truths
  signs := linked.signs
  shortcuts := linked.shortcuts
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
    refine ⟨⟨World.empty_settled, by simp, .nil, by simp [World.empty], by simp [World.empty], by simp [World.empty], by simp [World.empty], rfl, fun _ _ => id⟩, by simp [World.empty], ⟨fun _ => ⟨_, fun _ names => by simp [Dependences.Names] at names⟩⟩⟩
  | declares _ free _ by_ licensed apart settled ih => exact ⟨ih.1.with free settled, ih.2.with free by_ licensed apart⟩
  | @promises _ _ _ _ _ declared _ free _ kind licensed apart settled ih =>
    exact ⟨ih.1.with free settled, ih.2.with (law := false) (offered := none) free (kind ▸ .supposed) licensed fun used ⟨term, among, uses⟩ => apart used (by simp at among; exact among ▸ uses)⟩
  | chain _ right free _ grown still names settled ih => subst grown; exact ⟨ih.1.chain right free settled, ih.2.chain right free still names⟩
  | literals _ untold untrue known type kind blockless _ truths settled ih =>
    exact ⟨ih.1.literals known type kind blockless truths untrue settled, ih.2.wider ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, id, id, fun is => absurd (untold.symm.trans is) nofun, fun is => absurd (untrue.symm.trans is) nofun, id⟩ rfl fun _ => id⟩
  | counts _ uncounted of settled ih => exact ⟨ih.1.numbering of settled, ih.2.wider ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, fun is => absurd (uncounted.symm.trans is) nofun, id, id, id, id⟩ rfl fun _ => id⟩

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
/-- The constants of the counts are those of one of these types, and so are the truths. -/
theorem World.Linked.counts_ground (linked : world.Linked chains) {counting : Counting} (known : world.counting = some counting) {id : Int} (is : counting.number.uses id ∨ counting.zero.uses id ∨ counting.successor.uses id) : grounds chains id := by
  obtain ⟨links, among, zero, successor, _, _, _, number_, zero_, successor_, _⟩ := linked.counts _ known
  rw [number_, zero_, successor_] at is
  rcases is with rfl | rfl | rfl
  · exact ⟨links, among, Links.type_among⟩
  · exact ⟨links, among, Links.case_among zero⟩
  · exact ⟨links, among, Links.case_among successor⟩
theorem World.Linked.truths_ground (linked : world.Linked chains) {yes no : Term} (known : world.truths = some (yes, no)) {id : Int} (is : yes.rests world id ∨ no.rests world id) : grounds chains id := by
  obtain ⟨links, among, one, two, _, _, _, rfl, rfl⟩ := linked.truths _ _ known
  rcases is with rfl | rfl
  · exact ⟨links, among, Links.case_among one⟩
  · exact ⟨links, among, Links.case_among two⟩
/-- No constant of these types is the type of the texts. -/
theorem World.Linked.text_apart (linked : world.Linked chains) {id : Int} (is : world.text = some (.constant id [])) : ¬ grounds chains id := fun ⟨links, among, inside⟩ => by
  obtain ⟨_, same, known, blockless⟩ := linked.texts _ is
  cases same
  have stands := (linked.stand _ among).2
  rcases stands.kinds inside _ known with ⟨_, rfl⟩ | ⟨_, _, is⟩ | ⟨_, is⟩
  · rw [stands.block] at blockless; cases blockless
  · cases is
  · cases congrArg Declared.kind is
theorem World.Linked.zeroed (linked : world.Linked chains) : world.Zeroed := fun _ known => let ⟨_, _, _, _, _, _, _, _, zero, _⟩ := linked.counts _ known; ⟨_, zero⟩
theorem apart_places (apart : chains.Pairwise fun one other => ∀ id ∈ one.ids, id ∉ other.ids) {one other : Fin chains.length} {id : Int} (first : id ∈ chains[one].ids) (second : id ∈ chains[other].ids) : one = other := by
  rcases Nat.lt_trichotomy one other with low | same | low
  · exact absurd second (List.pairwise_iff_getElem.mp apart _ _ one.isLt other.isLt low _ first)
  · exact Fin.ext same
  · exact absurd first (List.pairwise_iff_getElem.mp apart _ _ other.isLt one.isLt low _ second)
/-- Two of these types that share a constant are one. -/
theorem World.Linked.once (linked : world.Linked chains) {one other : Links} (among : one ∈ chains) (among' : other ∈ chains) {id : Int} (inside : id ∈ one.ids) (inside' : id ∈ other.ids) : one = other := by
  obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
  obtain ⟨place', low', rfl⟩ := List.getElem_of_mem among'
  cases apart_places linked.apart (one := ⟨place, low⟩) (other := ⟨place', low'⟩) inside inside'; rfl
theorem World.Linked.zero_apart (linked : world.Linked chains) (among : links ∈ chains) : ∀ counting, world.counting = some counting → ∀ levels, counting.zero ≠ .constant links.type levels := fun _ known _ same => by
  obtain ⟨other, among', zero, _, _, _, _, _, zero_, _⟩ := linked.counts _ known
  rw [zero_] at same
  injection same with same
  obtain rfl := linked.once among among' Links.type_among (same ▸ Links.case_among zero)
  exact (linked.stand _ among).1.type_apart.2 zero same
/-- What such a world is read from: the constants of its types, and the type of the texts. -/
def World.ground (world : World) (chains : List Links) (id : Int) : Prop := grounds chains id ∨ world.text = some (.constant id [])
theorem World.Linked.told (linked : world.Linked chains) (stepped : world.Stepped all (grounds chains)) : world.Told all (world.ground chains) where
  toStepped := stepped.wider ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, id, id, id, id, id⟩ rfl fun _ => .inl
  brings := fun one id based brings => by
    cases brings with
    | type known is =>
      rcases based with ⟨links, among, inside⟩ | text
      · have stands := (linked.stand _ among).2
        obtain ⟨entry, there, rfl⟩ := List.mem_map.mp inside
        cases (stands.each _ there).symm.trans known
        simp only [Links.added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at there
        rcases there with (rfl | ⟨_, _, rfl⟩) | rfl
        · exact is.elim
        · exact .inl ⟨links, among, Links.case_type_rests is⟩
        · exact .inl ⟨links, among, Links.recursor_type_rests is⟩
      · obtain ⟨_, same, known', _⟩ := linked.texts _ text
        cases same; cases known.symm.trans known'; exact is.elim
    | value known kind =>
      rcases based with ⟨links, among, inside⟩ | text
      · rcases (linked.stand _ among).2.kinds inside _ known with ⟨is, _⟩ | ⟨_, _, is⟩ | ⟨_, rfl⟩ <;> first | (rw [kind] at is; cases is) | cases kind
      · obtain ⟨_, same, known', _⟩ := linked.texts _ text
        cases same; cases known.symm.trans known'; cases kind
    | rule known kind rule is =>
      obtain ⟨links, among, _, rfl⟩ := linked.recursor stepped known kind
      exact .inl ⟨links, among, Links.rule_rests rule is⟩
    | proof known kind _ _ case_ =>
      obtain ⟨links, among, _, rfl⟩ := linked.recursor stepped known kind
      obtain ⟨low, is⟩ := List.getElem?_eq_some_iff.mp case_
      simp only [Links.facts, List.getElem_map] at is
      exact .inl ⟨links, among, is ▸ Links.case_among ⟨0, by simpa [Links.facts] using low⟩⟩
    | case known =>
      obtain ⟨links, among, _, case, cases_, rfl⟩ := linked.single known
      exact .inl ⟨links, among, by have := Links.case_among (links := links) ⟨0, by simp [cases_]⟩; simpa [cases_] using this⟩
    | owner known => obtain ⟨links, among, rfl, _⟩ := linked.single known; exact .inl ⟨links, among, Links.type_among⟩
    | fields known is => obtain ⟨links, among, _, _, _, rfl⟩ := linked.single known; exact .inl ⟨links, among, by rw [show id = links.type from is]; exact Links.type_among⟩
    | counts known _ is => exact .inl (linked.counts_ground known is)
    | shortcut known | signs known => exact absurd known (linked.shortcuts _ _)
    | truths _ _ known is => exact .inl (linked.truths_ground known is)
    | texts _ _ known is => obtain ⟨_, rfl, _⟩ := linked.texts _ known; exact .inr (by rw [known, show id = _ from is])
  counts := fun _ known _ is => .inl (linked.counts_ground known is)
  texts := fun _ known id is => by obtain ⟨_, rfl, _⟩ := linked.texts _ known; exact .inr (by rw [known, show id = _ from is])
  truths := fun _ _ known _ is => .inl (linked.truths_ground known is)
  recursors := fun _ _ _ known kind k => by
    obtain ⟨links, among, _, rfl⟩ := linked.recursor stepped known kind
    refine ⟨.inl ⟨links, among, Links.type_among⟩, fun case h levels arguments type case_ typed => ?_⟩
    obtain ⟨_, id, cases_⟩ := (linked.stand _ among).1.k k
    have stands := (linked.stand _ among).2
    have : case = id := by simpa [Links.facts, cases_] using case_.symm
    subst this
    have known := stands.case_is ⟨0, by simp [cases_]⟩
    simp only [cases_, Fin.getElem_fin, List.getElem_cons_zero, Links.case_type, Bool.false_eq_true, ↓reduceIte] at known
    exact typed.case_alone linked.zeroed (linked.zero_apart among) stands.type_is known
  singles := fun id known => by
    obtain ⟨single, known⟩ := Option.ne_none_iff_exists'.mp known
    obtain ⟨links, among, rfl, _⟩ := linked.single known; exact .inl ⟨links, among, Links.type_among⟩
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
theorem World.Linked.owned (linked : world.Linked chains) (stepped : world.Stepped all (grounds chains)) : world.Owned where
  types := fun id declared known => by
    rcases stepped.each _ _ known with ⟨links, among, inside⟩ | ⟨_, _, _, licensed, _⟩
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
    · exact stepped.value_own known based kind
  rules := fun _ declared _ known kind rule among' => by
    obtain ⟨links, among, is, rfl⟩ := linked.recursor stepped known kind
    subst is; cases (linked.stand _ among).2.recursor_is.symm.trans known; exact Links.rule_own among'
  counting := fun _ known => by
    obtain ⟨_, _, _, _, _, _, _, number_, zero_, successor_, truths⟩ := linked.counts _ known
    obtain ⟨_, _, _, _, _, _, _, yes_, no_⟩ := linked.truths _ _ truths
    exact ⟨⟨_, _, _, number_, zero_, successor_⟩, by rw [yes_]; rfl, by rw [no_]; rfl⟩
  signs := by simp [linked.signs]
  truths := fun _ _ known => by obtain ⟨_, _, _, _, _, _, _, rfl, rfl⟩ := linked.truths _ _ known; exact ⟨rfl, rfl⟩
  text := fun _ known => let ⟨id, is, _⟩ := linked.texts _ known; ⟨id, is⟩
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
/-- What the words that are of no such type are read as: the type of the texts, a text, what joins and compares them, and the counts. -/
structure Others (ζ : Sigs) where
  texts : {ℓ : Nat} → Expr ζ ℓ 0
  text : String → {ℓ : Nat} → Expr ζ ℓ 0
  operation : Texts → {ℓ : Nat} → Expr ζ ℓ 0
  number : Nat → {ℓ : Nat} → Expr ζ ℓ 0
open Classical in
/-- Each constant of these types read by the type it belongs to, and the others so. -/
noncomputable def readings (world : World) (chains : List Links) (heads : (place : Fin chains.length) → Head ζ (.inductive chains[place].chain.sig)) (others : Others ζ) : Meanings ζ where
  constant id _ levels := if own : ∃ place : Fin chains.length, id ∈ chains[place].ids then chains[own.choose].reading (heads own.choose) id levels
    else if operates : ∃ operation declared, world.declared id = some declared ∧ declared.kind = .texts operation ∧ levels.length = declared.levels.length then others.operation operates.choose
    else if world.text = some (.constant id []) ∧ levels.length = 0 then others.texts else untyped
  number count _ := others.number count
  text value _ := others.text value
  projection _ _ _ _ _ := untyped
  projection_subst := rfl
variable {others : Others ζ} {heads : (place : Fin chains.length) → Head ζ (.inductive chains[place].chain.sig)}
theorem readings_own (linked : world.Linked chains) {place : Fin chains.length} {id : Int} (inside : id ∈ chains[place].ids) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} : (readings world chains heads others).constant id levels = chains[place].reading (heads place) id levels := by
  have own : ∃ place : Fin chains.length, id ∈ chains[place].ids := ⟨place, inside⟩
  refine (dite_eq_left own).trans ?_
  exact congrArg (fun place : Fin chains.length => chains[place].reading (heads place) id levels) (apart_places linked.apart own.choose_spec inside)
theorem grounds_place {id : Int} : grounds chains id ↔ ∃ place : Fin chains.length, id ∈ chains[place].ids :=
  ⟨fun ⟨_, among, inside⟩ => by obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among; exact ⟨⟨place, low⟩, inside⟩, fun ⟨place, inside⟩ => ⟨_, List.getElem_mem place.isLt, inside⟩⟩
theorem readings_operation {id : Int} (apart : ¬ grounds chains id) {declared : Declared} {operation : Texts} (known : world.declared id = some declared) (kind : declared.kind = .texts operation) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} (long : levels.length = declared.levels.length) :
    (readings world chains heads others).constant id levels = others.operation operation := by
  have operates : ∃ operation declared, world.declared id = some declared ∧ declared.kind = .texts operation ∧ levels.length = declared.levels.length := ⟨_, _, known, kind, long⟩
  refine (dite_eq_right (grounds_place.not.mp apart)).trans ((dite_eq_left operates).trans (congrArg (others.operation ·) ?_))
  obtain ⟨_, known', kind', _⟩ := operates.choose_spec
  cases known.symm.trans known'; exact Kind.texts.inj (kind'.symm.trans kind)
theorem readings_none {id : Int} (apart : ¬ grounds chains id) (untold : world.text ≠ some (.constant id [])) {declared : Declared} (known : world.declared id = some declared) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} (short : levels.length ≠ declared.levels.length) :
    (readings world chains heads others).constant id levels = untyped :=
  (dite_eq_right (grounds_place.not.mp apart)).trans ((dite_eq_right fun ⟨_, _, known', _, long⟩ => short (by cases known.symm.trans known'; exact long)).trans (ite_eq_right fun is => untold is.1))
theorem readings_text (linked : world.Linked chains) {id : Int} (is : world.text = some (.constant id [])) {ℓ : Nat} {levels : List (Metalean.Level ℓ)} : (readings world chains heads others).constant id levels = if levels.length = 0 then others.texts else untyped := by
  obtain ⟨_, same, known, _⟩ := linked.texts _ is
  cases same
  refine (dite_eq_right (grounds_place.not.mp (linked.text_apart is))).trans ((dite_eq_right fun ⟨_, _, known', kind, _⟩ => by cases known.symm.trans known'; cases kind).trans ?_)
  simp [is]

/-! ### The words that are of no such type -/

/-- A literal is its first case, or its second around the literal before it. -/
theorem numbers_read (linked : world.Linked chains) : ∃ number : Nat → {ℓ : Nat} → Expr ζ ℓ 0, ∀ counting, world.counting = some counting → ∃ (place : Fin chains.length) (zero successor : Fin chains[place].cases.length),
    chains[place].names = [] ∧ chains[place].cases[zero].2 = false ∧ chains[place].cases[successor].2 = true ∧ counting.number = .constant chains[place].type [] ∧ counting.zero = .constant chains[place].cases[zero].1 [] ∧ counting.successor = .constant chains[place].cases[successor].1 [] ∧
      ∀ {ℓ : Nat}, (number 0 : Expr ζ ℓ 0) = Chain.word (heads place) (by_place _ []) zero ∧ ∀ count, (number (count + 1) : Expr ζ ℓ 0) = .app (Chain.word (heads place) (by_place _ []) successor) (number count) := by
  cases is : world.counting with
  | none => exact ⟨fun _ => untyped, nofun⟩
  | some counting =>
    obtain ⟨links, among, zero, successor, names, holds, holds', number_, zero_, successor_, _⟩ := linked.counts _ is
    obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
    refine ⟨fun count {_} => count.rec (Chain.word (heads ⟨place, low⟩) (by_place _ []) zero) fun _ before => .app (Chain.word (heads ⟨place, low⟩) (by_place _ []) successor) before, fun _ same => ?_⟩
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
theorem operations_read (linked : world.Linked chains) (η : Head ζ (.inductive (Chain.lettered letters).sig)) : ∃ operation : Texts → {ℓ : Nat} → Expr ζ ℓ 0, (∀ {ℓ : Nat}, (operation .joined : Expr ζ ℓ 0) = Chain.joining η) ∧ ∀ yes no, world.truths = some (yes, no) → ∃ (place : Fin chains.length) (one two : Fin chains[place].cases.length),
    chains[place].names = [] ∧ chains[place].cases[one].2 = false ∧ chains[place].cases[two].2 = false ∧ yes = .constant chains[place].cases[one].1 [] ∧ no = .constant chains[place].cases[two].1 [] ∧
      ∀ {ℓ : Nat}, (operation .equal : Expr ζ ℓ 0) = comparison η (heads place) one two := by
  cases is : world.truths with
  | none => exact ⟨fun _ {_} => Chain.joining η, rfl, nofun⟩
  | some both =>
    obtain ⟨links, among, one, two, names, holds, holds', yes_, no_⟩ := linked.truths _ _ is
    obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
    refine ⟨fun what {_} => match what with | .joined => Chain.joining η | .equal => comparison η (heads ⟨place, low⟩) one two, rfl, fun _ _ same => ?_⟩
    cases same
    exact ⟨⟨place, low⟩, one, two, names, holds, holds', yes_, no_, rfl⟩
/-- The type of the texts stands. -/
theorem text_stands {E : Env ζ} (sane : E ⊢ ok) (linked : world.Linked chains) (stepped : world.Stepped all (grounds chains)) {η : Head ζ (.inductive (Chain.lettered letters).sig)} (at_ : (E.get η).block = (Chain.lettered letters).block ζ) {M : Meanings ζ} {id : Int} (is : world.text = some (.constant id []))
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
      obtain ⟨links, among, _, rfl⟩ := linked.recursor stepped known kind
      exact absurd ⟨links, among, by rw [← of]; exact Links.type_among⟩ apart
    quotient := fun _ _ _ is kind => never is (by simp [kind])
    joined := fun _ is kind => never is (by simp [kind])
    compared := fun _ _ _ is kind => never is (by simp [kind])
    shortcut := fun _ _ known => absurd known (linked.shortcuts _ _)
    counts := fun _ known is => absurd (linked.counts_ground known (.inl (by rw [is]; rfl))) apart
    texts := fun _ _ _ value => by
      rw [text, Term.means, Term.meant, List.map_nil, constant]; exact Chain.spelled_typed at_ sane .nil
    single := fun _ known => by simp [World.single, blockless] at known
    part := fun good _ _ _ typed => (untyped_is sane good (projection _ _ ▸ typed)).elim }

variable {E : Env ζ} {M : Meanings ζ} {ℓ n : Nat} {η : Head ζ (.inductive (Chain.lettered letters).sig)}
/-- An expression each weakening of which is itself. -/
theorem closed_is {e : {n : Nat} → Expr ζ ℓ n} (still : ∀ {n m : Nat} {σ : Subst ζ ℓ n m}, (e (n := n)).subst σ = e) : (e (n := 0)).wkClosed = e (n := n) := by rw [← Expr.subst_closed _ (fun v => v.elim0)]; exact still
/-- What joins and compares texts does so in MetaLean. -/
theorem operated (sane : E ⊢ ok) (linked : world.Linked chains) (at_ : (E.get η).block = (Chain.lettered letters).block ζ) (each : ∀ place, (E.get (heads place)).block = chains[place].chain.block ζ) (read : ∀ place : Fin chains.length, chains[place].Read M (heads place)) {operation : Texts → {ℓ : Nat} → Expr ζ ℓ 0}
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
theorem World.Linked.alone (linked : world.Linked chains) (stepped : world.Stepped all (grounds chains)) {place : Fin chains.length} : chains[place].Alone world where
  blocks := fun id inside apart => by
    by_contra known
    obtain ⟨other, among, is⟩ := linked.blocks id known
    obtain ⟨place', low, rfl⟩ := List.getElem_of_mem among
    have := apart_places linked.apart (one := place) (other := ⟨place', low⟩) inside (by rw [is]; exact Links.type_among)
    subst this; exact apart is
  shortcut := fun _ _ => linked.shortcuts _
  text := fun id inside is => linked.text_apart is ⟨_, List.getElem_mem place.isLt, inside⟩
  proofs := fun _ _ _ known kind k of => by
    obtain ⟨other, among, _, rfl⟩ := linked.recursor stepped known kind
    obtain ⟨place', low, rfl⟩ := List.getElem_of_mem among
    have := apart_places linked.apart (one := place) (other := ⟨place', low⟩) of Links.type_among
    subst this; exact ⟨rfl, ((linked.stand _ among).1.k k).1⟩
theorem positions {ι ι' : IndSig} {one : Head ζ (.inductive ι)} {other : Head ζ (.inductive ι')} (same : ι = ι') (heads : HEq one other) : one.position = other.position := by subst same; cases heads; rfl

/-- No term is a proof of `∀ A: Prop, A` in a world of definitions, laws, opaque values, types whose cases hold nothing or one value of the type itself, texts and the counts' literals, some of them promised first, where a value of its type vouches for whatever else is only supposed. -/
theorem consistent_chained_vouched {waits : Int → Prop} {vouching : Int → Option Term} (came : world.CameChained all waits chains) (vouched : world.Vouched all (fun id => world.block id ≠ none ∨ world.text = some (.constant id [])) vouching) : ¬ ∃ proof, Typed world .none proof falsehood := by
  obtain ⟨linked, stepped⟩ := came.holds
  have told := linked.told (vouched.stepped stepped)
  have valued := vouched.valued (ground := world.ground chains) fun id => Or.imp_left fun blocked => let ⟨links, among, is⟩ := linked.blocks id blocked; ⟨links, among, is ▸ Links.type_among⟩
  obtain ⟨_, _, since, axiomless, sane, heads, each, distinct⟩ := Chain.declared Links.chain chains
  obtain ⟨ζ, E, since, axiomless, sane, text, there, text_at, there_, places⟩ := Chain.declared_after (Chain.lettered letters) since axiomless sane
  obtain ⟨heads, each, distinct⟩ : ∃ heads : (place : Fin chains.length) → Head ζ (.inductive chains[place].chain.sig), (∀ place, (E.get (heads place)).block = chains[place].chain.block ζ) ∧ ∀ one other, (heads one).position = (heads other).position → one = other :=
    ⟨fun place => there (heads place), fun place => there_ _ _ (each place), fun one other same => distinct one other ((places _).1.symm.trans (same.trans (places _).1))⟩
  have shut : world.Shut := linked.settled.shut (linked.owned stepped)
  obtain ⟨number, numbers⟩ := numbers_read (heads := heads) linked
  obtain ⟨operation, joins, compares⟩ := operations_read (heads := heads) linked text
  let words : Meanings ζ := readings world chains heads ⟨Chain.texts text, fun value {_} => Chain.spelled text (letters_of value), operation, number⟩
  let M := told.meanings words
  have projection : ∀ id field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped := fun _ _ {_ _} _ => rfl
  have read : ∀ place : Fin chains.length, chains[place].Read M (heads place) := fun place => Links.reading_is (linked.stand _ (List.getElem_mem place.isLt)).1
    (fun id inside {_} levels => (told.ground_is (.inl (.inl ⟨_, List.getElem_mem place.isLt, inside⟩))).trans (readings_own linked inside)) projection
  have text_is : ∀ {id}, world.text = some (.constant id []) → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = if levels.length = 0 then Chain.texts text else untyped :=
    fun {_} is {_} levels => (told.ground_is (.inl (.inr is))).trans (readings_text linked is)
  have counted : ∀ place : Fin chains.length, chains[place].Counted M world := fun place => ⟨fun counting known id inside is => by
    obtain ⟨other, zero, successor, names, holds, holds', number_, zero_, successor_, reads⟩ := numbers _ known
    rw [number_] at is
    injection is with is
    subst is
    cases apart_places linked.apart inside Links.type_among
    have word_ := fun (case : Fin chains[place].cases.length) {ℓ : Nat} => ((read place).case_ case ([] : List (Metalean.Level ℓ))).trans (ite_eq_left (by rw [names]; rfl))
    refine ⟨rfl, names, zero, successor, holds, holds', zero_, successor_, fun {_} => ⟨reads.1.trans (word_ zero).symm, fun count => (reads.2 count).trans ?_⟩⟩
    rw [word_ successor]; rfl⟩
  refine consistent_standing since axiomless sane shut (told.stands (words := words) sane shut valued (fun _ _ _ _ _ _ => rfl) (fun id based => ?_) fun id declared what known kind => ?_)
  · rcases based with ⟨links, among, inside⟩ | is
    · obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
      obtain ⟨right, declared⟩ := linked.stand _ among
      refine Links.all_stand (each ⟨place, low⟩) sane right declared (linked.alone stepped (place := ⟨place, low⟩)) (read ⟨place, low⟩) (counted ⟨place, low⟩) linked.zeroed (fun other known {_ _ _} good levels levels' parameters long same => ?_) id inside
      obtain ⟨single, known⟩ := Option.ne_none_iff_exists'.mp known
      obtain ⟨other, among', rfl, _⟩ := linked.single known
      obtain ⟨place', low', rfl⟩ := List.getElem_of_mem among'
      have stands' := linked.stand _ among'
      obtain ⟨_, lies⟩ := same.right
      obtain ⟨long', rfl⟩ := Links.type_alone (each ⟨place', low'⟩) sane stands'.1 stands'.2 (linked.alone stepped (place := ⟨place', low'⟩)) (read ⟨place', low'⟩) (counted ⟨place', low'⟩) good lies
      rw [show M.call chains[place'].type levels' [] = Chain.kind (heads ⟨place', low'⟩) (by_place _ levels') from Links.type_read (each ⟨place', low'⟩) sane stands'.1 stands'.2 (linked.alone stepped (place := ⟨place', low'⟩)) (read ⟨place', low'⟩) (counted ⟨place', low'⟩) long'] at same
      obtain ⟨shape, heads_, _⟩ := TypeEq.ind_head (a₁ := Chain.args (heads ⟨place, low⟩) _) (a₂ := Chain.args (heads ⟨place', low'⟩) _) sane good same
      cases distinct _ _ (positions shape heads_); rfl
    · exact text_stands sane linked stepped text_at is (text_is is) (fun _ {_} => rfl) (projection id)
  · have apart : ¬ grounds chains id := fun ⟨links, among, inside⟩ => by
      rcases (linked.stand _ among).2.kinds inside _ known with ⟨is, _⟩ | ⟨_, _, is⟩ | ⟨_, rfl⟩ <;> first | (rw [kind] at is; cases is) | cases kind
    have untold : world.text ≠ some (.constant id []) := fun is => by
      obtain ⟨_, same, known', _⟩ := linked.texts _ is
      cases same; cases known.symm.trans known'; cases kind
    refine operated (heads := heads) sane linked text_at each read joins compares (fun id is {_} => text_is is []) (fun _ {_} => rfl) fun {_} levels => (told.ground_is (.inr ⟨_, _, known, kind⟩)).trans ?_
    split
    · next long => exact readings_operation apart known kind long
    · next short => exact readings_none apart untold known short
#print axioms consistent_chained_vouched
/-- No term is a proof of `∀ A: Prop, A` in a world of definitions, laws, opaque values, types whose cases hold nothing or one value of the type itself, texts and the counts' literals, some of them promised first, where nothing else is only supposed. -/
theorem consistent_chained {waits : Int → Prop} (came : world.CameChained all waits chains) (supposes_nothing : ∀ id declared, world.declared id = some declared → declared.kind = .postulate → world.block id ≠ none ∨ world.text = some (.constant id [])) : ¬ ∃ proof, Typed world .none proof falsehood :=
  consistent_chained_vouched came (came.holds.2.vouched supposes_nothing)
#print axioms consistent_chained
end Language.Kernel
