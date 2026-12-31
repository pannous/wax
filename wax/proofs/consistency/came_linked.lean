/- What `chained.lean` asks of a world it has where it came by the rules, `World.Came`: each declaration that is no type with cases is licensed as the world is now, nothing comes back to itself, and the counts, the truths and the texts are what they were let in as.
   This is said of `World.Came` itself, so it is checked beside the kernel's rules: test/wax/test_checker_proof.sh. -/
import history
import linked
import came_promises
import came_settled
namespace Language.Kernel
variable {world larger : World} {all more : Dependences} {id : Int}

/-- A type with cases, one of its cases or a recursor. -/
def World.Cased (world : World) (id : Int) : Prop := world.block id ≠ none ∨ ∃ declared, world.declared id = some declared ∧ ((∃ of fields, declared.kind = .case of fields) ∨ ∃ facts, declared.kind = .recursor facts)
theorem World.Cased.wider (within : world.Within larger) : world.Cased id → larger.Cased id
  | .inl is => let ⟨_, is⟩ := Option.ne_none_iff_exists'.mp is; .inl (by rw [within.block is]; nofun)
  | .inr ⟨⟨_, _, _⟩, is, kinds⟩ => .inr ⟨_, within.known is (by rcases kinds with ⟨_, _, same⟩ | ⟨_, same⟩ <;> cases same <;> nofun), kinds⟩
open Classical in
/-- The dependences without what these constants name. -/
noncomputable def Dependences.beside (all : Dependences) (based : Int → Prop) : Dependences := fun id => if based id then none else all id
theorem Dependences.beside_names {based : Int → Prop} {used : Int} : (all.beside based).Names id used ↔ ¬ based id ∧ all.Names id used := by
  unfold Dependences.Names Dependences.beside; split <;> simp [*]
theorem Dependences.beside_reaches {based : Int → Prop} {start last : Int} (reaches : (all.beside based).Reaches start last) : all.Reaches start last := by
  induction reaches with
  | here => exact .here
  | through step _ ih => exact .through (Dependences.beside_names.mp step).2 ih

/-- What a world keeps, where it came by the rules. -/
structure World.Kept (world : World) : Prop where
  counts : ∀ counting, world.counting = some counting → counting.Of world
  truths : ∀ yes no, world.truths = some (yes, no) → world.Truths yes no
  signs : ∀ natural negative, world.signs = some (natural, negative) → ∃ one two, natural = .constant one [] ∧ negative = .constant two []
  texts : ∀ type, world.text = some type → ∃ id declared, type = .constant id [] ∧ world.declared id = some declared ∧ declared.type = .sort (.successor .zero) ∧ declared.kind = .postulate ∧ world.block id = none
theorem Counting.Of.wider {counting : Counting} (within : world.Within larger) : counting.Of world → counting.Of larger
  | ⟨a, b, c, d, number, zero, successor, truths, is⟩ => ⟨a, b, c, d, number, zero, successor, within.truths truths, within.block is⟩
theorem World.Truths.wider {yes no : Term} (within : world.Within larger) : world.Truths yes no → larger.Truths yes no
  | ⟨a, b, c, d, e, yes, no, is⟩ => ⟨a, b, c, d, e, yes, no, is.imp within.block within.block⟩

theorem World.Kept.with (kept : world.Kept) {declared : Declared} (free : world.Free id declared) : (world.with id declared).Kept where
  counts := fun _ is => (kept.counts _ is).wider (World.with_within free)
  truths := fun _ _ is => (kept.truths _ _ is).wider (World.with_within free)
  signs := kept.signs
  texts := fun type is => by
    obtain ⟨other, known, same, there, rest⟩ := kept.texts type is
    have apart : other ≠ id := fun here => (free.1 _ (here ▸ there)).2 (is.trans (by rw [same, here]))
    exact ⟨other, known, same, (World.with_apart apart).trans there, rest⟩
theorem World.grown_text : ∀ {added : List (Int × Entry)} {world : World}, (world.grown added).text = world.text ∧ (world.grown added).made = world.made
  | [], _ => ⟨rfl, rfl⟩
  | one :: added, world => World.grown_text (added := added) (world := world.with one.1 one.2.1 one.2.2)
theorem World.Kept.grown (kept : world.Kept) {added : List (Int × Entry)} (opens : world.Opens added) (firm : ∀ one ∈ added, one.2.Firm) : (world.grown added).Kept := by
  have stands := opens.added firm
  have within := opens.within
  exact {
    counts := fun _ is => (kept.counts _ (stands.counting.symm.trans is)).wider within
    truths := fun _ _ is => (kept.truths _ _ (stands.truths.symm.trans is)).wider within
    signs := fun _ _ is => kept.signs _ _ (stands.signs.symm.trans is)
    texts := fun type is => by
      have is := stands.text.symm.trans is
      obtain ⟨id, declared, same, known, type_, kind, blockless⟩ := kept.texts type is
      have apart : ∀ one ∈ added, one.1 ≠ id := fun one among here => by
        obtain ⟨place, at_⟩ := List.getElem?_of_mem among
        obtain ⟨before, there⟩ := Option.ne_none_iff_exists'.mp (World.grown_declared (added := added.take place) (id := one.1) (world := world) (by rw [here, known]; nofun))
        exact ((opens place one at_).2.1 before there).2 (World.grown_text.1.trans (is.trans (by rw [same, here])))
      obtain ⟨a, b⟩ := stands.still id apart
      exact ⟨id, declared, same, a.trans known, type_, kind, b.trans blockless⟩ }
/-- What holds of nothing, and of a list with one more at its end once it holds of the list, holds of every list. -/
theorem List.from_front {α : Type} {holds : List α → Prop} (nil : holds []) (more : ∀ front last, holds front → holds (front ++ [last])) (list : List α) : holds list := by
  suffices ∀ list : List α, holds list.reverse by simpa using this list.reverse
  intro list
  induction list with
  | nil => exact nil
  | cons first rest ih => rw [List.reverse_cons]; exact more _ _ ih
/-- What is new stands in the larger world as it was let in, and what is none of it is as it was. -/
theorem World.Fresh.added : ∀ {added : List (Int × Entry)}, world.Fresh added → world.Opens added → (∀ one ∈ added, one.2.2 = none) →
    (added.map (·.1)).Nodup ∧ (∀ one ∈ added, (world.grown added).declared one.1 = some one.2.1 ∧ (world.grown added).block one.1 = none) ∧ ∀ id, (∀ one ∈ added, one.1 ≠ id) → (world.grown added).declared id = world.declared id ∧ (world.grown added).block id = world.block id := fun {added} => by
  induction added using List.from_front with
  | nil => exact fun _ _ _ => ⟨.nil, nofun, fun _ _ => ⟨rfl, rfl⟩⟩
  | more front last ih =>
    intro fresh opens blockless
    have early {place : Nat} {one : Int × Entry} (is : front[place]? = some one) : (front ++ [last])[place]? = some one ∧ (front ++ [last]).take place = front.take place := by
      have low := (List.getElem?_eq_some_iff.mp is).1
      exact ⟨by rw [List.getElem?_append_left low]; exact is, List.take_append_of_le_length (Nat.le_of_lt low)⟩
    obtain ⟨distinct, here, still⟩ := ih (fun place one is => by have := fresh place one (early is).1; rwa [(early is).2] at this) (fun place one is => by have := opens place one (early is).1; rwa [(early is).2] at this) fun one among => blockless one (List.mem_append_left _ among)
    have new := fresh front.length last (by simp)
    have free := (opens front.length last (by simp)).2.2
    rw [List.take_left] at new free
    have none_ := blockless last (by simp)
    have grown : world.grown (front ++ [last]) = (world.grown front).with last.1 last.2.1 := by rw [World.grown_one, none_]
    have apart : ∀ one ∈ front, one.1 ≠ last.1 := fun one among same => by have := (here one among).1; rw [same, new] at this; cases this
    rw [grown]
    refine ⟨?_, fun one among => ?_, fun id never => ?_⟩
    · rw [List.map_append, List.nodup_append]
      exact ⟨distinct, by simp, fun a inside b inside' => by obtain ⟨one, among, rfl⟩ := List.mem_map.mp inside; simp at inside'; exact inside' ▸ apart one among⟩
    · rcases List.mem_append.mp among with among | among
      · rw [World.with_apart (apart one among)]; exact here one among
      · cases List.mem_singleton.mp among; exact ⟨World.with_here, free⟩
    · rw [World.with_apart (never last (by simp)).symm]; exact still id fun one among => never one (List.mem_append_left _ among)
theorem Parting.blockless {parting : Parting} : (∀ one ∈ parting.added, one.2.2 = none) ∧ parting.added.map (·.1) = parting.ids := by simp [Parting.added, Quotients.parts, Quotients.entries, Parting.ids]
theorem World.Kept.parting (kept : world.Kept) (none_ : world.made = none) {parting : Parting} (opens : world.Opens parting.added) (fresh : world.Fresh parting.added) : ((world.grown parting.added).making parting.maker).Kept := by
  have within := opens.within
  have within' : (world.grown parting.added).Within ((world.grown parting.added).making parting.maker) := World.making_within (World.grown_text.2.trans none_) _
  obtain ⟨_, _, still⟩ := fresh.added opens Parting.blockless.1
  exact {
    counts := fun _ is => ((kept.counts _ is).wider within).wider within'
    truths := fun _ _ is => ((kept.truths _ _ is).wider within).wider within'
    signs := kept.signs
    texts := fun type is => by
      obtain ⟨id, declared, same, known, type_, kind, blockless⟩ := kept.texts type is
      obtain ⟨a, b⟩ := still id fun one among here => by have := fresh.start one among; rw [here, known] at this; cases this
      exact ⟨id, declared, same, a.trans known, type_, kind, b.trans blockless⟩ }
/-- What a block adds is firm: each of its entries is a type, a case or a recursor. -/
theorem recursors_firm {recursor_ids : List Int} {told : List (Term × Recursor)} {levels : List String} : ∀ one ∈ recursor_ids.zip (told.map (Recursor.entry levels)), one.2.Firm ∧ ∃ facts, one.2.1.kind = .recursor facts := fun one among => by
  obtain ⟨_, _, is⟩ := List.mem_map.mp (List.of_mem_zip (a := one.1) (b := one.2) among).2
  rw [← is]; exact ⟨nofun, _, rfl⟩
theorem World.Came.kept {waits : Int → Prop} (came : world.Came all waits) : world.Kept := by
  induction came with
  | same => exact ⟨by simp [World.empty], by simp [World.empty], by simp [World.empty], by simp [World.empty]⟩
  | declares _ free _ _ _ _ _ ih | promises _ free _ _ _ _ _ ih => exact ih.with free
  | block _ _ blocked _ ih =>
    obtain ⟨_, _, _, rfl, ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, opens, _, _, _, rfl, opens', _⟩, _⟩ := blocked
    exact (ih.grown opens WrittenBlock.firm).grown opens' fun one among => (recursors_firm one among).1
  | quotients _ none_ _ opens fresh _ _ ih => exact ih.parting (parting := ⟨_, _, _, _, _⟩) none_ opens fresh
  | literals _ untold untrue known _ type kind blockless _ truths ih =>
    refine ⟨fun _ is => ?_, fun _ _ is => by cases is; exact truths, ih.signs, fun _ is => by cases is; exact ⟨_, _, rfl, known, type, kind, blockless⟩⟩
    obtain ⟨_, _, _, _, _, _, _, there, _⟩ := ih.counts _ is
    exact absurd (untrue.symm.trans there) nofun
  | counts _ uncounted of _ ih => exact ⟨fun _ is => by cases is; exact of, ih.truths, ih.signs, ih.texts⟩
  | signs _ _ signed _ ih => exact ⟨ih.counts, ih.truths, fun _ _ is => by cases is; obtain ⟨_, _, _, _, _, _, one, two, _⟩ := signed; exact ⟨_, _, one, two⟩, ih.texts⟩
  | binds _ _ _ _ ih => exact ⟨ih.counts, ih.truths, ih.signs, ih.texts⟩
/-- A type of one case is declared. -/
theorem World.Came.owned {waits : Int → Prop} (came : world.Came all waits) : ∀ id, world.single id ≠ none → world.declared id ≠ none := by
  have settled {world : World} (settled : world.Settled) : ∀ id, world.single id ≠ none → world.declared id ≠ none := fun id is => by
    obtain ⟨_, is⟩ := Option.ne_none_iff_exists'.mp is
    obtain ⟨_, _, known, _⟩ := settled.whole.structures _ _ is
    rw [known]; nofun
  induction came with
  | same => exact fun _ is => absurd rfl is
  | declares _ _ _ _ _ _ is | promises _ _ _ _ _ _ is | block _ _ _ is | quotients _ _ _ _ _ _ is | counts _ _ _ is | signs _ _ _ is => exact settled is
  | literals _ _ _ _ _ _ _ _ _ _ ih | binds _ _ _ _ ih => exact ih
/-- One more declaration beside the ground. -/
theorem Dependences.beside_with {based : Int → Prop} {one : Dependence} : (based id → (all.with id one).beside based = all.beside based) ∧ (¬ based id → (all.with id one).beside based = (all.beside based).with id one) := by
  constructor <;> intro inside <;> funext other <;> by_cases same : other = id
  · subst same; simp [Dependences.beside, inside]
  · simp [Dependences.beside, Dependences.with, same]
  · subst same; simp [Dependences.beside, Dependences.with, inside]
  · simp [Dependences.beside, Dependences.with, same]
/-- What joins as ground is not told of. -/
theorem Dependences.Joined.beside {based : Int → Prop} {on : Entry → Dependence → Prop} {added : List (Int × Entry)} (joined : all.Joined world on added more) (inside : ∀ one ∈ added, based one.1) : more.beside based = all.beside based := funext fun id => by
  by_cases is : based id
  · simp [Dependences.beside, is]
  · simp only [Dependences.beside, is]; exact joined.1 id fun one among same => is (same ▸ inside one among)
/-- The quotients of a world that came so, if it has them: over a type of equality, each declared as it was let in, under an id of no block and no promise. -/
def World.Keeps (world : World) (waits : Int → Prop) : Option Parting → Prop
  | none => world.made = none
  | some one => one.Declared world ∧ one.ids.Nodup ∧ (∀ id ∈ one.ids, world.block id = none ∧ ¬ waits id) ∧ ∃ block, world.block one.equality = some block ∧ block.Equates one.equality
/-- A step that changes no declaration but a promise's leaves them. -/
theorem World.Keeps.wider {waits waits' : Int → Prop} {parting : Option Parting} (keeps : world.Keeps waits parting) (within : world.Within larger) (made : larger.made = world.made)
    (still : ∀ id, world.declared id ≠ none → ¬ waits id → larger.declared id = world.declared id ∧ larger.block id = world.block id ∧ ¬ waits' id) : larger.Keeps waits' parting := by
  cases parting with
  | none => exact made.trans keeps
  | some one =>
    obtain ⟨⟨each, maker⟩, distinct, apart, block, there, equates⟩ := keeps
    have own : ∀ id ∈ one.ids, world.declared id ≠ none := fun id among => by
      rw [← Parting.blockless.2] at among
      obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp among
      rw [each _ inside]; nofun
    refine ⟨⟨fun entry inside => ?_, made.trans maker⟩, distinct, fun id among => ?_, block, within.block there, equates⟩
    · have among : entry.1 ∈ one.ids := Parting.blockless.2 ▸ List.mem_map.mpr ⟨_, inside, rfl⟩
      exact (still _ (own _ among) (apart _ among).2).1.trans (each _ inside)
    · obtain ⟨_, b, c⟩ := still id (own _ among) (apart _ among).2
      exact ⟨b.trans (apart _ among).1, c⟩
/-- A world came one declaration after the other, beside what is its ground: its types with cases, the type of its texts and its quotients. -/
theorem World.Came.grew {waits : Int → Prop} (came : world.Came all waits) : ∃ parting, world.Keeps waits parting ∧ ∀ ground : Int → Prop, (∀ id, world.Cased id → ground id) → (∀ one ∈ parting, ∀ id ∈ one.ids, ground id) → ∃ values, world.Grew ground (all.beside ground) values := by
  have next {ground : Int → Prop} {world : World} {all : Dependences} {id : Int} {declared : Declared} {own : Prop} {law : Bool} {offered : Option Term} (before : ∃ values, world.Grew ground (all.beside ground) values) (free : world.Free id declared) (owned : ∀ id, world.single id ≠ none → world.declared id ≠ none) (by_ : declared.kind.By law offered) (licensed : Licensed world .none declared law offered)
      (apart : ∀ used, Uses (declared.type :: offered.toList) used → ¬ all.Reaches used id) : ∃ values, (world.with id declared).Grew ground ((all.with id ⟨Uses (declared.type :: offered.toList), own⟩).beside ground) values := by
    obtain ⟨values, before⟩ := before
    by_cases inside : ground id
    · rw [Dependences.beside_with.1 inside]
      refine ⟨values, before.wider (World.with_within free) fun other declared is => ?_⟩
      by_cases same : other = id
      · exact .inl (same ▸ inside)
      · exact .inr ((World.with_apart same).symm.trans is)
    · rw [Dependences.beside_with.2 inside]
      exact ⟨_, before.declares inside free owned by_ licensed fun used uses reaches => apart used uses (Dependences.beside_reaches reaches)⟩
  have more_told {ground : Int → Prop} {world larger : World} {all : Dependences} (before : ∃ values, world.Grew ground (all.beside ground) values) (within : world.Within larger) (still : larger.declared = world.declared) : ∃ values, larger.Grew ground (all.beside ground) values :=
    let ⟨values, before⟩ := before; ⟨values, before.wider within fun _ _ is => .inr (still ▸ is)⟩
  have same_told {world larger : World} {all : Dependences} {waits : Int → Prop} (within : world.Within larger) (still : larger.declared = world.declared) (blocks : larger.block = world.block) (made : larger.made = world.made) (before : ∃ parting, world.Keeps waits parting ∧ ∀ ground : Int → Prop, (∀ id, world.Cased id → ground id) → (∀ one ∈ parting, ∀ id ∈ one.ids, ground id) → ∃ values, world.Grew ground (all.beside ground) values) :
      ∃ parting, larger.Keeps waits parting ∧ ∀ ground : Int → Prop, (∀ id, larger.Cased id → ground id) → (∀ one ∈ parting, ∀ id ∈ one.ids, ground id) → ∃ values, larger.Grew ground (all.beside ground) values :=
    let ⟨parting, keeps, grew⟩ := before
    ⟨parting, keeps.wider within made fun id _ calm => ⟨by rw [still], by rw [blocks], calm⟩, fun ground covers own => more_told (grew ground (fun id is => covers id (is.wider within)) own) within still⟩
  induction came with
  | same => exact ⟨none, rfl, fun ground _ _ => ⟨_, by have : (Dependences.beside (fun _ => none) ground) = fun _ => none := funext fun _ => by simp [Dependences.beside]
                                                       rw [this]; exact .start (by simp [World.empty])⟩⟩
  | @declares _ _ _ new _ _ _ _ came free kept by_ licensed apart _ ih =>
    obtain ⟨parting, keeps, grew⟩ := ih
    refine ⟨parting, keeps.wider (World.with_within free) rfl fun id known calm => ?_, fun ground covers own => next (grew ground (fun id is => covers id (is.wider (World.with_within free))) own) free (World.Came.owned came) by_ licensed apart⟩
    have not : id ≠ new := fun same => calm (same ▸ kept (same ▸ known))
    exact ⟨World.with_apart not, World.with_block_apart not, fun is => calm is.1⟩
  | @promises _ _ _ new declared came free kept kind licensed apart _ ih =>
    obtain ⟨parting, keeps, grew⟩ := ih
    refine ⟨parting, keeps.wider (World.with_within free) rfl fun id known calm => ?_, fun ground covers own => next (law := false) (offered := none) (grew ground (fun id is => covers id (is.wider (World.with_within free))) own) free (World.Came.owned came) (kind ▸ .supposed) licensed fun used ⟨term, among, uses⟩ => apart used (by simp at among; exact among ▸ uses)⟩
    have not : id ≠ new := fun same => calm (same ▸ kept (same ▸ known))
    exact ⟨World.with_apart not, World.with_block_apart not, fun is => is.elim calm not⟩
  | block _ vacant blocked _ ih =>
    obtain ⟨parting, keeps, grew⟩ := ih
    obtain ⟨_, _, _, rfl, ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, opens, _, _, _, rfl, opens', _, fresh⟩, joined, joined'⟩ := blocked
    have stands := opens.added WrittenBlock.firm
    have stands' := opens'.added fun one among => (recursors_firm one among).1
    have within := opens'.within
    refine ⟨parting, keeps.wider (opens.within.then within) (World.grown_text.2.trans World.grown_text.2) fun id known calm => ?_, fun ground covers own => ?_⟩
    · have apart := stands.still id fun one among same => by
        obtain ⟨place, at_⟩ := List.getElem?_of_mem among
        rcases vacant place one at_ with none_ | ⟨is, _⟩
        · exact World.grown_declared (added := _) (same ▸ known) none_
        · exact calm (same ▸ is)
      have apart' := stands'.still id fun one among same => World.grown_declared (added := _) (same ▸ known) (fresh one.1 (List.of_mem_zip (a := one.1) (b := one.2) among).1)
      exact ⟨apart'.1.trans apart.1, apart'.2.trans apart.2, fun is => calm is.1⟩
    have inside := fun (one : Int × Entry) among => covers one.1 (World.Cased.wider within (by
      have here := stands.here one among
      obtain ⟨_, _, -, among'⟩ := WrittenBlock.added_among.mp among
      rcases List.mem_cons.mp among' with rfl | among'
      · exact .inl (by rw [here.2]; nofun)
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among'; exact .inr ⟨_, here.1, .inl ⟨_, _, rfl⟩⟩))
    have inside' := fun (one : Int × Entry) among => covers one.1 (.inr ⟨_, (stands'.here one among).1, .inr (recursors_firm one among).2⟩)
    obtain ⟨values, before⟩ := grew ground (fun id is => covers id ((is.wider opens.within).wider within)) own
    rw [joined'.beside inside', joined.beside inside]
    refine ⟨values, (before.wider opens.within fun id declared is => ?_).wider within fun id declared is => ?_⟩
    · by_cases here : ground id
      · exact .inl here
      · exact .inr ((stands.still id fun one among same => here (same ▸ inside one among)).1.symm.trans is)
    · by_cases here : ground id
      · exact .inl here
      · exact .inr ((stands'.still id fun one among same => here (same ▸ inside' one among)).1.symm.trans is)
  | @quotients world _ _ _ equality quotient maker lifter inducter came none_ equates opens fresh joined _ ih =>
    obtain ⟨before, keeps, grew⟩ := ih
    obtain rfl : before = none := by
      cases before with
      | none => rfl
      | some one => exact absurd (none_.symm.trans keeps.1.made) nofun
    obtain ⟨block, there, is⟩ := equates
    let parting : Parting := ⟨equality, quotient, maker, lifter, inducter⟩
    have opens : world.Opens parting.added := opens
    have fresh : world.Fresh parting.added := fresh
    obtain ⟨distinct, here, still⟩ := fresh.added opens Parting.blockless.1
    have within : world.Within ((world.grown parting.added).making maker) := opens.within.then (World.making_within (World.grown_text.2.trans none_) _)
    refine ⟨some parting, ⟨⟨fun one among => (here one among).1, rfl⟩, Parting.blockless.2 ▸ distinct, fun id among => ?_, block, within.block there, is⟩, fun ground covers own => ?_⟩
    · rw [← Parting.blockless.2] at among
      obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
      exact ⟨(here one inside).2, World.Came.quotient_kept came (fresh.start one inside)⟩
    · have inside : ∀ one ∈ parting.added, ground one.1 := fun one among => own parting rfl _ (Parting.blockless.2 ▸ List.mem_map.mpr ⟨_, among, rfl⟩)
      obtain ⟨values, before⟩ := grew ground (fun id is => covers id (is.wider within)) nofun
      rw [Dependences.Joined.beside (added := parting.added) joined inside]
      refine ⟨values, before.wider within fun id declared is => ?_⟩
      by_cases here : ground id
      · exact .inl here
      · exact .inr ((still id fun one among same => here (same ▸ inside one among)).1.symm.trans is)
  | @literals world _ _ _ _ _ _ _ untold untrue _ _ _ _ _ _ _ ih => exact same_told (world := world) ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, id, id, fun is => absurd (untold.symm.trans is) nofun, fun is => absurd (untrue.symm.trans is) nofun, id⟩ rfl rfl rfl ih
  | @counts world _ _ _ _ uncounted _ _ ih => exact same_told (world := world) ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, fun is => absurd (uncounted.symm.trans is) nofun, id, id, id, id⟩ rfl rfl rfl ih
  | @signs world _ _ _ _ _ unsigned _ _ ih => exact same_told (world := world) ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, id, fun is => absurd (unsigned.symm.trans is) nofun, id, id, id⟩ rfl rfl rfl ih
  | binds _ _ _ _ ih => exact same_told (World.binding_within _ _) rfl rfl rfl ih

/-- The type of equality the quotients are over is one of the equalities, where none of these types with parameters has the form of one. -/
theorem World.equating_of {chains : List Links} {among : Pattern → Prop} {equalities : List Equating} (stand : ∀ links ∈ chains, links.Declared world) (patterned : ∀ pattern, among pattern → pattern.Declared world) (unequal : ∀ pattern, among pattern → ∀ id ∈ pattern.types, ¬ pattern.block.Equates id) {equality : Int} {block : Block}
    (blocks : world.block equality ≠ none → (∃ links ∈ chains, equality = links.type) ∨ (∃ pattern, among pattern ∧ equality ∈ pattern.types) ∨ ∃ equating ∈ equalities, equality = equating.type) (there : world.block equality = some block) (equates : block.Equates equality) : ∃ equating ∈ equalities, equality = equating.type := by
  rcases blocks (by rw [there]; nofun) with ⟨links, among, rfl⟩ | ⟨pattern, among, type⟩ | is
  · cases (stand _ among).block.symm.trans there
    obtain ⟨_, _, _, _, params, _⟩ := equates; cases params
  · obtain rfl := Option.some.inj (((patterned _ among).block _ type).symm.trans there)
    exact absurd equates (unequal _ among _ type)
  · exact is
/-- What belongs to one of these types is a type with cases, one of its cases or its recursor; what does not is a value. -/
theorem World.Listed.cased {chains : List Links} {layers : List Layer} {equalities : List Equating} (listed : world.Listed chains layers equalities) (is : grounds chains layers equalities id) : world.Cased id ∨ ∃ declared, world.declared id = some declared ∧ ((∃ value, declared.kind = .value value) ∨ declared.kind = .opaque) := by
  rcases is with ⟨links, among, inside⟩ | ⟨pattern | one, among, inside⟩ | ⟨equating, among, inside⟩
  · obtain ⟨_, declared⟩ := listed.stand _ among
    obtain ⟨one, there, rfl⟩ := List.mem_map.mp inside
    have known := declared.each _ there
    simp only [Links.added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at there
    rcases there with (rfl | ⟨_, _, rfl⟩) | rfl
    · exact .inl (.inl (by rw [declared.block]; nofun))
    · exact .inl (.inr ⟨_, known, .inl ⟨_, _, rfl⟩⟩)
    · exact .inl (.inr ⟨_, known, .inr ⟨_, rfl⟩⟩)
  · obtain ⟨_, declared⟩ := listed.patterned _ among
    have there := inside
    obtain ⟨one, among_, rfl⟩ := List.mem_map.mp inside
    have known := declared.each _ among_
    rcases declared.kinds there known with ⟨type, _⟩ | kind | ⟨_, _, kind⟩
    · exact .inl (.inl (by rw [declared.block _ type]; nofun))
    · exact .inl (.inr ⟨_, known, .inl kind⟩)
    · exact .inl (.inr ⟨_, known, .inr ⟨_, kind⟩⟩)
  · cases List.mem_singleton.mp inside
    obtain ⟨there, _, kind⟩ := listed.valued one among
    exact .inr ⟨_, there, kind.imp_left fun kind => ⟨_, kind⟩⟩
  · obtain ⟨_, declared⟩ := listed.equated _ among
    have each := declared.each
    simp only [Equating.added, List.forall_mem_cons] at each
    simp only [Equating.ids, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · exact .inl (.inl (by rw [declared.block]; nofun))
    · exact .inl (.inr ⟨_, each.2.1, .inl ⟨_, _, rfl⟩⟩)
    · exact .inl (.inr ⟨_, each.2.2.1, .inr ⟨_, rfl⟩⟩)
/-- A world that came by the rules, whose types with cases are these with their cases and recursors, an equality listed as one, is as `consistent_world` asks, its quotients too; and where it supposes nothing, each postulate is one of these types, the type of the texts, one of the quotients or of their type. -/
theorem World.Came.linked {waits : Int → Prop} {chains : List Links} {layers : List Layer} {equalities : List Equating} (came : world.Came all waits) (listed : world.Listed chains layers equalities) (unequal : ∀ pattern, .types pattern ∈ layers → ∀ id ∈ pattern.types, ¬ pattern.block.Equates id)
    (cased : ∀ id declared, world.declared id = some declared → ((∃ of fields, declared.kind = .case of fields) ∨ ∃ facts, declared.kind = .recursor facts) → grounds chains layers equalities id) :
    ∃ parting, world.Linked chains layers equalities ∧ world.Divided chains layers equalities parting ∧ (∃ values, world.Grew (world.basis chains layers equalities parting) (all.beside (world.basis chains layers equalities parting)) values) ∧
      (world.Supposes_nothing → ∀ id declared, world.declared id = some declared → declared.kind = .postulate → world.block id ≠ none ∨ world.text = some (.constant id []) ∨ (∃ one ∈ parting, id ∈ one.ids) ∨ declared.type = Quotients.former) := by
  have settled := came.settled_counted.1
  have kept := came.kept
  obtain ⟨parting, keeps, grew⟩ := came.grew
  have texts : ∀ type, world.text = some type → ∃ id, type = .constant id [] ∧ world.declared id = some ⟨[], .sort (.successor .zero), .postulate⟩ ∧ world.block id = none := fun _ is => by
    obtain ⟨id, declared, rfl, known, type, kind, blockless⟩ := kept.texts _ is
    exact ⟨id, rfl, settled.text_is is known type kind, blockless⟩
  refine ⟨parting, { toListed := listed, settled := settled, counts := fun _ is => listed.counted (kept.counts _ is), truths := fun _ _ is => listed.truthed (kept.truths _ _ is), signs := kept.signs, texts }, ?_, grew _ (fun id is => .inl (.inl (is.elim (fun is => ?_) fun ⟨_, known, kind⟩ => cased id _ known kind))) fun one among id inside => .inr ⟨one, among, inside⟩, fun supposes id declared known kind => ?_⟩
  · refine ⟨fun one among => ?_, fun one among id inside is => ?_⟩ <;> cases among <;> obtain ⟨declared, distinct, apart, block, there, equates⟩ := keeps
    · exact ⟨distinct, declared, World.equating_of (fun links among => (listed.stand links among).2) (fun pattern among => (listed.patterned pattern among).2) unequal (listed.blocks _) there equates⟩
    · have blockless := (apart id inside).1
      obtain ⟨entry, among, rfl⟩ := List.mem_map.mp (Parting.blockless.2 ▸ inside)
      have known := declared.each _ among
      have which : entry.2.1.levels ≠ [] ∧ (∀ of fields, entry.2.1.kind ≠ .case of fields) ∧ (∀ facts, entry.2.1.kind ≠ .recursor facts) ∧ (∀ value, entry.2.1.kind ≠ .value value) ∧ entry.2.1.kind ≠ .opaque := by
        simp only [Parting.added, Quotients.parts, Quotients.entries, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at among
        rcases among with rfl | rfl | rfl | rfl <;> exact ⟨nofun, nofun, nofun, nofun, nofun⟩
      rcases is with is | is
      · rcases listed.cased is with (is | ⟨_, there, kinds⟩) | ⟨_, there, kinds⟩
        · exact is blockless
        · cases known.symm.trans there
          exact kinds.elim (fun ⟨_, _, kind⟩ => which.2.1 _ _ kind) fun ⟨_, kind⟩ => which.2.2.1 _ kind
        · cases known.symm.trans there
          exact kinds.elim (fun ⟨_, kind⟩ => which.2.2.2.1 _ kind) which.2.2.2.2
      · obtain ⟨_, same, there, _⟩ := texts _ is
        cases same; rw [Option.some.inj (known.symm.trans there)] at which; exact which.1 rfl
  · exact (listed.blocks id is).imp (fun ⟨links, among, same⟩ => ⟨links, among, same ▸ List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩⟩) (Or.imp (fun ⟨pattern, among, type⟩ => ⟨.types pattern, among, Pattern.types_among type⟩) fun ⟨equating, among, same⟩ => ⟨equating, among, same ▸ List.mem_cons_self⟩)
  · rcases supposes id declared known kind with is | is | ⟨maker, is, same⟩
    · exact .inl is
    · exact .inr (.inl is)
    · rcases same with rfl | same
      · cases parting with
        | none => exact absurd (is.symm.trans keeps) nofun
        | some one => exact .inr (.inr (.inl ⟨one, rfl, by cases is.symm.trans keeps.1.made; simp [Parting.ids]⟩))
      · exact .inr (.inr (.inr same))
#print axioms World.Came.linked
end Language.Kernel
