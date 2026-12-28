/- What `chained.lean` asks of a world it has where it came by the rules, `World.Came`: each declaration that is no type with cases is licensed as the world is now, nothing comes back to itself, and the counts, the truths and the texts are what they were let in as.
   This is said of `World.Came` itself, so it is checked beside the kernel's rules: test/wax/test_checker_proof.sh. -/
import history
import linked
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

/-- What a world keeps, where it came by the rules and has no quotients. -/
structure World.Kept (world : World) : Prop where
  counts : ∀ counting, world.counting = some counting → counting.Of world
  truths : ∀ yes no, world.truths = some (yes, no) → world.Truths yes no
  signs : ∀ natural negative, world.signs = some (natural, negative) → ∃ one two, natural = .constant one [] ∧ negative = .constant two []
  texts : ∀ type, world.text = some type → ∃ id declared, type = .constant id [] ∧ world.declared id = some declared ∧ declared.type = .sort (.successor .zero) ∧ declared.kind = .postulate ∧ world.block id = none
theorem Counting.Of.wider {counting : Counting} (within : world.Within larger) : counting.Of world → counting.Of larger
  | ⟨a, b, c, d, number, zero, successor, truths, is⟩ => ⟨a, b, c, d, number, zero, successor, within.truths truths, within.block is⟩
theorem World.Truths.wider {yes no : Term} (within : world.Within larger) : world.Truths yes no → larger.Truths yes no
  | ⟨a, b, c, d, yes, no, is⟩ => ⟨a, b, c, d, yes, no, is.imp within.block within.block⟩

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
/-- What a block adds is firm: each of its entries is a type, a case or a recursor. -/
theorem recursors_firm {recursor_ids : List Int} {told : List (Term × Recursor)} {levels : List String} : ∀ one ∈ recursor_ids.zip (told.map (Recursor.entry levels)), one.2.Firm ∧ ∃ facts, one.2.1.kind = .recursor facts := fun one among => by
  obtain ⟨_, _, is⟩ := List.mem_map.mp (List.of_mem_zip (a := one.1) (b := one.2) among).2
  rw [← is]; exact ⟨nofun, _, rfl⟩
theorem World.Came.kept {waits : Int → Prop} (came : world.Came all waits) : world.made = none → world.Kept := by
  induction came with
  | same => exact fun _ => ⟨by simp [World.empty], by simp [World.empty], by simp [World.empty], by simp [World.empty]⟩
  | declares _ free _ _ _ _ _ ih | promises _ free _ _ _ _ _ ih => exact fun bare => (ih bare).with free
  | block _ _ blocked _ ih =>
    intro bare
    obtain ⟨_, _, _, rfl, ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, opens, _, _, _, rfl, opens', _⟩, _⟩ := blocked
    exact ((ih (World.grown_text.2.symm.trans (World.grown_text.2.symm.trans bare))).grown opens WrittenBlock.firm).grown opens' fun one among => (recursors_firm one among).1
  | quotients => exact nofun
  | literals _ untold untrue known _ type kind blockless _ truths ih =>
    intro bare
    have kept := ih bare
    refine ⟨fun _ is => ?_, fun _ _ is => by cases is; exact truths, kept.signs, fun _ is => by cases is; exact ⟨_, _, rfl, known, type, kind, blockless⟩⟩
    obtain ⟨_, _, _, _, _, _, _, there, _⟩ := kept.counts _ is
    exact absurd (untrue.symm.trans there) nofun
  | counts _ uncounted of _ ih => exact fun bare => ⟨fun _ is => by cases is; exact of, (ih bare).truths, (ih bare).signs, (ih bare).texts⟩
  | signs _ _ signed _ ih => exact fun bare => ⟨(ih bare).counts, (ih bare).truths, fun _ _ is => by cases is; obtain ⟨_, _, _, _, _, _, one, two, _⟩ := signed; exact ⟨_, _, one, two⟩, (ih bare).texts⟩
  | binds _ _ _ _ ih => exact fun bare => ⟨(ih bare).counts, (ih bare).truths, (ih bare).signs, (ih bare).texts⟩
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
/-- A world without quotients came one declaration after the other, beside what is its ground: its types with cases, and the type of its texts. -/
theorem World.Came.grew {waits : Int → Prop} {ground : Int → Prop} (came : world.Came all waits) : world.made = none → (∀ id, world.Cased id → ground id) → ∃ values, world.Grew ground (all.beside ground) values := by
  have next {world : World} {all : Dependences} {id : Int} {declared : Declared} {own : Prop} {law : Bool} {offered : Option Term} (before : ∃ values, world.Grew ground (all.beside ground) values) (free : world.Free id declared) (owned : ∀ id, world.single id ≠ none → world.declared id ≠ none) (by_ : declared.kind.By law offered) (licensed : Licensed world .none declared law offered)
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
  have more_told {world larger : World} {all : Dependences} (before : ∃ values, world.Grew ground (all.beside ground) values) (within : world.Within larger) (still : larger.declared = world.declared) : ∃ values, larger.Grew ground (all.beside ground) values :=
    let ⟨values, before⟩ := before; ⟨values, before.wider within fun _ _ is => .inr (still ▸ is)⟩
  induction came with
  | same => exact fun _ _ => ⟨_, by have : (Dependences.beside (fun _ => none) ground) = fun _ => none := funext fun _ => by simp [Dependences.beside]
                                    rw [this]; exact .start (by simp [World.empty])⟩
  | declares came free _ by_ licensed apart _ ih => exact fun bare covers => next (ih bare fun id is => covers id (is.wider (World.with_within free))) free (World.Came.owned came) by_ licensed apart
  | @promises _ _ _ _ declared came free _ kind licensed apart _ ih =>
    exact fun bare covers => next (law := false) (offered := none) (ih bare fun id is => covers id (is.wider (World.with_within free))) free (World.Came.owned came) (kind ▸ .supposed) licensed fun used ⟨term, among, uses⟩ => apart used (by simp at among; exact among ▸ uses)
  | block _ _ blocked _ ih =>
    intro bare covers
    obtain ⟨_, _, _, rfl, ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, opens, _, _, _, rfl, opens', _⟩, joined, joined'⟩ := blocked
    have stands := opens.added WrittenBlock.firm
    have stands' := opens'.added fun one among => (recursors_firm one among).1
    have within := opens'.within
    have inside := fun (one : Int × Entry) among => covers one.1 (World.Cased.wider within (by
      have here := stands.here one among
      obtain ⟨_, _, -, among'⟩ := WrittenBlock.added_among.mp among
      rcases List.mem_cons.mp among' with rfl | among'
      · exact .inl (by rw [here.2]; nofun)
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among'; exact .inr ⟨_, here.1, .inl ⟨_, _, rfl⟩⟩))
    have inside' := fun (one : Int × Entry) among => covers one.1 (.inr ⟨_, (stands'.here one among).1, .inr (recursors_firm one among).2⟩)
    obtain ⟨values, before⟩ := ih (World.grown_text.2.symm.trans (World.grown_text.2.symm.trans bare)) fun id is => covers id ((is.wider opens.within).wider within)
    rw [joined'.beside inside', joined.beside inside]
    refine ⟨values, (before.wider opens.within fun id declared is => ?_).wider within fun id declared is => ?_⟩
    · by_cases here : ground id
      · exact .inl here
      · exact .inr ((stands.still id fun one among same => here (same ▸ inside one among)).1.symm.trans is)
    · by_cases here : ground id
      · exact .inl here
      · exact .inr ((stands'.still id fun one among same => here (same ▸ inside' one among)).1.symm.trans is)
  | quotients => exact nofun
  | literals _ untold untrue _ _ _ _ _ _ _ ih => exact fun bare covers => more_told (ih bare covers) ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, id, id, fun is => absurd (untold.symm.trans is) nofun, fun is => absurd (untrue.symm.trans is) nofun, id⟩ rfl
  | counts _ uncounted _ _ ih => exact fun bare covers => more_told (ih bare covers) ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, fun is => absurd (uncounted.symm.trans is) nofun, id, id, id, id⟩ rfl
  | signs _ unsigned _ _ ih => exact fun bare covers => more_told (ih bare covers) ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, id, fun is => absurd (unsigned.symm.trans is) nofun, id, id, id⟩ rfl
  | binds _ _ _ _ ih => exact fun bare covers => more_told (ih bare covers) (World.binding_within _ _) rfl

/-- A settled world that came by the rules, without quotients, whose types with cases are these with their cases and recursors, is as `consistent_world` asks; and where it supposes nothing, each postulate is one of these types or the type of the texts. -/
theorem World.Came.linked {waits : Int → Prop} {chains : List Links} {patterns : List Pattern} {equalities : List Equating} (came : world.Came all waits) (settled : world.Settled) (bare : world.made = none) (listed : world.Listed chains patterns equalities)
    (cased : ∀ id declared, world.declared id = some declared → ((∃ of fields, declared.kind = .case of fields) ∨ ∃ facts, declared.kind = .recursor facts) → grounds chains patterns equalities id) :
    world.Linked chains patterns equalities ∧ (∃ values, world.Grew (world.ground chains patterns equalities) (all.beside (world.ground chains patterns equalities)) values) ∧ (world.Supposes_nothing → ∀ id declared, world.declared id = some declared → declared.kind = .postulate → world.block id ≠ none ∨ world.text = some (.constant id [])) := by
  have kept := came.kept bare
  refine ⟨{ toListed := listed, settled := settled, counts := fun _ is => listed.counted (kept.counts _ is), truths := fun _ _ is => listed.truthed (kept.truths _ _ is), signs := kept.signs, texts := fun _ is => ?_ }, came.grew bare fun id is => .inl (is.elim (fun is => ?_) fun ⟨_, known, kind⟩ => cased id _ known kind), fun supposes id declared known kind => ?_⟩
  · obtain ⟨id, declared, rfl, known, type, kind, blockless⟩ := kept.texts _ is
    exact ⟨id, rfl, settled.text_is is known type kind, blockless⟩
  · exact (listed.blocks id is).imp (fun ⟨links, among, same⟩ => ⟨links, among, same ▸ List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩⟩) (Or.imp (fun ⟨pattern, among, same⟩ => ⟨pattern, among, same ▸ List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩⟩) fun ⟨equating, among, same⟩ => ⟨equating, among, same ▸ List.mem_cons_self⟩)
  · rcases supposes id declared known kind with is | is | ⟨_, is, _⟩
    · exact .inl is
    · exact .inr is
    · rw [bare] at is; cases is
#print axioms World.Came.linked
end Language.Kernel
