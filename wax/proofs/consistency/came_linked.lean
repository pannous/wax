/- What `chained.lean` asks of a world it has where it came by the rules, `World.Came`: each declaration that is no type with cases is licensed as the world is now, nothing comes back to itself, and the counts, the truths and the texts are what they were let in as.
   This is said of `World.Came` itself, so it is checked beside the kernel's rules: check_rules.py. -/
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
structure World.Kept (world : World) (all : Dependences) : Prop where
  each : ∀ id declared, world.declared id = some declared → world.Cased id ∨ ∃ law offered, declared.kind.By law offered ∧ Licensed world .none declared law offered ∧ ∀ used, Uses (declared.type :: offered.toList) used → all.Names id used
  founded : ∀ based : Int → Prop, (∀ id, world.Cased id → based id) → WellFounded fun used id => (all.beside based).Names id used
  counts : ∀ counting, world.counting = some counting → counting.Of world
  truths : ∀ yes no, world.truths = some (yes, no) → world.Truths yes no
  texts : ∀ type, world.text = some type → ∃ id declared, type = .constant id [] ∧ world.declared id = some declared ∧ declared.type = .sort (.successor .zero) ∧ declared.kind = .postulate ∧ world.block id = none
theorem Counting.Of.wider {counting : Counting} (within : world.Within larger) : counting.Of world → counting.Of larger
  | ⟨a, b, c, d, number, zero, successor, truths, is⟩ => ⟨a, b, c, d, number, zero, successor, within.truths truths, within.block is⟩
theorem World.Truths.wider {yes no : Term} (within : world.Within larger) : world.Truths yes no → larger.Truths yes no
  | ⟨a, b, c, d, yes, no, is⟩ => ⟨a, b, c, d, yes, no, is.imp within.block within.block⟩

theorem World.Kept.with (kept : world.Kept all) {declared : Declared} {own : Prop} {law : Bool} {offered : Option Term} (free : world.Free id declared) (by_ : declared.kind.By law offered) (licensed : Licensed world .none declared law offered)
    (apart : ∀ used, Uses (declared.type :: offered.toList) used → ¬ all.Reaches used id) : (world.with id declared).Kept (all.with id ⟨Uses (declared.type :: offered.toList), own⟩) where
  each := fun other known is => by
    have within : world.Within (world.with id declared) := World.with_within free
    by_cases same : other = id
    · subst same; rw [World.with_here] at is; cases is
      exact .inr ⟨law, offered, by_, licensed.wider within, fun used uses => ⟨_, by simp [Dependences.with]; rfl, uses⟩⟩
    · rw [World.with_apart same] at is
      exact (kept.each _ _ is).imp (·.wider within) fun ⟨law, offered, by_, licensed, names⟩ => ⟨law, offered, by_, licensed.wider within, fun used uses => by simpa [Dependences.Names, Dependences.with, same] using names used uses⟩
  founded := fun based cased => by
    have before := kept.founded based fun id is => cased id (is.wider (World.with_within free))
    by_cases inside : based id
    · have : (all.with id ⟨Uses (declared.type :: offered.toList), own⟩).beside based = all.beside based := funext fun other => by
        by_cases same : other = id
        · subst same; simp [Dependences.beside, inside]
        · simp [Dependences.beside, Dependences.with, same]
      rwa [this]
    · have : (all.with id ⟨Uses (declared.type :: offered.toList), own⟩).beside based = (all.beside based).with id ⟨Uses (declared.type :: offered.toList), own⟩ := funext fun other => by
        by_cases same : other = id
        · subst same; simp [Dependences.beside, Dependences.with, inside]
        · simp [Dependences.beside, Dependences.with, same]
      rw [this]; exact Dependences.founded_with before fun used uses reaches => apart used uses (Dependences.beside_reaches reaches)
  counts := fun _ is => (kept.counts _ is).wider (World.with_within free)
  truths := fun _ _ is => (kept.truths _ _ is).wider (World.with_within free)
  texts := fun type is => by
    obtain ⟨other, known, same, there, rest⟩ := kept.texts type is
    have apart : other ≠ id := fun here => (free.1 _ (here ▸ there)).2 (is.trans (by rw [same, here]))
    exact ⟨other, known, same, (World.with_apart apart).trans there, rest⟩
theorem World.grown_text : ∀ {added : List (Int × Entry)} {world : World}, (world.grown added).text = world.text ∧ (world.grown added).made = world.made
  | [], _ => ⟨rfl, rfl⟩
  | one :: added, world => World.grown_text (added := added) (world := world.with one.1 one.2.1 one.2.2)
theorem World.Kept.grown (kept : world.Kept all) {added : List (Int × Entry)} {on : Entry → Dependence → Prop} (opens : world.Opens added) (firm : ∀ one ∈ added, one.2.Firm) (cased : ∀ one ∈ added, one.2.2 ≠ none ∨ (∃ of fields, one.2.1.kind = .case of fields) ∨ ∃ facts, one.2.1.kind = .recursor facts)
    (joined : all.Joined world on added more) : (world.grown added).Kept more := by
  have stands := opens.added firm
  have within := opens.within
  have inside : ∀ one ∈ added, (world.grown added).Cased one.1 := fun one among => (cased one among).imp (fun is => by rw [(stands.here one among).2]; exact is) fun is => ⟨_, (stands.here one among).1, is⟩
  have told {id : Int} (apart : ¬ (world.grown added).Cased id) : more id = all id := joined.1 id fun one among same => apart (same ▸ inside one among)
  exact {
    each := fun id declared known => by
      by_cases is : (world.grown added).Cased id
      · exact .inl is
      · rw [(stands.still id fun one among same => is (same ▸ inside one among)).1] at known
        exact (kept.each _ _ known).imp (·.wider within) fun ⟨law, offered, by_, licensed, names⟩ => ⟨law, offered, by_, licensed.wider within, fun used uses => by rw [Dependences.Names, told is]; exact names used uses⟩
    founded := fun based covers => by
      have : more.beside based = all.beside based := funext fun id => by
        by_cases is : based id
        · simp [Dependences.beside, is]
        · simp only [Dependences.beside, is]; exact told fun cased => is (covers id cased)
      rw [this]; exact kept.founded based fun id is => covers id (is.wider within)
    counts := fun _ is => (kept.counts _ (stands.counting.symm.trans is)).wider within
    truths := fun _ _ is => (kept.truths _ _ (stands.truths.symm.trans is)).wider within
    texts := fun type is => by
      have is := stands.text.symm.trans is
      obtain ⟨id, declared, same, known, type_, kind, blockless⟩ := kept.texts type is
      have apart : ∀ one ∈ added, one.1 ≠ id := fun one among here => by
        obtain ⟨place, at_⟩ := List.getElem?_of_mem among
        obtain ⟨before, there⟩ := Option.ne_none_iff_exists'.mp (World.grown_declared (added := added.take place) (id := one.1) (world := world) (by rw [here, known]; nofun))
        exact ((opens place one at_).2.1 before there).2 (World.grown_text.1.trans (is.trans (by rw [same, here])))
      obtain ⟨a, b⟩ := stands.still id apart
      exact ⟨id, declared, same, a.trans known, type_, kind, b.trans blockless⟩ }
/-- The same declarations with more told of them. -/
theorem World.Kept.telling (kept : world.Kept all) (within : world.Within larger) (still : larger.declared = world.declared ∧ larger.block = world.block) (counts : ∀ counting, larger.counting = some counting → counting.Of larger) (truths : ∀ yes no, larger.truths = some (yes, no) → larger.Truths yes no)
    (texts : ∀ type, larger.text = some type → ∃ id declared, type = .constant id [] ∧ larger.declared id = some declared ∧ declared.type = .sort (.successor .zero) ∧ declared.kind = .postulate ∧ larger.block id = none) : larger.Kept all where
  each := fun id declared known => (kept.each id declared (still.1 ▸ known)).imp (·.wider within) fun ⟨law, offered, by_, licensed, names⟩ => ⟨law, offered, by_, licensed.wider within, names⟩
  founded := fun based covers => kept.founded based fun id is => covers id (is.wider within)
  counts := counts
  truths := truths
  texts := texts

theorem World.Came.kept {waits : Int → Prop} (came : world.Came all waits) : world.made = none → world.Kept all := by
  induction came with
  | same =>
    exact fun _ => ⟨by simp [World.empty], fun _ _ => ⟨fun _ => ⟨_, fun _ names => by have := (Dependences.beside_names.mp names).2; simp [Dependences.Names] at this⟩⟩, by simp [World.empty], by simp [World.empty], by simp [World.empty]⟩
  | declares _ free _ by_ licensed apart _ ih => exact fun bare => (ih bare).with free by_ licensed apart
  | @promises _ _ _ _ declared _ free _ kind licensed apart _ ih =>
    exact fun bare => (ih bare).with (law := false) (offered := none) free (kind ▸ .supposed) licensed fun used ⟨term, among, uses⟩ => apart used (by simp at among; exact among ▸ uses)
  | block _ _ blocked _ ih =>
    intro bare
    obtain ⟨_, _, _, rfl, ⟨ids, recursor_ids, _, _, _, _, frame, found, taken, told, _, _, rfl, opens, _, _, _, rfl, opens', _⟩, joined, joined'⟩ := blocked
    refine ((ih (World.grown_text.2.symm.trans (World.grown_text.2.symm.trans bare))).grown opens WrittenBlock.firm (fun one among => ?_) joined).grown opens' (fun one among => ?_) (fun one among => ?_) joined'
    · obtain ⟨_, _, -, among⟩ := WrittenBlock.added_among.mp among
      rcases List.mem_cons.mp among with rfl | among
      · exact .inl nofun
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; exact .inr (.inl ⟨_, _, rfl⟩)
    all_goals
      obtain ⟨_, _, is⟩ := List.mem_map.mp (List.of_mem_zip (a := one.1) (b := one.2) among).2
      rw [← is]
    · exact nofun
    · exact .inr (.inr ⟨_, rfl⟩)
  | quotients => exact nofun
  | literals _ untold untrue known type kind blockless _ truths ih =>
    intro bare
    have kept := ih bare
    refine kept.telling ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, id, id, fun is => absurd (untold.symm.trans is) nofun, fun is => absurd (untrue.symm.trans is) nofun, id⟩ ⟨rfl, rfl⟩ (fun _ is => ?_) (fun _ _ is => by cases is; exact truths) fun _ is => by cases is; exact ⟨_, _, rfl, known, type, kind, blockless⟩
    obtain ⟨_, _, _, _, _, _, _, there, _⟩ := kept.counts _ is
    exact absurd (untrue.symm.trans there) nofun
  | counts _ uncounted of _ ih =>
    exact fun bare => (ih bare).telling ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, fun is => absurd (uncounted.symm.trans is) nofun, id, id, id, id⟩ ⟨rfl, rfl⟩ (fun _ is => by cases is; exact of) (ih bare).truths (ih bare).texts
  | signs _ unsigned _ _ ih =>
    exact fun bare => (ih bare).telling ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, id, fun is => absurd (unsigned.symm.trans is) nofun, id, id, id⟩ ⟨rfl, rfl⟩ (ih bare).counts (ih bare).truths (ih bare).texts
  | binds _ _ _ _ ih => exact fun bare => (ih bare).telling (World.binding_within _ _) ⟨rfl, rfl⟩ (ih bare).counts (ih bare).truths (ih bare).texts

/-- A settled world that came by the rules, without quotients, whose types with cases are these with their cases and recursors, is as `consistent_linked` asks; and where it supposes nothing, each postulate is one of these types or the type of the texts. -/
theorem World.Came.linked {waits : Int → Prop} {chains : List Links} {patterns : List Pattern} {equalities : List Equating} (came : world.Came all waits) (settled : world.Settled) (bare : world.made = none) (listed : world.Listed chains patterns equalities)
    (cased : ∀ id declared, world.declared id = some declared → ((∃ of fields, declared.kind = .case of fields) ∨ ∃ facts, declared.kind = .recursor facts) → grounds chains patterns equalities id) :
    world.Linked chains patterns equalities ∧ world.Stepped (all.beside (grounds chains patterns equalities)) (grounds chains patterns equalities) ∧ (world.Supposes_nothing → ∀ id declared, world.declared id = some declared → declared.kind = .postulate → world.block id ≠ none ∨ world.text = some (.constant id [])) := by
  have kept := came.kept bare
  have covers : ∀ id, world.Cased id → grounds chains patterns equalities id := fun id is => is.elim (fun is => (listed.blocks id is).imp (fun ⟨links, among, same⟩ => ⟨links, among, same ▸ List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩⟩) (Or.imp (fun ⟨pattern, among, same⟩ => ⟨pattern, among, same ▸ List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩⟩) fun ⟨equating, among, same⟩ => ⟨equating, among, same ▸ List.mem_cons_self⟩)) fun ⟨_, known, kind⟩ => cased id _ known kind
  refine ⟨{ toListed := listed, settled := settled, counts := fun _ is => listed.counted (kept.counts _ is), truths := fun _ _ is => listed.truthed (kept.truths _ _ is), texts := fun _ is => ?_ }, ⟨fun id declared known => ?_, kept.founded _ covers⟩, fun supposes id declared known kind => ?_⟩
  · obtain ⟨id, declared, rfl, known, type, kind, blockless⟩ := kept.texts _ is
    exact ⟨id, rfl, settled.text_is is known type kind, blockless⟩
  · by_cases based : grounds chains patterns equalities id
    · exact .inl based
    · exact (kept.each id declared known).imp (covers id) fun ⟨law, offered, by_, licensed, names⟩ => ⟨law, offered, by_, licensed, fun used uses => Dependences.beside_names.mpr ⟨based, names used uses⟩⟩
  · rcases supposes id declared known kind with is | is | ⟨_, is, _⟩
    · exact .inl is
    · exact .inr is
    · rw [bare] at is; cases is
#print axioms World.Came.linked
end Language.Kernel
