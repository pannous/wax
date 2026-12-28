/- Each variable of a making stands for one container alone: every one was made anew. -/
import turnings
import supposed_lists
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000

/-- Values made one after another, each with variables of its own that no other has. -/
theorem Chained.all_apart {β : Type} {before types : List Term} {steps : Nat → List Term → List Term → β → Prop} {made : List β} {keys : β → List Int} (h : Chained before steps made types) (grows : ∀ {place t t' one}, steps place t t' one → Later (typedBy t) (typedBy t'))
    (new : ∀ {place t t' one}, steps place t t' one → (keys one).Nodup ∧ ∀ key ∈ keys one, typedBy t key = Option.none ∧ ∃ type, typedBy t' key = some type) : (made.flatMap keys).Nodup ∧ ∀ key ∈ made.flatMap keys, typedBy before key = Option.none ∧ ∃ type, typedBy types key = some type := by
  induction h with
  | none => simp
  | @next one made types1 types2 types chain step grown ih =>
    have first : Later (typedBy before) (typedBy types1) := (chain.each grows).1
    obtain ⟨own, own_new⟩ := new step
    rw [List.flatMap_append, List.nodup_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    refine ⟨⟨ih.1, own, fun a among b inside same => ?_⟩, fun key among => ?_⟩
    · obtain ⟨-, _, known⟩ := ih.2 a among
      rw [same, (own_new b inside).1] at known; cases known
    · rcases among with among | inside
      · obtain ⟨unknown, _, known⟩ := ih.2 key among
        exact ⟨unknown, _, grown (grows step known)⟩
      · obtain ⟨unknown, _, known⟩ := own_new key inside
        refine ⟨?_, _, grown known⟩
        cases was : typedBy before key with
        | none => rfl
        | some type => rw [first was] at unknown; cases unknown
/-- The variables that stand for the containers of a block, and for their cases, are each one's own. -/
theorem StandIn.apart {asked : List Term} {added : List WrittenType} {nested : List Term} {news : List Int} {adds : List StandIn} {before types1 types2 types3 : List Term} (count : adds.length = news.length)
    (first : Chained before (Supposes asked) news types1) (later : Later (typedBy types1) (typedBy types2)) (chain : Chained types2 (StoodIn news nested added) adds types3) : ((adds.flatMap (·.containers)).map (·.1)).Nodup := by
  obtain ⟨nodup, known⟩ := Supposes.known first
  obtain ⟨cases_apart, cases_new⟩ := chain.all_apart (keys := (·.cases)) StoodIn.grows fun ⟨_, _, type, _, _, chain⟩ => by
    obtain ⟨nodup, known⟩ := Supposes.known chain
    exact ⟨nodup, fun key among => let ⟨place, at_⟩ := List.getElem?_of_mem among; let ⟨new, type, _, is⟩ := known place key at_; ⟨new, type, is⟩⟩
  have keys_are : adds.map (·.key) = news := List.ext_getElem (by simpa using count) fun place low low' => by
    simp only [List.length_map] at low
    obtain ⟨_, _, _, ⟨is, _⟩, _⟩ := (chain.each StoodIn.grows).2 place _ (List.getElem?_eq_getElem low)
    rw [List.getElem?_eq_getElem low'] at is
    simpa using (Option.some.inj is).symm
  have keys_known : ∀ key ∈ adds.map (·.key), ∃ type, typedBy types2 key = some type := fun key among => by
    rw [keys_are] at among
    obtain ⟨place, at_⟩ := List.getElem?_of_mem among
    obtain ⟨-, type, -, is⟩ := known place key at_
    exact ⟨type, later is⟩
  rw [← keys_are] at nodup
  have differ : ∀ key ∈ adds.map (·.key), key ∉ adds.flatMap (·.cases) := fun key among inside => by
    obtain ⟨_, is⟩ := keys_known key among
    rw [(cases_new key inside).1] at is; cases is
  clear chain keys_known cases_new keys_are known first count
  have listed (one : StandIn) : one.containers.map (·.1) = one.key :: one.cases := by
    simp only [StandIn.containers, List.map_cons, List.cons.injEq, true_and]
    refine List.ext_getElem? fun at_ => ?_
    simp only [List.getElem?_map, List.getElem?_mapIdx]
    cases one.cases[at_]? <;> rfl
  rw [List.map_flatMap]
  simp only [listed]
  induction adds with
  | nil => simp
  | cons one rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.flatMap_cons, List.nodup_append, List.mem_cons, List.mem_append] at nodup cases_apart differ
    simp only [List.flatMap_cons, List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_flatMap, List.mem_cons]
    refine ⟨?_, cases_apart.1, ih nodup.2 cases_apart.2.1 fun key among inside => differ key (.inr among) (.inr inside), ?_⟩
    · rintro (inside | ⟨other, among, same | inside⟩)
      · exact differ _ (.inl rfl) (.inl inside)
      · exact nodup.1 (same ▸ List.mem_map_of_mem among)
      · exact differ _ (.inl rfl) (.inr (List.mem_flatMap.mpr ⟨other, among, inside⟩))
    · rintro key inside _ ⟨other, among, same | inside'⟩ rfl
      · exact differ key (.inr (same ▸ List.mem_map_of_mem among)) (.inl inside)
      · exact cases_apart.2.2 key inside key (List.mem_flatMap.mpr ⟨other, among, inside'⟩) rfl
rests_on StandIn.apart
end Language.Kernel
