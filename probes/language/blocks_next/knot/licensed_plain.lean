/- What the checks of a plain block come to: the block, its cases closed over its types, is let in by the kernel's rules. -/
import headed_block
import regiven
import retyped
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World} {types types' : List Term} {block : WrittenBlock} {nesting : Nesting} {made plain : List WrittenType}

theorem Unwound.later {before : Hypotheses} {nesting nesting' : Nesting} {other : Site} {objects after : List Object} (h : Unwound world before nesting nesting' block made plain types) (since : Since world types other objects types' after) : Unwound world before nesting nesting' block made plain types' where
  grows := h.grows
  long := h.long
  restated := fun place type type' at_ at_' => (familyKind world).later (h.restated place type type' at_ at_') .here since.extends
  fits := fun type among => (h.fits type among).imp since.solid fun fits case among => since.solid (fits case among)
  stood := h.stood.later since
/-- The variable of each type of the plain block has that type's header for its type. -/
theorem Unwound.headers {before : Hypotheses} {nesting nesting' : Nesting} (h : Unwound world before nesting nesting' block made plain types) {place : Nat} {key : Int} {type : WrittenType} (key_at : nesting'.keys[place]? = some key) (type_at : (made ++ plain)[place]? = some type) : typedBy types key = some type.type := by
  have long : nesting'.types.length = made.length := h.stood.long.trans h.long.symm
  unfold Nesting.keys at key_at
  rcases Nat.lt_or_ge place made.length with low | high
  · rw [List.getElem?_append_left (by omega)] at key_at
    rw [List.getElem?_append_left low] at type_at
    obtain ⟨old, old_at, known⟩ := h.stood.headers place key key_at
    rw [(h.restated place old type old_at type_at).1]; exact known
  · rw [List.getElem?_append_right (by omega), long, List.getElem?_map, Option.map_eq_some_iff] at key_at
    rw [List.getElem?_append_right high] at type_at
    obtain ⟨one, one_at, rfl⟩ := key_at
    exact (h.stood.copies _ one type one_at type_at).1
theorem Unwound.keys_long {before : Hypotheses} {nesting nesting' : Nesting} (h : Unwound world before nesting nesting' block made plain types) : nesting'.keys.length = (made ++ plain).length := by
  simp [Nesting.keys, h.stood.long, h.long, h.stood.count]
/-- The variables of the parameters are none of the types'. -/
theorem Unwound.apart {before between : List Term} {nesting nesting' : Nesting} {header rest : Term} (h : Unwound world (typedBy between) nesting nesting' block made plain types) (known : ∀ key ∈ nesting.types, ∃ type, typedBy before key = some type)
    (alone : nesting.added = []) (entrance : Entrance world before between header nesting.parameters rest) : (nesting'.keys ++ nesting'.parameters.map (·.1)).Nodup ∧ nesting'.parameters = nesting.parameters ∧ nesting'.types = nesting.types := by
  obtain ⟨more, rfl, new⟩ := h.grows
  refine ⟨List.nodup_append.mpr ⟨h.stood.apart, entrance.apart, ?_⟩, rfl, rfl⟩
  rintro key among _ among' rfl
  obtain ⟨one, one_in, rfl⟩ := List.mem_map.mp among'
  obtain ⟨none, typed⟩ := entrance.news one one_in
  simp only [Nesting.keys, alone, List.nil_append, List.mem_append, List.mem_map] at among
  rcases among with among | ⟨other, among, same⟩
  · obtain ⟨type, is⟩ := known _ among; rw [none] at is; cases is
  · have := new other among; rw [same, typed] at this; cases this

theorem plain_licensed {before : Hypotheses} {nesting nesting' : Nesting} {first : WrittenType} {rest : Term} {indices : List Nat} {level : Level} {found : List (List CaseFound)} {taken : Taken} (h : Unwound world before nesting nesting' block made plain types)
    (first_is : block.types[0]? = some first) (opens : Opens (typedBy types) first.type nesting'.parameters rest) (count : nesting'.parameters.length = block.parameters) (apart : (nesting'.keys ++ nesting'.parameters.map (·.1)).Nodup)
    (counted : indices.length = (made ++ plain).length) (headers : ∀ (place : Nat) type, (made ++ plain)[place]? = some type → ∃ count, indices[place]? = some count ∧ (Frame.mk nesting'.keys indices (nesting'.parameters.map (·.1)) level).Header world (typedBy types) type.type count)
    (holds : BlockHolds world ⟨nesting'.keys, indices, nesting'.parameters.map (·.1), level⟩ ⟨block.parameters, made ++ plain⟩ found (typedBy types))
    (anywhere : taken.anywhere = true → (∀ given, level.value given ≠ 0) ∨ found = [[]] ∨ ∃ facts, found = [[facts]] ∧ facts.determined = true) (alone : taken.plain = true → ∃ facts, found = [[facts]] ∧ indices = [0] ∧ facts.recursive = [])
    (k : taken.k = true → ∃ facts, found = [[facts]] ∧ level.Same .zero ∧ facts.fields = 0) :
    LicensedBlock world ((WrittenBlock.mk block.parameters (made ++ plain)).turned (Term.over false ((WrittenBlock.mk block.parameters (made ++ plain)).entered nesting'.keys))) ⟨nesting'.keys, indices, nesting'.parameters.map (·.1), level⟩ found taken := by
  have long := h.keys_long
  have made_first : ∃ type, (made ++ plain)[0]? = some type ∧ type.type = first.type := by
    have low : 0 < made.length := by rw [h.long]; exact h.stood.filled
    exact ⟨made[0], by rw [List.getElem?_append_left low]; exact List.getElem?_eq_getElem low, (h.restated 0 first _ first_is (List.getElem?_eq_getElem low)).1⟩
  obtain ⟨type, type_is, same⟩ := made_first
  refine ⟨⟨typedBy types, nesting'.parameters, type.turned _, rest, by simp only [WrittenBlock.turned, List.getElem?_map, type_is]; rfl, by simpa [WrittenBlock.turned] using long, fun place key type key_at type_at => ?_, by simpa [WrittenType.turned, same] using opens, apart, rfl, count, by simpa [WrittenBlock.turned] using counted, fun place type type_at => ?_⟩, anywhere, alone, k⟩
  all_goals
    simp only [WrittenBlock.turned, List.getElem?_map, Option.map_eq_some_iff] at type_at
    obtain ⟨type, type_at, rfl⟩ := type_at
  · have known := h.headers key_at type_at; exact known
  · refine ⟨headers place type type_at, ?_⟩
    obtain ⟨cases_, cases_at⟩ : ∃ cases_, found[place]? = some cases_ := ⟨_, List.getElem?_eq_getElem (by rw [holds.1]; exact (List.getElem?_eq_some_iff.mp type_at).1)⟩
    obtain ⟨count, each⟩ := holds.2 place type cases_ type_at cases_at
    refine ⟨cases_, cases_at, by simpa [WrittenType.turned] using count, fun at_ case facts case_at facts_at => ?_⟩
    simp only [WrittenType.turned, List.getElem?_map, Option.map_eq_some_iff] at case_at
    obtain ⟨case, case_at, rfl⟩ := case_at
    have whole : case.loose = 0 := by
      have among := List.mem_of_getElem? case_at
      rcases List.mem_append.mp (List.mem_of_getElem? type_at) with in_ | in_
      · exact ((h.fits type in_).2 case among).fit.closed
      · exact ((h.stood.fits type in_).2 case among).fit.closed
    have keys_are := WrittenBlock.entered_keys (block := ⟨block.parameters, made ++ plain⟩) (keys := nesting'.keys) long
    have given_back := WrittenBlock.given_over (block := (WrittenBlock.mk block.parameters (made ++ plain)).turned (Term.over false ((WrittenBlock.mk block.parameters (made ++ plain)).entered nesting'.keys))) (entered := (WrittenBlock.mk block.parameters (made ++ plain)).entered nesting'.keys) (case := case)
      (by simp only [WrittenBlock.turned, List.length_map]; rw [← long, ← congrArg List.length keys_are, List.length_map]) whole
    rw [show (nesting'.keys.map Term.free) = ((WrittenBlock.mk block.parameters (made ++ plain)).entered nesting'.keys).map fun one => .free one.1 by rw [← keys_are, List.map_map, keys_are]; rfl]
    rw [given_back]; exact each at_ case facts case_at facts_at
rests_on plain_licensed
end Language.Kernel
