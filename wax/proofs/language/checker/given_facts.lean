/- What the record of a block's facts says once the block is declared is what the making of its recursors is given. -/
import making_all
import declared_block
import block_ready
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
variable {world : World} {types : List Term} {written : WrittenBlock} {names : List String} {ids : List Int} {nesting : Nesting} {made plain : List WrittenType} {frame : Frame} {found : List (List CaseFound)} {taken : Taken}

theorem Inducts.given {objects : List Object} {levels k cases_ value : Value} (h : Inducts objects levels k written (written.constants names ids) nesting made plain frame found taken cases_ value) (blocks : Blocks objects (written.block names ids frame.indices found taken.plain) value) (constants_ : AllHeld objects (written.constants names ids) k) :
    ∃ f, value = .object f ∧ FactsGiven objects (written.block names ids frame.indices found taken.plain) (names.map .parameter) names (nesting.closing written.parameters (made ++ plain)) (nesting.nested (written.constants names ids)) frame.indices taken.anywhere found f ∧
      ∃ facts, objects[f]? = some (.record "InductiveFacts" facts) ∧ facts.lookup "k" = some (.truth taken.k) := by
  obtain ⟨f, fields, D, l, T, _, _, _, _, rfl, there, block_is, D_there, named, familied, -⟩ := id blocks
  obtain ⟨_, _, a, c, d, i, g, h, ⟨⟩, there', said, others, rfl, -, -, writes, -, nested, indices, counted, recursive⟩ := h
  cases there.symm.trans there'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at said
  obtain ⟨-, types_is, plain_is, nested_is, -, indices_is, fields_is, recursive_is, any_is, -, k_is, -⟩ := said
  refine ⟨f, rfl, ⟨blocks, fields, D, l, T, k, c, d, i, g, h, there, block_is, types_is, plain_is, nested_is, indices_is, any_is, fields_is, recursive_is, D_there, named, familied, ?_, writes.seen hide_sees, nested.seen hide_sees, ?_, ?_, ?_⟩, fields, there, k_is⟩
  · refine Eq.mp (congrArg (AllHeld objects · k) (List.ext_getElem? fun place => ?_)) constants_
    simp only [WrittenBlock.constants, WrittenBlock.block, List.getElem?_map, List.getElem?_mapIdx]
    by_cases low : place < written.types.length
    · simp [low]; rfl
    · simp [low]
  · obtain ⟨list, rfl, at_⟩ := indices; exact ⟨list, rfl, hide_sees at_ (by nofun)⟩
  · exact counted.seen hide_sees fun _ _ is => is.seen hide_sees
  · exact recursive.seen hide_sees fun _ _ is => is.seen hide_sees fun _ _ is => is.seen hide_sees
rests_on Inducts.given
end Language.Kernel
