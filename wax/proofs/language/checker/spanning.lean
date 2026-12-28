/- How many binders a type begins with as it is written, and that its variables and what is given for them change none of that. -/
import making_ready
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
variable {world : World} {hypotheses : Hypotheses} {types types' : List Term} {term rest : Term} {entered : List (Int × Term)} {values : List Term}

theorem spans_none (h : ∀ domain body, term ≠ .pi domain body) : term.spans = 0 := by cases term <;> first | rfl | exact absurd rfl (h _ _)
/-- What was gone into as far as asked, or as far as there was a binder, was gone into as far as asked when there are as many. -/
theorem Opens.full {count : Nat} (h : Opens hypotheses term entered rest) (most : entered.length ≤ count) (stops : entered.length < count → ∀ domain body, rest ≠ .pi domain body) (enough : count ≤ term.spans) : entered.length = count := by
  rcases Nat.lt_or_ge entered.length count with low | high
  · have := h.spans; have := spans_none (stops low); omega
  · omega
theorem variables_flat : ∀ value ∈ variables_of entered, value.spans = 0 := by intro value among; obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; rfl
theorem Making.within_spans {m : Making} : (m.within term).spans = term.spans - m.parameters.length := (spans_placed variables_flat).trans spans_under
/-- Every header has the block's parameters and its indices, every case those and its fields. -/
structure Spans (block : WrittenBlock) (indices : List Nat) (found : List (List CaseFound)) : Prop where
  headers : ∀ (place : Nat) type, block.types[place]? = some type → ∃ count, indices[place]? = some count ∧ block.parameters + count ≤ type.type.spans
  cases : ∀ (place : Nat) type, block.types[place]? = some type → ∃ founds, found[place]? = some founds ∧ founds.length = type.cases.length ∧ ∀ (at_ : Nat) case facts, type.cases[at_]? = some case → founds[at_]? = some facts → block.parameters + facts.fields ≤ case.spans - block.types.length
theorem LicensedBlock.spans {block : WrittenBlock} {frame : Frame} {found : List (List CaseFound)} {taken : Taken} (h : LicensedBlock world block frame found taken) : Spans block frame.indices found := by
  obtain ⟨hypotheses, entered, first, rest, -, -, -, -, -, parameters, long, -, each⟩ := h.right
  have count : frame.parameters.length = block.parameters := by rw [parameters, List.length_map, long]
  refine ⟨fun place type is => ?_, fun place type is => ?_⟩
  · obtain ⟨⟨indices, indices_is, header⟩, -⟩ := each place type is
    exact ⟨indices, indices_is, by have := header.counts.1; omega⟩
  · obtain ⟨-, founds, founds_is, long', all⟩ := each place type is
    refine ⟨founds, founds_is, long', fun at_ case facts case_is facts_is => ?_⟩
    have counts := (all at_ case facts case_is facts_is).counts.1
    have flat : (block.given case (frame.types.map .free)).spans = case.spans - block.types.length := (spans_placed (by intro value among; obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; rfl)).trans spans_under
    omega
rests_on LicensedBlock.spans
rests_on Opens.full
end Language.Kernel
