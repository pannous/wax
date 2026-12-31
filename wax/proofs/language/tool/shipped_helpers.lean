/- The helpers of the loaded `wax verify`: of each it holds two, the library's and the tool's own, and each does what it is for. The host's functions stand where it names them. -/
import shipped_code
import tool_sight
import tool_begun
import serving
namespace Language.Wasm
open _root_.Wasm Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
variable (given : Nat → funcinst)
/-- The host gives the tool the functions it names, each where the tool looks for it. -/
structure ToolServed (given : Nat → funcinst) : Prop where
  host : ∀ address, (given address).CODE = .host ()
  names : ∀ name x, (name, x) ∈ shipped.program.places.outward ++ shipped.runtime.places.outward → Hosted.function x.toNat = some name
theorem tool_outward {given : Nat → funcinst} (served : ToolServed given) {places : Places} (some_ : ∀ one ∈ places.outward, one ∈ shipped.program.places.outward ++ shipped.runtime.places.outward)
    (low : places.outward.all (fun one => decide (one.2.toNat < HOSTED)) = true) : Layout.Outward (tool_store given).FUNCS (tool_home given) places := by
  intro name x known
  have low : x.toNat < HOSTED := of_decide_eq_true (List.all_eq_true.mp low _ known)
  refine ⟨x.toNat, moved (tool_ways given) (given x.toNat), ?_, served.names name x (some_ _ known), ?_, ?_⟩
  · rw [functions_row, List.getElem?_toArray]
    exact List.getElem?_range (by simp only [functions_shown]; omega)
  · have one : (library_host given).FUNCS[x.toNat]? = some (given x.toNat) := by
      refine (List.getElem?_toArray ..).trans ?_
      rw [List.getElem?_map, List.getElem?_range low]; rfl
    have two : (library_left given).1.FUNCS[x.toNat]? = some (given x.toNat) := host_left (s := library_host given) one
    have three : (tool_left given).1.FUNCS[x.toNat]? = some (given x.toNat) := (Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp two).1).trans two
    simp only [tool_store, movedStore, Array.getElem?_map, three, Option.map_some]
  · simp only [moved, served.host]

/-! ### Its two of each -/

theorem tool_installed : Installation (tool_store given) (tool_home given) (tool_module given) HOSTED := tool_stored given ▸ tool_joins given
theorem tool_thrown : thrown_type (tool_module given) = library_numbers.type (thrown_type library.whole) := by computed
theorem tool_threw : (tag_z (tool_store given, ⟨#[], tool_home given⟩) 0).bind (as_deftype ·.TYPE) = (tool_home given).TYPES[(thrown_type (tool_module given)).toNat]? := by rw [tool_thrown]; exact tool_tag given
theorem shipped_raiser : ∀ place ∈ shipped.program.places.raise, Raiser (tool_module given) HOSTED place := each_of_two (none_ := 0) (by rfl)
  ⟨⟨by computed, by computed, by computed, by computed⟩, by computed⟩ ⟨⟨by computed, by computed, by computed, by computed⟩, by computed⟩
theorem shipped_runtime_raiser : ∀ place ∈ shipped.runtime.places.raise, Raiser (tool_module given) HOSTED place := by
  have same : shipped.runtime.places.raise = shipped.program.places.raise := by rfl
  rw [same]; exact shipped_raiser given
/-- The tool's own first copy of the others hands on to the library's. -/
theorem shipped_joiner : ∀ place ∈ shipped.program.places.join, Helping (tool_module given) HOSTED 2 (Joiner (tool_module given) HOSTED shipped.program.places) place := each_of_two (none_ := 0) (by rfl)
  (.hands ⟨by computed, by computed, by computed, by computed⟩ ⟨⟨by computed, by computed, by computed, by computed⟩, ⟨by computed, by computed, by computed, by computed⟩⟩) (.itself ⟨⟨by computed, by computed, by computed, by computed⟩, ⟨by computed, by computed, by computed, by computed⟩⟩)
theorem shipped_runtime_joiner : ∀ place ∈ shipped.runtime.places.join, Helping (tool_module given) HOSTED 2 (Joiner (tool_module given) HOSTED shipped.runtime.places) place := each_of_one (none_ := 0) (by rfl)
  (.itself ⟨⟨by computed, by computed, by computed, by computed⟩, ⟨by computed, by computed, by computed, by computed⟩⟩)
theorem shipped_comparer : ∀ place ∈ shipped.program.places.equal, Helping (tool_module given) HOSTED 2 (Comparer (tool_module given) HOSTED · (moduleOf exported shipped.runtime.places shipped.runtime.entries)) place := each_of_two (none_ := 0) (by rfl)
  (.hands ⟨by computed, by computed, by computed, by computed⟩ ⟨by computed, by computed, by computed, by computed⟩) (.itself ⟨by computed, by computed, by computed, by computed⟩)
theorem shipped_last_speller : Speller (tool_module given) HOSTED shipped.program.places (shipped.program.places.tells.getLastD 0) := {
  spelled := by rfl
  joined := by computed
  negative := by computed
  numerals := by rfl
  last := ⟨by computed, by computed, by computed, by computed⟩
  remainder := ⟨by computed, by computed, by computed, by computed⟩
  tenth := ⟨by computed, by computed, by computed, by computed⟩
  quotient := ⟨by computed, by computed, by computed, by computed⟩
  opposes := ⟨by computed, by computed, by computed, by computed⟩
  writes := ⟨by computed, by computed, by computed, by computed⟩
  tells := ⟨by computed, by computed, by computed, by computed⟩ }
theorem shipped_hands_on : shipped.program.places.tells.getLastD 0 = called_first (body_of (tool_module given) HOSTED (shipped.program.places.tells.headD 0)) := by computed
theorem shipped_speller : ∀ place ∈ shipped.program.places.tells, Helping (tool_module given) HOSTED 1 (Speller (tool_module given) HOSTED shipped.program.places) place := each_of_two (none_ := 0) (by rfl)
  (.hands ⟨by computed, by computed, by computed, by computed⟩ (shipped_hands_on given ▸ shipped_last_speller given)) (.itself (shipped_last_speller given))
theorem shipped_shapes : shapes_written (written_types joining_types.types) shipped.program.places = true := shapes_from (by computed)
theorem shipped_runtime_shapes : shapes_written (written_types joining_types.types) shipped.runtime.places = true := shapes_from (by computed)
theorem shipped_told (served : ToolServed given) : HalfTold (tool_store given) (tool_home given) (tool_module given) HOSTED shipped.program.places where
  shapes := shipped_shapes
  outward := tool_outward served (fun _ is => List.mem_append_left _ is) (by computed)
  raising _ is := (shipped_raiser given _ is).raising (tool_installed given) (tool_threw given)
  catching := catching_from (tool_installed given) (by computed)
  refusing := Layout.refusing_from (by computed)
  spelled := by rfl
  joining := shipped_joiner given
  telling := shipped_speller given
theorem shipped_runtime_told (served : ToolServed given) : HalfTold (tool_store given) (tool_home given) (tool_module given) HOSTED shipped.runtime.places where
  shapes := shipped_runtime_shapes
  outward := tool_outward served (fun _ is => List.mem_append_right _ is) (by computed)
  raising _ is := (shipped_runtime_raiser given _ is).raising (tool_installed given) (tool_threw given)
  catching := catching_from (tool_installed given) (by computed)
  refusing := Layout.refusing_from (by computed)
  spelled := by rfl
  joining := shipped_runtime_joiner given
  telling _ is := by cases is
rests_on shipped_told
rests_on shipped_runtime_told
rests_on shipped_comparer
end Language.Wasm
