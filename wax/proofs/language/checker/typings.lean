/- The functions that make the statements about counts, ints, truth and equality, typed by the rules or by their doors. -/
import derived
import environment_doors
import checker_doors
import fixed_door
namespace Language.Kernel
open Language.Forms Language.Forms.Typing Language.Derived
set_option maxRecDepth 100000
set_option maxHeartbeats 0

signed_functions
theorem given_signed : Signed given_key ⟨[], [.text, tTerm], .plain .truth⟩ := by constructor
theorem kept_beside : ∀ key of, (key, of) ∈ kept_types → ∀ other ∈ ground_keys, other ≠ key := by
  have all : (kept_types.map (·.1)).all (fun key => ground_keys.all (· != key)) = true := by decide +kernel
  intro key of among other is
  have := List.all_eq_true.mp (List.all_eq_true.mp all key (List.mem_map_of_mem among)) other is
  simpa using this
/-- What these functions stand on: the environment and the world it tells of. -/
abbrev environment_ground : Ground (lexicon Signed kept_types) Setting := ground Signed kept_types given_signed kept_beside
noncomputable abbrev environment_lexicon : Lexicon := lexicon Signed kept_types
theorem shortcut_door : Door environment_ground (key% "shortcut_fixed (Building, Shortcut, text, list<text>) -> ø") [tBuilding, .atom "FixedShortcut", .text, .list .text] (.plain .any) := shortcut_fixed_door (given_signed := given_signed) (apart := kept_beside) (by constructor)
typed_functions environment_ground doors bound_door free_door universe_door apply_door lambda_door pi_door let_in_door projection_door constant_door bound_from_door prop_door type_level_door first_door second_door cases_door refused_door
  named_id_door declared_door inductive_door shortcut_door checker_door entered_door arguments_door bound_function_door
theorem kept_once : (kept_types.map (·.1)).Nodup := by decide +kernel
/-- Each of these functions keeps the promise of what it takes and gives. -/
theorem environment_typed : Typing.Typed environment_ground exported := ⟨by rfl, kept_once, signed_typed⟩
rests_on environment_typed
typed_stretches environment_lexicon count_lines int_lines logic_lines
rests_on int_lines_typed2
end Language.Kernel
