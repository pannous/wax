/- Derivations by the rules written out: functions and their types, with the variables their binders are read as; and a value of the type the quotients' former has. -/
import grounded
import fresh_variables
namespace Language.Kernel

variable {world : World}

namespace Quotients
/-- The type itself, for a quotient of it: a value of the type the quotients have. -/
def carrier : Term := .lambda (.sort u) (.lambda (.pi (.bound 0) (.pi (.bound 1) (.sort .zero))) (.bound 1))
/-- So whatever is supposed to be of that type supposes nothing. -/
theorem carrier_vouches {names : List String} (own : former.Owns names) : Licensed world .none ⟨names, former, .postulate⟩ false (some carrier) := by
  have relation : Typed world (Hypotheses.none.with 1 (.sort u)) (.pi (.free 1) (.pi (.free 1) (.sort .zero))) (.sort (.imax u (.imax u (.successor .zero)))) :=
    .function_type (key := 2) (.free rfl) (by fresh [1]) (.function_type (key := 3) (.free rfl) (by fresh [1, 2]) .sort)
  exact {
    owns := by
      have own : "u" ∈ names := own "u" (by simp [former, u, Term.parameters, Level.parameters])
      simp [former, carrier, u, Term.Owns, Term.parameters, Level.parameters, own]
    typed := ⟨_, _, .function_type (key := 1) .sort (by fresh []) (.function_type (key := 2) relation (by fresh [1]) .sort), .here _, nofun⟩
    valued := fun _ is => by
      cases is
      exact ⟨_, .function .sort (key := 1) (by fresh []) (.function relation (key := 2) (by fresh [1]) (.free (key := 1) rfl) rfl) rfl, .here _⟩
    row := nofun }
theorem carrier_bare (id : Int) : ¬ carrier.uses id := by simp [carrier, Term.uses]
end Quotients
end Language.Kernel
