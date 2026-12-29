/- A function by its place among those of the same signature that one function speaks of. -/
import keys
namespace Language.Forms
open Lean Elab Term in
/-- `key_at% 2 "λ (…) -> …" ∈ "caller"`: the second function of this signature that the caller calls or holds, in the order they are written. -/
elab "key_at% " place:num signature:str " ∈ " caller:str : term => do
  let exported ← exportedProgram
  let titles ← exportedTitles
  let some function := (functionKey titles exported caller.getString).bind exported.function | throwError "no one function {caller}"
  let some key := ((callees function.body).eraseDups.filter (titled titles · == signature.getString))[place.getNat - 1]? | throwError "no such function {signature}"
  return mkStrLit key
end Language.Forms
