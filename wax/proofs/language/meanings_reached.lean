/- Which functions come to an operation the forms give no meaning to: of a run that does, a theorem about finished runs says nothing.
   What a refusal says is left out: a call that refuses gives no value anyway.
   The tests read this file against each program's own forms (`meanings_asked`). -/
import terms_forms
import keys
namespace Language.Forms

/-- These only refuse, with a text made for it. -/
def refusals : List String := exported_titles.filterMap fun (key, title) => if ["refused (text, text)", "raise (text)"].any fun start => ((title.drop (key.length + 1)).toString).startsWith start then some key else none
/-- The functions that do so themselves, then those that call one, and so on. -/
partial def reaching (calls : List (String × List String)) (found : List String) : List String :=
  let more := calls.filterMap fun (key, called) => if !found.contains key && called.any found.contains then some key else none
  if more.isEmpty then found else reaching calls (found ++ more)
def without_meaning : List String :=
  let inside := exported.functions.map fun function => (function.key, function.body.inside refusals)
  let own := inside.filter fun (_, forms) => forms.any fun | .prim operation _ => unmeant.contains operation || naming.contains operation | .other _ => true | _ => false
  reaching (inside.map fun (key, forms) => (key, called_in forms)) (own.map (·.1))
/-- Their names in the source. -/
def says : String := "\n".intercalate ((without_meaning.map (titled exported_titles)).eraseDups.mergeSort)
#eval IO.println says
end Language.Forms
