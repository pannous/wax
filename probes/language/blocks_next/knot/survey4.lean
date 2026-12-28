import keys
import terms_forms
namespace Language.Survey4
open Language.Forms
def start (k : String) : Option String := functionKey exported k
def doors : List String := ["declared (Environment, Declaration, bool)", "inductive_declared (", "quotients_declared (", "refused (", "constant_of (", "apply (", "apply_all (", "pi (", "lambda (", "constant (", "free (", "bound (", "universe (", "pis (", "lambdas (", "checker (", "entered (", "abstracted (", "arguments (", "head (", "at_levels (", "hypothesis (", "numeral (", "large (", "place (", "named_id (", "PROP ()", "TYPE_LEVEL ()"]
partial def close (seen : List String) : List String → List String
  | [] => seen
  | k :: more => if seen.contains k || doors.any (fun d => d.isPrefixOf (withoutPlaces k)) then close seen more else
     close (seen ++ [k]) ((match exported.function k with | some f => (callees f.body).eraseDups | none => []) ++ more)
partial def kinds : Form → List String
  | .number _ | .truth _ | .text _ | .nothing | .name _ => []
  | .block xs => xs.flatMap kinds
  | .set _ f => kinds f
  | .call f xs => (if doors.any (·.isPrefixOf (withoutPlaces f)) then ["DOOR " ++ withoutPlaces f] else []) ++ xs.flatMap kinds
  | .choose a b c => kinds a ++ kinds b ++ kinds c
  | .loop a b => "loop" :: kinds a ++ kinds b
  | .count _ a b => "count" :: kinds a ++ kinds b
  | .give a => "give" :: kinds a
  | .leave => ["leave"] | .again => ["again"]
  | .prim o xs => ("prim " ++ o) :: xs.flatMap kinds
  | .case w xs => ("case " ++ w) :: xs.flatMap kinds
  | .fits a _ xs => "fits" :: kinds a ++ xs.flatMap kinds
  | .record w _ xs => ("record " ++ w) :: xs.flatMap kinds
  | .get a f => ("get " ++ f) :: kinds a
  | .put a f b => ("PUT " ++ f) :: kinds a ++ kinds b
  | .listed xs => "listed" :: xs.flatMap kinds
  | .function _ _ => ["function"]
  | .apply a xs => "apply" :: kinds a ++ xs.flatMap kinds
  | .shared k => ["shared " ++ k] | .share k a => ("SHARE " ++ k) :: kinds a | .kept k a => ("kept " ++ k) :: kinds a
  | .tried a _ b => "tried" :: kinds a ++ kinds b
  | .other w => ["OTHER " ++ w]
def all : List String := close [] (exported.functions.map (·.key) |>.filter fun k => ["equality_declared (Environment)", "logic_declared (Environment)", "count_declared (Environment)", "int_declared (Environment)"].any (·.isPrefixOf (withoutPlaces k)))
partial def patternWords : Pattern → List String
  | .case w ps => s!"pattern {w}/{ps.length}" :: ps.flatMap patternWords
  | _ => []
partial def patterns : Form → List String
  | .block xs | .call _ xs | .prim _ xs | .case _ xs | .record _ _ xs | .listed xs => xs.flatMap patterns
  | .set _ a | .give a | .get a _ | .share _ a | .kept _ a => patterns a
  | .choose a b c => patterns a ++ patterns b ++ patterns c
  | .loop a b | .count _ a b | .put a _ b | .tried a _ b => patterns a ++ patterns b
  | .fits a ps xs => ps.flatMap patternWords ++ patterns a ++ xs.flatMap patterns
  | .apply a xs => patterns a ++ xs.flatMap patterns
  | _ => []
#eval all.length
#eval IO.println (String.intercalate "\n" (all.map withoutPlaces))
#eval IO.println (String.intercalate "\n" ((all.flatMap fun k => ((exported.function k).map fun f => kinds f.body ++ patterns f.body).getD []).eraseDups))
end Language.Survey4
