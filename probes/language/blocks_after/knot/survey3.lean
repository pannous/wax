import keys
import terms_forms
open Language.Forms
def wanted : List String := ["map (list<text>, (text) -> Term) -> list<Term>","+ (list<Term>, list<Term>) -> list<Term>","copy (list<Term>)","slice (list<Term>, Range)","slice_end (list<Term>","walked (list<Term>)","# (list<Term>, int)","# (list<Term>) -> int","extend (list<Bridge>","+= (list<Bridge>","add (list<Bridge>","find (list<Bound","index_where (list<Bound","! (Literals","in_place (Literals","missing (Literals","list (Range)","shortcut_fixed","entered (","named (","function_of (","constant_name (","checker (Env","building (","theorem (B","defined_over","computed_proof","FOR_M","PROP ()","EQUAL_LEVELS","last (list<Local>","! (Integers", "truth_split (", "shortcut_statements (","bound_function (","int_split"]
#eval show IO Unit from do
  for f in exported.functions do
    let k := withoutPlaces f.key
    if wanted.any (·.isPrefixOf k) then IO.println (withoutPlaces (toString (repr f)))
