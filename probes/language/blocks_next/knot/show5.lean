import keys
import terms_forms
open Language.Forms
#eval show IO Unit from do
  for f in exported.functions do
    let k := withoutPlaces f.key
    if ["+ (list<text>, list<text>)","copy (list<text>)","extend (list<Bridge>"].any (·.isPrefixOf k) then IO.println (withoutPlaces (toString (repr f)))
