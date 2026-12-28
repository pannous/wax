import keys
import terms_forms
open Language.Forms
#eval exported.functions.length
#eval (exported.functions.map (·.key)).filter fun k => (k.splitOn "count_declared").length > 1 || (k.splitOn "equality_declared").length > 1
