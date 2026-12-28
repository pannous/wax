import followed
import infer
namespace Language.Kernel
open Language
open Language.Forms
def walked : List String := exported.functions.map (·.key) |>.filter fun k => ["count_declared (Environment)", "int_declared (Environment)", "shortcut_fixed (", "building (Env", "block_let_in", "level_same", "equality_checked (", "ints_defined (","integers_made","splits_", "defined_over (", "theorem (Building", "measure_laws", "named (Buil", "constant_of ("].any (·.isPrefixOf (withoutPlaces k))
#eval walked.map withoutPlaces
partial def applies : Form → Bool
  | .apply _ _ => true
  | .block xs | .prim _ xs | .case _ xs | .record _ _ xs | .listed xs | .call _ xs => xs.any applies
  | .set _ a | .give a | .get a _ | .share _ a | .kept _ a => applies a
  | .choose a b c => applies a || applies b || applies c
  | .loop a b | .count _ a b | .put a _ b | .tried a _ b => applies a || applies b
  | .fits a _ xs => applies a || xs.any applies
  | _ => false
#eval (exported.functions.filter fun f => applies f.body && !endless.contains f.key).map (withoutPlaces ·.key)
#eval walked.map fun k => (withoutPlaces k, ((exported.function k).map fun f => ((callees f.body).eraseDups.filter fun c => !endless.contains c).map withoutPlaces))
end Language.Kernel
