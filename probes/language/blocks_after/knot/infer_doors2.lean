import infer
open Language.Infer Language.Forms Language.Forms.Typing
partial def parts_ : Form → List String
  | .kept _ v => parts_ v
  | .case w xs => ("BUILD " ++ w) :: xs.flatMap parts_
  | .record w _ xs => ("RECORD " ++ w) :: xs.flatMap parts_
  | .block xs | .prim _ xs | .listed xs | .call _ xs => xs.flatMap parts_
  | .get a f => ("GET " ++ f) :: parts_ a
  | .set _ a | .give a | .share _ a => parts_ a
  | .choose a b c => parts_ a ++ parts_ b ++ parts_ c
  | .loop a b | .count _ a b | .put a _ b | .tried a _ b => parts_ a ++ parts_ b
  | .fits a ps xs => parts_ a ++ ps.flatMap (fun | .case w _ => ["SPLIT " ++ w] | _ => []) ++ xs.flatMap parts_
  | .apply a xs => parts_ a ++ xs.flatMap parts_
  | _ => []
#eval show IO Unit from do
  let bodies := found.filterMap fun f => exported.function f.key
  IO.println (", ".intercalate (bodies.flatMap fun b => parts_ b.body).eraseDups)
  for f in found do if (withoutPlaces f.key).startsWith "λ" then IO.println (f.key ++ " HOLDS " ++ toString (f.held.map fun (a, b) => a ++ ": " ++ Ty.show b)) 
