import infer
open Language.Infer Language.Forms Language.Forms.Typing
partial def keeps : Form → List String
  | .kept k v => k :: keeps v
  | .block xs | .prim _ xs | .case _ xs | .record _ _ xs | .listed xs | .call _ xs => xs.flatMap keeps
  | .set _ a | .give a | .get a _ | .share _ a => keeps a
  | .choose a b c => keeps a ++ keeps b ++ keeps c
  | .loop a b | .count _ a b | .put a _ b | .tried a _ b => keeps a ++ keeps b
  | .fits a _ xs => keeps a ++ xs.flatMap keeps
  | .apply a xs => keeps a ++ xs.flatMap keeps
  | _ => []
#eval show IO Unit from do
  let fs := found
  let bodies := fs.filterMap fun f => exported.function f.key
  for k in (bodies.flatMap fun b => callees b.body).eraseDups do if isDoor k then IO.println ("DOOR " ++ k)
  for k in (bodies.flatMap fun b => callees b.body).eraseDups do if addsTo k then IO.println ("ADDS " ++ k)
  for k in (bodies.flatMap fun b => keeps b.body).eraseDups do IO.println ("KEPT " ++ k)
