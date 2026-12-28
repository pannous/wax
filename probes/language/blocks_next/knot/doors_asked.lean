import derived_trial
open Lean in
#eval show Elab.Command.CommandElabM Unit from do
  let table ← Elab.Command.liftTermElabM Language.Derived.table
  for key in table.doors do IO.println key
  for key in table.kept do IO.println s!"kept {key.1}"
open Lean in
#eval show Elab.Command.CommandElabM Unit from do
  let table ← Elab.Command.liftTermElabM Language.Derived.table
  for one in table.typed do
    let some f := Language.Forms.exported.function one.key | pure ()
    for c in Language.Forms.callees f.body do if (c.splitOn " extend (list").length > 1 || (c.splitOn "placed_all").length > 1 then IO.println s!"{one.key} CALLS {c}"
