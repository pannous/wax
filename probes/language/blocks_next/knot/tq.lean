import derived
import grounds_read
open Lean in
#eval show Elab.Command.CommandElabM Unit from do
  let table ← Elab.Command.liftTermElabM Language.Derived.table
  IO.println s!"key {Language.Kernel.given_key}"
  for one in table.typed do if (one.key.splitOn "λ (fn λ, text").length > 1 then IO.println s!"{one.key}"
