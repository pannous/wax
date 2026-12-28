#!/usr/bin/env python3
from pathlib import Path
SOURCE = Path("wasm/equality.lean")
text = SOURCE.read_text()
a = text.index("def comparing"); b = text.index("theorem same_text")
text = text[:a] + '''def comparing : Form := match exported.function equalTexts with
  | some f => match f.body with
    | .block (_ :: rest) => .block rest
    | _ => .nothing
  | none => .nothing

''' + text[b:]
SOURCE.write_text(text)
