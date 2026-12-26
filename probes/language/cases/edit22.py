exec(open("../edit5.py").read().split('edit("calls"')[0])
edit("calls",[("/-- `small`: an int whose size needs at most this many bits; `never`:","/-- `small`: an int whose size needs at most this many bits; `narrow`: an int's lower 32 bits, as the memory and the host take them; `never`:"),
("| int | small (bits : Nat) | truth","| int | small (bits : Nat) | narrow | truth")])
edit("standing",[("  | truth : Stands heap s .truth","  /-- the lower half of a word an int stands as -/\n  | narrow : Worded heap.holds s word value → Stands heap s .narrow value [number (.I32 word.toUInt32)]\n  | truth : Stands heap s .truth"),
("  | text is => exact .text (later","  | narrow is => exact .narrow (is.later later.2.1)\n  | text is => exact .text (later"),
("theorem Stands.later (h","""theorem Worded.later (h : Worded holds s word value) (later : ∀ word n, holds s word n → holds s' word n) : Worded holds s' word value := by
  unfold Worded at *; split at h <;> first | exact later _ _ h | exact h
theorem Stands.later (h""")])
edit("patterns",[("  /-- The function that raises a text. -/\n","  /-- The host's functions, by their names. -/\n  outward : List (String × funcidx)\n  /-- The function that raises a text. -/\n"),
("table.REFS[(heap.base + UInt32.ofNat place).toNat]? = some (.REF_FUNC_ADDR address)\n","""table.REFS[(heap.base + UInt32.ofNat place).toNat]? = some (.REF_FUNC_ADDR address)
  memory : m.MEMS[0]? = some heap.memory
  outward : ∀ name x, places.outward.lookup name = some x → ∃ address callee, m.FUNCS[x.toNat]? = some address ∧ Hosted.function address = some name ∧ functions[address]? = some callee ∧ callee.CODE = .host ()
""")])
edit("compiled",[("import patterns\n","import patterns\nimport crossing\n"),
("  /-- an operation a function of the module does -/","""  /-- an int's lower half, as the memory and the host take it -/
  | narrowed : Compiled m size gives false labels slots [form] [.int] code after → Compiled m size gives last labels slots [form] [.narrow] (code ++ [narrow]) after
  | crossed : Compiled m size gives false labels slots forms (List.replicate forms.length .narrow) code after → m.crossing operation forms.length = some (type, more) →
      Compiled m size gives last labels slots [.prim operation forms] [type] (code ++ more) after
  /-- an operation a function of the module does -/""")])
