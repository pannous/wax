exec(open("../edit5.py").read().split('edit("calls"')[0])
edit("layout",[("""  | bare is large => exact .bare is large
  | truth => exact .truth
  | nothing => exact .nothing
  | text is => exact .text is
  | case known typed there""","""  | bare is large => exact .bare is large
  | narrow is => exact .narrow (show Worded two.holds _ _ _ by rw [← same]; exact is)
  | truth => exact .truth
  | nothing => exact .nothing
  | text is => exact .text is
  | case known typed there""")])
edit("started",[("open _root_.Wasm Language.Words\n","open _root_.Wasm Language.Words\nvariable [Hosted]\nset_option linter.unusedSectionVars false\n")])
