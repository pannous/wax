exec(open("../edit5.py").read().split('edit("calls"')[0])
edit("starting",[("  | trans step _ ih =>\n    intro modest\n    have kept := fun refused => not_refused refused modest","  | @trans now next _ step _ ih =>\n    intro modest\n    have kept : ¬ Amid Refusal now next := fun refused => not_refused refused modest")])
edit("shaping",[("open _root_.Wasm Language.Words\n","open _root_.Wasm Language.Words\nvariable [Hosted]\nset_option linter.unusedSectionVars false\n")])
