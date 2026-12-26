#!/usr/bin/env python3
from pathlib import Path
import re
names="accounts arrays beginning calls closures compiled factorial halves helpers patterns records rows runtime slices sound spans standing starting straight terms texts types loaded equating layout terms_loaded".split()
for n in names:
    p=Path(n+".lean"); t=p.read_text()
    if "variable [Hosted]" in t: continue
    t=re.sub(r"^(open _root_\.Wasm[^\n]*\n)",r"\1variable [Hosted]\nset_option linter.unusedSectionVars false\n",t,count=1,flags=re.M)
    p.write_text(t)
p=Path("straight.lean"); t=p.read_text()
t=t.replace("/-- A function called with these arguments: its body","""/-- A call of the host's is one of a function that no module wrote. -/
theorem host_called (call : HostCall (z, held ++ [.CALL_REF type]) next) :
    ∃ before address callee, held = before ++ [.REF_FUNC_ADDR address] ∧ z.1.FUNCS[address]? = some callee ∧ callee.CODE = .host () := by
  generalize same : held ++ [instr.CALL_REF type] = instructions at call
  cases call with
  | write host => obtain ⟨_, callee, found, code⟩ := host; exact ⟨[_, _, _, _], _, callee, (List.append_inj' (same.trans (List.append_assoc [_, _, _, _] [_] [_]).symm) rfl).1, found, code⟩
  | exit host => obtain ⟨_, callee, found, code⟩ := host; exact ⟨[_], _, callee, (List.append_inj' (same.trans (List.append_assoc [_] [_] [_]).symm) rfl).1, found, code⟩

/-- A function called with these arguments: its body""")
t=t.replace("""  obtain ⟨under', held, between, given, shape, ⟨rfl, none | ⟨values, address'""","""  obtain ⟨under', held, between, given, shape, call | ⟨rfl, none | ⟨values, address'""")
t=t.replace("""  · obtain ⟨rfl, rfl⟩ := none
    cases (List.append_inj' shape rfl).2
""","""  · obtain ⟨before, _, _, rfl, found, code⟩ := host_called call
    rw [← List.append_assoc] at shape
    cases (List.append_inj' shape rfl).2
    cases callee_known.symm.trans found
    cases code_known.symm.trans code
  · obtain ⟨rfl, rfl⟩ := none
    cases (List.append_inj' shape rfl).2
""",1)
p.write_text(t)
