#!/usr/bin/env python3
"""Writes the generator over a ground that is assumed, to try it before the kernel's modules are made."""
from pathlib import Path
KNOT = Path(__file__).parent / "knot"
def main():
    grounds = (KNOT / "grounds.lean").read_text()
    start, end = grounds.index("abbrev tTerm"), grounds.index("/-- How a world came of another")
    words = grounds[start:end]
    derived = (KNOT / "derived.lean").read_text()
    head = "import tells\nimport typing\nimport found\nimport infer\nnamespace Language.Kernel\nopen Language.Forms Language.Forms.Typing\n" + words + '''
inductive Setting | one
def Door {signed : String → Signature → Prop} {kept : List (String × Ty)} (G : Ground (lexicon signed kept) Setting) (key : String) (given : List Ty) (gives : Typing.Kind) : Prop :=
  ∃ function, exported.function key = some function ∧ function.parameters.length = given.length ∧ ∀ depth, Typing.Answers G exported depth function ⟨[], given, gives⟩
axiom trial_door {signed : String → Signature → Prop} {kept : List (String × Ty)} (G : Ground (lexicon signed kept) Setting) (key : String) (given : List Ty) (gives : Typing.Kind) : Door G key given gives
end Language.Kernel
'''
    derived = derived.replace("import doors\n", "").replace("import found\n", "").replace("import infer\n", "")
    (KNOT / "derived_trial.lean").write_text(head + derived)
    (KNOT / "typings_trial.lean").write_text('''import derived_trial
namespace Language.Kernel
open Language.Forms Language.Forms.Typing Language.Derived
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxErrors 1000
signed_functions
axiom trial_ground : Ground (lexicon Signed kept_types) Setting
typed_functions trial_ground doors trial_door
#print axioms signed_typed
end Language.Kernel
''')
main()
