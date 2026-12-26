exec(open('../memory1.py').read().split("edit('calls.lean'")[0])
edit('forms.lean',[("/-- How a run ends of which nothing is said. -/\ndef unsaid : String := \"a count to a limit below every word\"\n",""),
("/-- What wax says of a list's place","""/-- How a run ends of which nothing is said. -/
def unsaid : String := "nothing is said of this run"
/-- The least length of a list of which it is not said what adding to it does: so many items of 4 bytes fill the 4 GB a module's objects may take. -/
def leastUnsaidLength : Nat := 2 ^ 30
/-- What wax says of a list's place"""),
("    | some items => ({ state with objects := state.objects.set address (.list (items ++ [value])) }, .value .nothing)\n","    | some items => if items.length < leastUnsaidLength then ({ state with objects := state.objects.set address (.list (items ++ [value])) }, .value .nothing) else (state, .stuck unsaid)\n")])
