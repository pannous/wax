exec(open('../fix4.py').read().split("edit('standing.lean'")[0])
edit('checks.lean',[
("(serves : heap.Serves m places) : Carries program functions m heap (moduleOf program places entries) where\n","(serves : heap.Serves m places) : Carries program.within functions m heap (moduleOf program places entries) where\n  machine := rfl\n"),
("  operator _ _ known := operatorOf_is known\n  constant _ _ known := constantOf_is known\n","  operator _ _ known := operatorOf_is (program := program) known\n  constant _ _ known := constantOf_is (program := program.within) known\n"),
])
