exec(open("../room1.py").read().split("edit(\"wasm/forms.lean\"")[0])
edit("carried.lean", [
("  after.globals = state.globals ∧ after.output = state.output\nsection","  Shares state after ∧ after.output = state.output\nsection"),
("by rw [globals', globals]; exact zero_is, ?_⟩","(globals' _ (by decide) (by decide)).trans (globals ▸ zero_is), ?_⟩"),
("globals'.trans globals, output'","(Shares.same globals).trans globals', output'"),
("  have own : ∀ address ∈ list :: places :: buckets, address < state.objects.length ∧ ∃ items, state.objects[address]? = some (.list items) := by\n","  have own := keeping.own\nCUT"),
])
t=open("carried.lean").read()
i=t.index("CUT"); j=t.index("  have grown := keeping.grown more globals",i)
t=t[:i]+t[j:]
open("carried.lean","w").write(t)
