from pathlib import Path
K=Path(__file__).parent/"knot"
def edit(f,*pairs):
    t=(K/f).read_text()
    for a,b,n in pairs:
        assert t.count(a)==n,(f,a[:70],t.count(a)); t=t.replace(a,b)
    (K/f).write_text(t)
edit("motives.lean",
 ("∧ entered.length ≤ count ∧ (entered.length < count → ∀ domain body, rest ≠ .pi domain body)\n","∧ entered.length ≤ count ∧ (entered.length < count → ∀ domain body, rest ≠ .pi domain body) ∧ Later (typedBy types) (typedBy types')\n",1),
 ("entrance.fits⟩, few, ends⟩, binds⟩","entrance.fits⟩, few, ends, (since1.then since2).extends⟩, binds⟩",1))
edit("bringing.lean",
 ("| none later => exact","| none later => exact",1),
 ("  | @next made one now now' last chain step later ih =>","  | @next one made now now' last chain step later ih =>",1),
 ("""  · obtain ⟨_, _, _, -, -, entrance, -⟩ := id enters
    have at_first : Later (typedBy types) (typedBy types1) := by
      sorry
""","""  · obtain ⟨_, _, _, -, -, entrance, -, -, at_first⟩ := id enters
"""),1) if False else ("  · obtain ⟨_, _, _, -, -, entrance, -⟩ := id enters\n    have at_first : Later (typedBy types) (typedBy types1) := by\n      sorry\n","  · obtain ⟨_, _, _, -, -, entrance, -, -, at_first⟩ := id enters\n",1))
