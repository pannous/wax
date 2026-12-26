from edit import edits
s=open("wasm/forms.lean").read()
a="theorem Stops.call {key : String} {forms : List Form}"
i=s.index(a); j=s.index("\n",i)+1
s=s[:j]+"theorem Stops.apply {function : Form} {forms : List Form} (h : Stops program state (function :: forms) after outcome) : Stops program state [.apply function forms] after outcome := h.inside _ fun _ h => by simp only [run, h]\n"+s[j:]
b="theorem Ends.call {key : String}"
i=s.index(b)
s=s[:i]+'''/-- A function as a value holds what the variables it keeps hold. -/
theorem Ends.function {key : String} {captured : List String} {values : List Value} (there : captured.mapM state.read = some values) :
    Ends program state (.function key captured) state (.value (.function key (captured.zip values))) := ⟨by simp, 1, by simp only [run, there]⟩
theorem Ends.apply {key : String} {function : Form} {forms : List Form} {held : List (String × Value)} {values : List Value} {body : Function} (given : Give program state (function :: forms) after (.function key held :: values))
    (known : program.function key = some body) (fits : body.parameters.length = values.length)
    (h : Ends program { after with locals := held ++ body.parameters.zip values } body.body last' outcome) (ended : called outcome ≠ .deeper) :
    Ends program state (.apply function forms) { last' with locals := after.locals } (called outcome) := by
  obtain ⟨a, given⟩ := given; obtain ⟨e, b, h⟩ := h
  refine ⟨ended, a + b + 1, ?_⟩
  have := ends_from h e a
  rw [Nat.add_comm b a] at this
  simp only [run, give_from given b, known, fits, ite_true, this]
'''+s[i:]
open("wasm/forms.lean","w").write(s)
