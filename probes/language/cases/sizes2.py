exec(open("../room1.py").read().split("edit(\"wasm/forms.lean\"")[0])
edit("hashing.lean", [
("  apart : (list :: places :: buckets).Nodup\n", "  apart : (list :: places :: buckets).Nodup\n  sizes : Sizes state (· ∉ list :: places :: buckets)\n"),
])
edit("handles.lean", [
("""now.globals = state.globals) : Keeping now bigs list places values buckets := by
  obtain ⟨added, grown⟩ := more
  obtain ⟨list_is, places_is, values_there, buckets_there, length, each, fits, once, spread, apart⟩ := keeping
  refine ⟨globals ▸ list_is, globals ▸ places_is, grown ▸ kept _ values_there, grown ▸ kept _ buckets_there, length, fun place n is => ?_, fits, once, ?_, apart⟩
""","""now.globals = state.globals) : Keeping now bigs list places values buckets := keeping.sized more (.same globals) (keeping.sizes.grown more globals)
"""),
("""theorem Keeping.grown (keeping""","""theorem Keeping.sized (keeping : Keeping state bigs list places values buckets) (more : state.objects <+: now.objects) (shares : Shares state now) (sizes : Sizes now (· ∉ list :: places :: buckets)) : Keeping now bigs list places values buckets := by
  obtain ⟨added, grown⟩ := more
  obtain ⟨list_is, places_is, values_there, buckets_there, length, each, fits, once, spread, apart, _⟩ := keeping
  refine ⟨(shares _ (by decide) (by decide)).trans list_is, (shares _ (by decide) (by decide)).trans places_is, grown ▸ kept _ values_there, grown ▸ kept _ buckets_there, length, fun place n is => ?_, fits, once, ?_, apart, sizes⟩
SPLIT
/-- The lists the ints are kept in are objects. -/
theorem Keeping.own (keeping : Keeping state bigs list places values buckets) : ∀ address ∈ list :: places :: buckets, address < state.objects.length ∧ ∃ items, state.objects[address]? = some (.list items) := by
  intro address held
  suffices ∃ items, state.objects[address]? = some (.list items) from ⟨(List.getElem?_eq_some_iff.mp this.choose_spec).1, this⟩
  rcases List.mem_cons.mp held with rfl | held
  · exact ⟨_, keeping.values_there⟩
  rcases List.mem_cons.mp held with rfl | held
  · exact ⟨_, keeping.buckets_there⟩
  rcases keeping.spread with ⟨rfl, _⟩ | ⟨_, lists⟩
  · simp at held
  · obtain ⟨hash, is⟩ := List.getElem?_of_mem held
    exact ⟨_, lists hash address is⟩
theorem Sizes.moved {among other : Nat → Prop} (sizes : Sizes state among) (globals : now.globals = state.globals) (moves : ∀ n value, Whole state.objects n value among → Whole now.objects n value other) : Sizes now other :=
  ⟨fun value there => moves _ _ (sizes.one value (globals ▸ there)), fun value there => moves _ _ (sizes.small value (globals ▸ there))⟩
theorem Keeping.grown (keeping"""),
])
t=open("handles.lean").read()
i=t.index("  · obtain ⟨big, here, big_n, signed⟩ := each place n is\n"); j=t.index("/-- The lists for the places, made when",i)
body=t[i:j]; t=t[:i]+t[j:]
t=t.replace("SPLIT\n",body)
old="obtain ⟨list_is, places_is, values_there, buckets_there, length, each, fits, once, spread, apart⟩ := keeping"
t=t.replace(old,old.replace("apart⟩","apart, sizes⟩"))
t=t.replace(".inr ⟨by simp, fun hash bucket here => ?_⟩, ?_⟩",""".inr ⟨by simp, fun hash bucket here => ?_⟩, ?_, sizes.moved globals fun n value whole => ?_⟩""")
t=t.replace("""    exact List.Pairwise.map _ (fun a b differ => by omega) List.nodup_range
""","""    exact List.Pairwise.map _ (fun a b differ => by omega) List.nodup_range
  · rw [is]
    refine ((whole.among fun at_ low out held => ?_).later _).beside (kept _ buckets_there) (by rintro _ out rfl; simp at out)
    simp only [List.mem_cons, List.mem_map, List.not_mem_nil, or_false, not_or] at out held
    rcases held with is | is | ⟨_, _, is⟩ <;> omega
""")
t=t.replace("""  have stays {negative : Bool} {size : Nat} {value : Value} (signed : Signed state.objects negative size value (· ∉ list :: places :: buckets)) : Signed now.objects negative size value (· ∉ list :: places :: buckets) := by
""","""  have rest_stays (size : Nat) (value : Value) (whole : Whole state.objects size value (· ∉ list :: places :: buckets)) : Whole now.objects size value (· ∉ list :: places :: buckets) := by
    rw [objects]
    exact (whole.beside (held _ _ here) (by rintro _ out rfl; simp [within] at out)).beside first_there (by rintro _ out rfl; simp at out)
  have stays {negative : Bool} {size : Nat} {value : Value} (signed : Signed state.objects negative size value (· ∉ list :: places :: buckets)) : Signed now.objects negative size value (· ∉ list :: places :: buckets) := by
""")
t=t.replace(".inr ⟨full, fun hash other other_is => ?_⟩, apart'⟩",".inr ⟨full, fun hash other other_is => ?_⟩, apart', sizes.moved globals rest_stays⟩")
# what int_of leaves
t=t.replace("Stands (bigs ++ more) n value ∧ after.globals = state.globals ∧","Stands (bigs ++ more) n value ∧ Shares state after ∧")
t=t.replace("(n : Int) (b : Nat) (now : State) : Prop := ∃ buckets',","(n : Int) (b : Nat) (globals : List (String × Value)) (now : State) : Prop := ∃ buckets',")
i=t.index("def Ready"); j=t.index("theorem int_of_is")
r=t[i:j].replace("now.globals = state.globals","now.globals = globals"); t=t[:i]+r+t[j:]
i=t.index("theorem int_of_is"); p=t[i:]
def sub(a,b,n=1):
    global p
    if p.count(a)!=n: print(p.count(a),a[:100])
    p=p.replace(a,b)
sub("""  refine Calls.new small_size_is ?_
  rintro _ more small_whole
""","""  refine (small_size_is keeping.sizes fun address late held => by have := (keeping.own _ held).1; exact absurd this (Nat.not_lt.mpr late)).then ?_
  rintro _ ⟨locals, globals, objects, output⟩ ⟨small_size, more, rfl, locals_is, objects_is, output_is, shares, sizes, small_whole⟩
  dsimp only at locals_is objects_is output_is
  subst locals_is objects_is output_is
  have grown : Keeping { state with globals, objects := state.objects ++ more } bigs list places values buckets := keeping.sized ⟨more, rfl⟩ shares sizes
""")
sub("by simpa using keeping.grown (now := { state with objects := state.objects ++ (more ++ rest) }) ⟨more ++ rest, rfl⟩ rfl, by simp, .inl ⟨low, rfl⟩, rfl, rfl,","by simpa using grown.grown (now := { state with globals, objects := state.objects ++ (more ++ rest) }) ⟨rest, by simp⟩ rfl, by simp, .inl ⟨low, rfl⟩, shares, rfl,")
sub("    have grown := keeping.grown (now := { state with objects := state.objects ++ more }) ⟨more, rfl⟩ rfl\n","")
sub("kept more record, keeping.places_is]","kept more record, grown.places_is]")
sub("values buckets n b) ?making","values buckets n b globals) ?making")
sub("exact ⟨buckets, keeping.grown ⟨more, rfl⟩ rfl, full,","exact ⟨buckets, grown.grown (List.prefix_refl _) rfl, full,")
sub("now.globals = state.globals ∧ now.output","now.globals = globals ∧ now.output")
sub("rintro done now within ⟨first_is, b_is, globals, output, objects⟩","rintro done now within ⟨first_is, b_is, globals_is, output, objects⟩")
sub(":= globals ▸ keeping.places_is",":= globals_is ▸ grown.places_is")
sub("by reads [b_is], globals, output, ?_⟩, by reads, by reads⟩","by reads [b_is], globals_is, output, ?_⟩, by reads, by reads⟩")
sub("rintro now ⟨_, b_is, globals, output, objects⟩","rintro now ⟨_, b_is, globals_is, output, objects⟩")
sub("grown.spread_out no_bigs globals objects, by simp, b_is, globals, output","grown.spread_out no_bigs globals_is objects, by simp, b_is, globals_is, output")
sub("rintro now ⟨buckets', keeping', full, b_is, globals, output, signed, stays, old⟩","rintro now ⟨buckets', keeping', full, b_is, rfl, output, signed, stays, old⟩")
sub(".inr ⟨bigs.length, rfl, at_⟩, globals, output",".inr ⟨bigs.length, rfl, at_⟩, shares, output")
sub("by simpa using here⟩, globals, output","by simpa using here⟩, shares, output")
t=t[:i]+p
open("handles.lean","w").write(t)
