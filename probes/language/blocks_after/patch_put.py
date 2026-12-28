import re
p='knot/counts_declared.lean'; t=open(p).read()
a=t.index("  onward named_fixed depth"); b=t.index("  have twice") if "  have twice" in t else t.index("  rw [changed_is (kept")
mid=t[a:b]
mid=mid.replace("  clear good e_there says old\n","  clear good says old\n")
n=mid.count("  try dsimp only at "); print(n)
mid=mid.replace("  try dsimp only at ","  have e_there := kept more1 e_there\n  try dsimp only at e_there ")
mid,k=re.subn(r"(  generalize objects\d \+\+ more1 = objects\d at )",r"\1e_there ",mid); print(k)
mid=mid.replace("  have good := good_upright (world := world3) three.fine.good\n  obtain ⟨e_fields, e_there, says⟩ := good.enrolled.facts .record\n  have e_there : objects9[s.r.record]? = some (.record \"Environment\" e_fields) := record_is ▸ e_there\n","")
t=t[:a]+mid+t[b:]
t=t.replace("  obtain ⟨literals', -, -, literals_is', -, -, literal', -⟩ := says.speaks\n","")
t=t.replace("⟨_, _, _, yes, no⟩","⟨_, _, _, yes_, no_⟩").replace("rw [literals_is']; done","rw [literals_is]; nofun").replace("of_truths _ _ truths","of_truths truths")
open(p,'w').write(t)
