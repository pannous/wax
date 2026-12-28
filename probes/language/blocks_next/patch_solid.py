import re
from pathlib import Path
K=Path(__file__).parent/"knot"
r=lambda n:(K/f"{n}.lean").read_text()
def theorem(src,name):
    t=r(src); i=t.index(f"theorem Fit.{name} ")
    j=min(k for k in (t.find("\n"+w,i) for w in ("theorem ","/-","def ","rests_on","variable")) if k>0)
    return t[i:j]
parts=[theorem("fitting",n) for n in ("deeper","placed","given","enclosed","applied","parts")]+[theorem("fielding","under"),theorem("enlarged","over"),theorem("restating","still")]
body="\n".join(parts).replace("Fit","Solid")
a="  | constant => intro depth h declared is; rw [List.length_map]; exact h declared is"
assert a in body
body=body.replace(a,"  | constant => rintro depth ⟨declared, is, long⟩; exact ⟨declared, is, by rw [List.length_map]; exact long⟩")
fit=r("fitting"); i=fit.index("/-- The term is whole under"); d=fit[i:fit.index("\nvariable",i)]
c="∀ declared, world.declared id = some declared → levels.length = declared.levels.length"
assert c in d
d=d.replace("Fit","Solid").replace(c,"∃ declared, world.declared id = some declared ∧ levels.length = declared.levels.length").replace("/-- The term is whole under this many binders. -/","/-- The term is whole under this many binders, and each constant in it is declared. -/")
(K/"solid.lean").write_text(f'''/- A term that is whole and names only what is declared: it stays so when more is declared. -/
import fielding
import growing
namespace Language.Kernel
set_option maxHeartbeats 1000000

{d}
variable {{world larger : World}} {{types types' : List Term}}
theorem Solid.fit {{term : Term}} : ∀ {{depth}}, Solid world types depth term → Fit world types depth term := by
  induction term with
  | constant => rintro _ ⟨declared, is, long⟩ other is'; cases is.symm.trans is'; exact long
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ => ⟨ih a, jh b⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ => ⟨ih a, jh b, kh c⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ => ⟨one, ih a⟩
  | _ => exact fun h => h
theorem Solid.founded {{term : Term}} : ∀ {{depth}}, Solid world types depth term → term.Founded world := by
  induction term with
  | constant => rintro _ ⟨declared, is, long⟩ part among; simp only [Term.named, List.mem_singleton] at among; subst among; exact ⟨declared, is⟩
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro depth ⟨a, b⟩ part is; simp only [Term.named, List.mem_append] at is; exact is.elim (ih a part) (jh b part)
  | letIn _ _ _ ih jh kh => intro depth ⟨a, b, c⟩ part is; simp only [Term.named, List.mem_append] at is; exact is.elim (·.elim (ih a part) (jh b part)) (kh c part)
  | projection _ _ _ ih => exact fun h => ih h.2
  | _ => intro _ _ part is; simp [Term.named] at is
theorem Fit.solid {{term : Term}} (founded : term.Founded world) : ∀ {{depth}}, Fit world types depth term → Solid world types depth term := by
  induction term with
  | constant id levels => intro _ h; obtain ⟨declared, is⟩ := founded (id, levels.length) (by simp [Term.named]); exact ⟨declared, is, h _ is⟩
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ => ⟨ih (fun part is => founded part (by simp [Term.named, is])) a, jh (fun part is => founded part (by simp [Term.named, is])) b⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ => ⟨ih (fun part is => founded part (by simp [Term.named, is])) a, jh (fun part is => founded part (by simp [Term.named, is])) b, kh (fun part is => founded part (by simp [Term.named, is])) c⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ => ⟨one, ih founded a⟩
  | _ => exact fun h => h
{body}
theorem Solid.wider (within : world.Within larger) {{term : Term}} {{depth : Nat}} (h : Solid world types depth term) : Fit larger types depth term := h.fit.wider within h.founded
rests_on Solid.wider
rests_on Solid.placed
''')
def sub(n,pairs):
    t=r(n)
    for a,b,k in pairs:
        t,c=re.subn(a,b,t); assert k is None or c==k,(n,a,c)
    (K/f"{n}.lean").write_text(t)
# the block an id names, and what is declared
sub("undone",[(r"/-- A block an id names has a type of that id\. -/\ndef World\.Owned .*\n","/-- A block an id names has a type of that id, and all that a declaration's type names is declared. -/\nstructure World.Owned (world : World) : Prop where\n  owner : ∀ id block, world.block id = some block → ∃ family ∈ block.families, family.id = id\n  founded : ∀ id declared, world.declared id = some declared → declared.type.Founded world\n",1),(r":= owned _ _ known",":= owned.owner _ _ known",1),(r"import cased\n","import cased\nimport solid\n",1)])
sub("container_turned",[(r"\(owned _ _ known\)","(owned.owner _ _ known)",1)])
FIT=[(r"\bFit world\b","Solid world",None),(r"\bFit\.","Solid.",None)]
t=r("enlarged"); i=t.index("theorem Fit.over"); j=t.index("theorem Nesting.at_fits"); (K/"enlarged.lean").write_text(t[:i]+t[j:])
sub("enlarged",FIT)
t=r("restating"); i=t.index("theorem Fit.still"); j=t.index("theorem Nesting.Stood.still"); (K/"restating.lean").write_text(t[:i]+t[j:])
for n in ("replacing","restating","unwinding"): sub(n,FIT+[(r"\b(since\d*|later\d*)\.fits\b",r"\1.solid",None)])
sub("enlarged",[(r"\b(since\d*|to\d+|all\d)\.fits\b",r"\1.solid",None)])
