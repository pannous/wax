p='wasm/loaded.lean'; t=open(p).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a[:80],t.count(a)); t=t.replace(a,b)
r('(list.map fun (k, one) => (k, f one))','(list.map fun entry => (entry.1, f entry.2))')
r('''/-- What a module's types are for. -/''','''/-- The variable a place of the module holds. -/
def shared_at (m : moduleinst) (one : Sharing) : Shared := ⟨address m one.held, one.filled.map (address m), one.type⟩
/-- What a module's types are for. -/''')
r('shared := half.shared.map fun (key, one) => (key, ⟨address m one.held, one.filled.map (address m), one.type⟩)','shared := half.shared.map fun entry => (entry.1, shared_at m entry.2)')
r('some ⟨address m sharing.held, sharing.filled.map (address m), sharing.type⟩','some (shared_at m sharing)')
r('''    rw [lookup_mapped (f := fun one => (⟨address m one.held, one.filled.map (address m), one.type⟩ : Shared)), is]; rfl''','''    rw [lookup_mapped, is]; rfl''')
r("List.mem_flatMap.mpr ⟨one, inside, here⟩\n","List.mem_flatMap (f := fun one : String × Sharing => address m one.2.held :: (one.2.filled.map (address m)).toList).mpr ⟨one, inside, here⟩\n")
r('by simp [filled], at_','by simp [shared_at, filled], at_')
r('simp [none]','simp [shared_at, none]')
r('by simpa [Shared.places, Option','by simpa [shared_at, Shared.places, Option')
r('      simp only at same\n','      simp only [shared_at] at same\n')
open(p,'w').write(t)
