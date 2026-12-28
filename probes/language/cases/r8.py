def edit(p,pairs):
    t=open(p).read()
    for a,b in pairs:
        assert t.count(a)==1,(p,a[:70],t.count(a)); t=t.replace(a,b)
    open(p,'w').write(t)
edit('wasm/layout.lean',[('''  spared {s s' : Memory} : ready s → layout.InOrder mine other functions first s' → layout.Spares mine s s' → ready s' ∧ ∀ word n, holds s word n → holds s' word n
''','''  spared {s s' : Memory} : ready s → layout.InOrder mine other functions first s' → layout.Spares mine s s' → ready s' ∧ ∀ word n, holds s word n → holds s' word n
  lasting {s : Memory} : layout.Since mine other first s → ∀ word n, holds first word n → holds s word n
'''),('''/-! ### Two heaps of one half whose words''','''/-- What stood at the module's start stands. -/
theorem since_start {numbers : layout.Numbers mine other functions first} (ready : (layout.heap numbers).ready s) : (layout.heap numbers).Later first s :=
  ⟨ready, numbers.lasting ready.1.since, ready.1.since.texts, fun address kept there ⟨_, is, typed⟩ => ready.1.since.frozen address kept there (frozen_kept is typed),
    fun place entry there => by
      obtain ⟨more, same⟩ := ready.1.since.placed
      rw [← same]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1).trans there⟩

/-- What the module's start puts at its places, in globals neither half writes. -/
structure Starts (numbers : layout.Numbers mine other functions first) (m : moduleinst) (places : Places) : Prop where
  texts : ∀ t x, places.texts.lookup t = some x → ∃ address kept, m.GLOBALS[x.toNat]? = some address ∧ (¬ mine.has address ∧ ¬ other.has address) ∧ first.GLOBALS[address]? = some kept ∧ first.spells kept.VALUE t
  built : ∀ word parts x, places.built.lookup (word, parts) = some x → ∃ address kept, m.GLOBALS[x.toNat]? = some address ∧ (¬ mine.has address ∧ ¬ other.has address) ∧ first.GLOBALS[address]? = some kept ∧
    ∀ made, layout.cases.lookup word = some made → Stands (layout.heap numbers) first (.enum made.enum) (.case word (parts.map Literal.value)) [kept.VALUE]
  literals : ∀ t x, places.literals.lookup t = some x → ∃ segment, m.DATAS[x.toNat]? = some segment ∧ first.DATAS[segment]? = some ⟨t.toUTF8⟩
  base : ∀ x, places.base = some x → ∃ address kept, m.GLOBALS[x.toNat]? = some address ∧ (¬ mine.has address ∧ ¬ other.has address) ∧ first.GLOBALS[address]? = some kept ∧ kept.VALUE = number (.I32 layout.base)
  tabled : ∀ (place : Nat) (x : funcidx), places.table[place]? = some x → ∃ at_table table address, m.TABLES[0]? = some at_table ∧ first.TABLES[at_table]? = some table ∧
    m.FUNCS[x.toNat]? = some address ∧ table.REFS[(layout.base + UInt32.ofNat place).toNat]? = some (.REF_FUNC_ADDR address)
/-- It is there from then on. -/
theorem Starts.finds {numbers : layout.Numbers mine other functions first} (starts : layout.Starts numbers m places) : (layout.heap numbers).Finds m places where
  texts t x known s ready :=
    let ⟨address, kept, a, own, b, c⟩ := starts.texts t x known
    ⟨address, kept, a, (ready.1.since.globals address own.1 own.2).trans b, ready.1.since.texts _ _ c⟩
  built word parts x known s ready :=
    let ⟨address, kept, a, own, b, c⟩ := starts.built word parts x known
    ⟨address, kept, a, (ready.1.since.globals address own.1 own.2).trans b, fun made is => (c made is).later (since_start ready)⟩
  literals t x known s ready :=
    let ⟨segment, a, b⟩ := starts.literals t x known
    ⟨segment, a, by rw [ready.1.since.data]; exact b⟩
  base x known s ready :=
    let ⟨address, kept, a, own, b, c⟩ := starts.base x known
    ⟨address, kept, a, (ready.1.since.globals address own.1 own.2).trans b, c⟩
  tabled place x known s ready :=
    let ⟨at_table, table, address, a, b, c, d⟩ := starts.tabled place x known
    ⟨at_table, table, address, a, by rw [ready.1.since.tables]; exact b, c, d⟩

/-! ### Two heaps of one half whose words''')])
edit('wasm/runtime.lean',[('''  spared still _ spares := ⟨spared still spares, fun _ _ holds => holds⟩
''','''  spared still _ spares := ⟨spared still spares, fun _ _ holds => holds⟩
  lasting _ _ _ holds := holds
'''),('''    rw [spares.ints]; exact holds
''','''    rw [spares.ints]; exact holds
  lasting since _ _ holds := holds.imp id fun ⟨place, at_, there⟩ => ⟨place, at_, by
    obtain ⟨more, same⟩ := since.ints
    rw [← same]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1).trans there⟩
''')])
