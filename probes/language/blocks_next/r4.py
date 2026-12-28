from apart_change import change
change("computing", ("""      · have := h.checking.apart
        rw [Site.owned, at_, ← List.append_assoc, List.nodup_append] at this
        intro is
""", """      · intro is
"""))
change("growing",
("  · exact ⟨_, same ▸ World.with_here⟩\n", "  · subst same; exact ⟨_, World.with_here⟩\n"),
("  have within := World.with_within free\n", "  have within := World.with_within (block := none) free\n"),
("  literals : ∀ type, world.number = some type ∨ world.text = some type → type.Founded world\n", """  literals : ∀ type, world.number = some type ∨ world.text = some type → type.Founded world
  /-- a block an id names has a type of that id -/
  owned : ∀ id block, world.block id = some block → ∃ family ∈ block.families, family.id = id
  /-- the type of a recursor, and of a case, has a block -/
  owners : ∀ id declared, world.declared id = some declared → (∀ facts, declared.kind = .recursor facts → ∃ block, world.block facts.of = some block) ∧ ∀ of fields, declared.kind = .case of fields → ∃ block, world.block of = some block
"""),
("?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩\n", "?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, settled.owned, ?_⟩\n"),
("  · exact fun type is => (settled.literals _ is).wider within\n", """  · exact fun type is => (settled.literals _ is).wider within
  · intro other now is
    rcases back is with ⟨rfl, _⟩ | is
    · exact ⟨fun _ facts_is => absurd facts_is not_recursor, fun of fields case_is => by rw [case_is] at kind; cases kind⟩
    · exact settled.owners _ _ is
"""))
