from apart_change import change
change("together",
("/-- Each of these takes an id that is free", """theorem World.Within.here : world.Within world := ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, id, id, id, id, id⟩
theorem World.Within.then {next last : World} (one : world.Within next) (two : next.Within last) : world.Within last where
  declared is := by
    obtain ⟨now, there, kind⟩ := one.declared is
    obtain ⟨later, there', kind'⟩ := two.declared there
    refine ⟨later, there', ?_⟩
    rcases kind with is | rfl
    · exact .inl is
    · exact kind'
  single is := two.single (one.single is)
  shortcut is := two.shortcut (one.shortcut is)
  counting is := two.counting (one.counting is)
  number is := two.number (one.number is)
  text is := two.text (one.text is)
  truths is := two.truths (one.truths is)
  made is := two.made (one.made is)
/-- Each of these takes an id that is free""", 1),
("exact ⟨fun _ _ is => .inl is, fun _ _ is => is⟩", "simpa [World.grown] using World.Within.here", 1))
