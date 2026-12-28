from apart_change import change
change("enrolled",
 ("  | record | log | kept | promised", "  | record | log | kept | courses | promised", 1),
 ("[.record, .log, .kept, .promised", "[.record, .log, .kept, .courses, .promised", 1),
 ("  kept : Nat\n", "  kept : Nat\n  courses : Nat\n", 1),
 ("  | .kept => [r.kept]\n", "  | .kept => [r.kept]\n  | .courses => [r.courses]\n", 1),
 ('  kept : fields.lookup "kept" = some (.object r.kept)\n', '  kept : fields.lookup "kept" = some (.object r.kept)\n  courses : fields.lookup "courses" = some (.object r.courses)\n', 1),
 ("  | .kept => ∃ items, objects[r.kept]? = some (.list items)\n", "  | .kept => ∃ items, objects[r.kept]? = some (.list items)\n  | .courses => ∃ items, objects[r.courses]? = some (.list items)\n", 1),
 ("  | kept => obtain ⟨items, there⟩ := h; exact", "  | kept | courses => obtain ⟨items, there⟩ := h; exact", 1),
 ("simp [lookup_replaced, h.log, h.promised", "simp [lookup_replaced, h.log, h.courses, h.promised", 1),
 ("simp [lookup_replaced, h.kept, h.promised", "simp [lookup_replaced, h.kept, h.courses, h.promised", 1),
 ("is.kept, is.promised", "is.kept, is.courses, is.promised", 1),
 ("  | kept | ids | outer | core | axioms | taken | called => exact h", "  | kept | courses | ids | outer | core | axioms | taken | called => exact h", 1))
change("admitting", ("is.kept, is.promised", "is.kept, is.courses, is.promised", 1))
change("licensing", ("  case taken => obtain", "  case courses => obtain ⟨items, there⟩ := h; simp only [Roll.places, List.mem_singleton] at among; subst among; exact ⟨_, there, by nofun⟩\n  case taken => obtain", 1))
