from apart_change import change
change("enrolling", ("/-- What an id has none of the world's declarations has no block. -/", "/-- An id that is not declared has no block. -/"))
change("declaring",
 ("  old : ∀ address, own address = true → address < objects.length\n", "  stand : ∀ address, own address = true → ∃ object, objects[address]? = some object ∧ object ≠ .hidden\n"),
 ("theorem Ready.more {own", '''theorem Ready.old {own : Nat → Bool} {environment : Value} {shared : List (String × Value)} {objects : List Object} (h : Ready world own environment shared objects) : ∀ address, own address = true → address < objects.length :=
  fun address is => let ⟨_, there, _⟩ := h.stand address is; (List.getElem?_eq_some_iff.mp there).1
/-- Where nothing is kept apart the environment stands among all else. -/
theorem Ready.plain {own : Nat → Bool} {environment : Value} {shared : List (String × Value)} {objects : List Object} (h : Ready world own environment shared objects) : Ready world (fun _ => false) environment shared objects := by
  refine ⟨nofun, ?_, h.rows.imp fun _ is => ⟨is.1, by rw [hide_none]; exact is.2.seen hide_sees⟩, by rw [hide_none]; exact h.constants.seen hide_sees⟩
  obtain ⟨address, fields, log, items, rfl, there, log_is, listed, each, speaks, map, keys, values, places, map_is, mapped⟩ := h.tells
  have back : ∀ objects', Shows (rolled (fun _ => false) objects) objects objects' → Shows (rolled own objects) (hide own objects) objects' := fun _ shows => ⟨Sees.then hide_sees shows.sees, fun one among => by
    obtain ⟨object, there, shown⟩ := h.stand _ (rolled_is among).1
    have is := (rolled_is among).2
    rw [is] at there; cases there
    exact shows.sees is shown⟩
  rw [hide_none]
  exact ⟨address, fields, log, items, rfl, fun _ shows => there _ (back _ shows), log_is, fun _ shows => listed _ (back _ shows), fun id value high is => let ⟨declared, known, says, founds⟩ := each id value high is; ⟨declared, known, says.seen hide_sees, founds.seen hide_sees⟩, speaks.seen hide_sees,
    map, keys, values, places, map_is, fun _ shows => mapped _ (back _ shows)⟩
theorem Ready.more {own'''),
 ("  ⟨fun address is => by have := h.old address is; simp; omega, by rw", "  ⟨fun address is => let ⟨object, there, shown⟩ := h.stand address is; ⟨object, (List.getElem?_append_left (h.old address is)).trans there, shown⟩, by rw"),
)
change("licensing",
 ("  ⟨fun address is => let ⟨p, among⟩ := Roll.own_is.mp is; h.inside p _ among, h.tells,", "  ⟨fun address is => let ⟨p, among⟩ := Roll.own_is.mp is; (h.facts p).shown address among, h.tells,"),
 ("(by exact enrolled.ready equipped) (by exact names.seen (Sees.more more))\n    rintro _ _ ⟨s, more', rfl, environment_is, shared_is, rfl, stands, sees⟩\n", "(by exact (enrolled.ready equipped).plain) (by rw [hide_none]; exact names.seen (Sees.more more))\n    rintro _ _ ⟨s, more', rfl, environment_is, shared_is, rfl, stands, sees, -⟩\n    rw [hide_none] at sees\n"),
)
