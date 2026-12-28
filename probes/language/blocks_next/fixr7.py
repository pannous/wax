import fixr_edit
from fixr_edit import edit
edit("beside",
 ("theorem Beside.goes {program : Program} {key : String} {values : List Value} {state : State}", "theorem Beside.goes {program : Program} {key : String} {values : List Value} {state : State} {caught : List (String × Value)}", 1),
 ("Calls program key values state (Comes world types (s.with places) state gives)) :\n    Calls program key values state (ComesBeside world types s held state gives) := by", "Calls program key values state (Comes world types (s.with places) state gives) caught) :\n    Calls program key values state (ComesBeside world types s held state gives) caught := by", 1))
edit("enclosing",
 ("Calls exported key [v] now (Right fun value after => after = now ∧ Held ((s.with places).seen now.objects) one.2 value) caught", "Calls exported key [v] now (Comes world types' (s.with places) now fun _ objects value => Held objects one.2 value) caught", 1),
 ("""    onward answers one among item types1 _ (State.mk _ _ _ _) (by exact h1.stands) rfl rfl grown (by exact sees) (by exact varies)
    rintro d _ ⟨rfl, hd⟩
    straight []
    refine (made _ _ _ _ _).mpr ?_
    straight []
    obtain ⟨since2, h2⟩ := h1.makes""", """    onward Beside.goes (state := State.mk _ _ _ _) (by exact h1) fun places stands sees' => answers one among item types1 places (State.mk _ _ _ _) (by exact stands) rfl rfl grown (by exact Sees.then sees sees') (by exact varies.seen sees')
    rintro d _ ⟨types1', objects1', rfl, since1', h1', hd⟩
    straight []
    refine (made _ _ _ _ _).mpr ?_
    straight []
    obtain ⟨since2, h2⟩ := h1'.makes""", 1),
 ("    exact ⟨types1, since2, h2, told.next (fun sees is => is.seen sees) since2.sees one_is ⟨_, binder, d, item, rfl, h1.stands.sees_new (Nat.le_refl _) (by simp), hd.seen since2.sees, varies.seen since2.sees⟩⟩)",
  "    have onto := since1'.then since2\n    exact ⟨types1', onto, h2, told.next (fun sees is => is.seen sees) onto.sees one_is ⟨_, binder, d, item, rfl, h1'.stands.sees_new (Nat.le_refl _) (by simp), hd.seen since2.sees, varies.seen onto.sees⟩⟩)", 1),
 ("    exact hy)\n", "    exact ⟨_, _, rfl, .here stands, hy⟩)\n", 1))
