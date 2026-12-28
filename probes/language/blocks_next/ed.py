p='knot/making_all.lean'; t=open(p).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a,t.count(a)); t=t.replace(a,b)
r('''/-- What the record of a block's facts says beside''','''rests_on record_shared
theorem cases_closure {depth : Nat} {post : Post} {D F : Value} {state : State} (declared_is : state.read (sharing% "declared") = some D) (facts_is : state.read (sharing% "facts") = some F)
    (goes : ∀ value, value = .function standing_λ% [(variable% "declared" ∈ "making (Environment, InductiveFacts) -> Making", D), (variable% "facts" ∈ "making (Environment, InductiveFacts) -> Making", F)] → post (.value value) (state.write (sharing% "standing_cases") value)) : does (checking depth) (sharing_statement% 7) state post := by
  turning [declared_is, facts_is]
  exact goes _ rfl
/-- The cases of the block's own types are put into the record. -/
theorem standing_shared {depth : Nat} {post : Post} (easy : post.easy) {block : Block} {levels : List Level} {f D R T : Nat} {p : Nat × Nat × Nat} {K l q Y : Value} {facts fields : List (String × Value)} {state : State}
    (h : Beside world types s ((R, .record "Making" fields) :: mapped "map<int, Turned>" T p [] [] []) state.objects) (is : MapOf "map<int, Turned>" state.objects ([] : List Int) [] T p)
    (m_is : state.read (sharing% "m") = some (.object R)) (facts_is : state.read (sharing% "facts") = some (.object f))
    (closure_is : state.read (sharing% "standing_cases") = some (.function standing_λ% [(variable% "declared" ∈ "making (Environment, InductiveFacts) -> Making", .object D), (variable% "facts" ∈ "making (Environment, InductiveFacts) -> Making", .object f)]))
    (says : Blocks ((s.with [R, T, p.1, p.2.1, p.2.2]).seen state.objects) block (.object f)) (apart : block.Apart) (f_there : ((s.with [R, T, p.1, p.2.1, p.2.2]).seen state.objects)[f]? = some (.record "InductiveFacts" facts)) (K_is : facts.lookup "types" = some K)
    (constants : AllHeld ((s.with [R, T, p.1, p.2.1, p.2.2]).seen state.objects) (block.families.map fun family => .constant family.id levels) K) (D_there : ((s.with [R, T, p.1, p.2.1, p.2.2]).seen state.objects)[D]? = some (.record "InductiveBlock" [("levels", l), ("parameters", q), ("types", Y)]))
    (families : Each ((s.with [R, T, p.1, p.2.1, p.2.2]).seen state.objects) (Familied ((s.with [R, T, p.1, p.2.1, p.2.2]).seen state.objects)) block.families Y)
    (goes : ∀ types' objects' C items, (∀ {term}, Fit world types 0 term → Fit world types' 0 term) → Later (typedBy types) (typedBy types') → Sees ((s.with [R, T, p.1, p.2.1, p.2.2]).seen state.objects) ((s.fills C R T p).seen objects') →
      Beside world types' s (filling C R T p (replaced "cases_standing" (.object C) fields) items [] [] []) objects' → MapOf "map<int, Turned>" objects' ([] : List Int) [] T p → Rowed ((s.fills C R T p).seen objects') (block.families.map (·.standing levels)) items →
      post (.value (.object C)) { state with objects := objects' }) : does (checking depth) (sharing_statement% 8) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  have m_now := fun objects => (show (State.mk locals globals objects world').read (sharing% "m") = some (.object R) from m_is)
  turning [m_now, facts_is, closure_is, part_is (hide_sees f_there (by nofun)), K_is]
  onward standing_cases_goes (state := State.mk _ _ _ _) (by exact h) (by exact says) apart (by exact constants) (by exact D_there) (by exact families)
  rintro _ _ ⟨types1, objects1, C, items, rfl, rfl, since1, h1, count, each⟩
  turning [m_now]
  rw [changed_is (h1.is (place := R) (object := .record "Making" fields) (by simp)) _ _ _ rfl]
  obtain ⟨since2, h2⟩ := making_put (C := C) (T := T) (p := p) (keys := []) (values := []) (slots := []) (standing := items) (by exact h1) "cases_standing" (.object C)
  refine ⟨by nofun, ?_⟩
  refine goes types1 _ C items since1.fits since1.extends ?_ h2 (is.beside (held := [(R, .record "Making" fields)]) (held' := [(C, .list items), (R, .record "Making" (replaced "cases_standing" (.object C) fields))]) h h2) ⟨by simpa using count, fun place row at_ => ?_⟩
  · trace_state
    sorry
  · rw [List.getElem?_map] at at_
    obtain ⟨family, family_is, rfl⟩ := Option.map_eq_some_iff.mp at_
    obtain ⟨item, item_is, held_⟩ := each place family family_is
    exact ⟨item, item_is, held_.seen since2.sees⟩
rests_on standing_shared

/-- What the record of a block's facts says beside''')
r('checker_shared (e := e)','checker_shared (e := e) (lv := lv)')
open(p,'w').write(t)
