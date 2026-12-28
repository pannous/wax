/- `making`: what the recursors of a block share, all of it. -/
import closing_making
import inducting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
variable {world : World} {types types' : List Term} {s : Site}

/-- What the record of a block's facts says beside what is read of a declared block: the block made plain, its containers, and what the checks found. -/
structure FactsGiven (objects : List Object) (block : Block) (levels : List Level) (names : List String) (plain : WrittenBlock) (nested : List Term) (counts : List Nat) (anywhere : Bool) (found : List (List CaseFound)) (f : Nat) : Prop where
  blocks : Blocks objects block (.object f)
  reads : ∃ facts D l T K c d i g h, objects[f]? = some (.record "InductiveFacts" facts) ∧ facts.lookup "block" = some (.object D) ∧ facts.lookup "types" = some K ∧ facts.lookup "plain" = some c ∧ facts.lookup "nested" = some d ∧ facts.lookup "indices" = some i ∧
    facts.lookup "any_motive" = some (.truth anywhere) ∧ facts.lookup "fields" = some g ∧ facts.lookup "recursive" = some h ∧ objects[D]? = some (.record "InductiveBlock" [("levels", l), ("parameters", .int block.parameters), ("types", T)]) ∧ Items objects (names.map .text) l ∧
    Each objects (Familied objects) block.families T ∧ AllHeld objects (block.families.map fun family => .constant family.id levels) K ∧ Writes objects plain c ∧ AllHeld objects nested d ∧ Items objects (counts.map fun (count : Nat) => .int count) i ∧
    Each objects (PlacesHeld objects) (found.map fun cases => cases.map (·.fields)) g ∧ Each objects (Each objects (PlacesHeld objects)) (found.map fun cases => cases.map (·.recursive)) h

/-- The names of the recursors' level parameters: the block's own, and before them the motives' where they may lie in any level. -/
def recursor_levels (anywhere : Bool) (names : List String) : List String := if anywhere then "motive level" :: names else names
theorem declared_shared {depth : Nat} {post : Post} {f D : Nat} {facts : List (String × Value)} {state : State} (facts_is : state.read (sharing% "facts") = some (.object f)) (f_there : state.objects[f]? = some (.record "InductiveFacts" facts)) (D_is : facts.lookup "block" = some (.object D))
    (goes : post (.value (.object D)) (state.write (sharing% "declared") (.object D))) : does (checking depth) (sharing_statement% 0) state post := by
  turning [facts_is, part_is f_there, D_is]
  exact goes
theorem levels_shared {depth : Nat} {post : Post} (easy : post.easy) {anywhere : Bool} {names : List String} {f D : Nat} {l : Value} {facts block : List (String × Value)} {state : State} (facts_is : state.read (sharing% "facts") = some (.object f)) (declared_is : state.read (sharing% "declared") = some (.object D))
    (f_there : state.objects[f]? = some (.record "InductiveFacts" facts)) (any_is : facts.lookup "any_motive" = some (.truth anywhere)) (D_there : state.objects[D]? = some (.record "InductiveBlock" block)) (l_is : block.lookup "levels" = some l) {own : Nat → Bool} (old : ∀ address, own address = true → address < state.objects.length) (named : Items (hide own state.objects) (names.map .text) l)
    (goes : ∀ more value, Items (hide own (state.objects ++ more)) ((recursor_levels anywhere names).map .text) value → post (.value value) (({ state with objects := state.objects ++ more } : State).write (sharing% "levels") value)) : does (checking depth) (sharing_statement% 1) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  have level_name : Gives exported (key% "MOTIVE_LEVEL () -> text") [] (.text "motive level") := by word_does []
  have declared_now := fun objects => (show (State.mk locals globals objects world').read (sharing% "declared") = some (.object D) from declared_is)
  cases anywhere
  · turning [facts_is, part_is f_there, any_is, declared_is, part_is D_there, l_is]
    simpa using goes [] l (by simpa [recursor_levels] using named)
  · obtain ⟨list, rfl, listed⟩ := named
    turning [facts_is, part_is f_there, any_is]
    refine (level_name.calls _ _).mpr ?_
    turning [declared_now, part_is (kept [Object.list [Value.text "motive level"]] D_there), l_is]
    onward (text_list_joined (State.mk _ _ _ _) (a := objects.length) (items := [.text "motive level"]) (by exact List.getElem?_concat_length) (by exact kept _ (hide_sees listed (by nofun))))
    rintro _ _ ⟨more, c, rfl, rfl, high, there⟩
    turning []
    have new : own c = false := by
      cases is : own c
      · rfl
      · have := old c is; simp at high this; omega
    have := goes ([.list [.text "motive level"]] ++ more) (.object c) ⟨c, rfl, by simp only [hide, List.getElem?_mapIdx, new]; simpa [recursor_levels] using there⟩
    simpa using this
rests_on levels_shared
theorem written_shared {depth : Nat} {post : Post} {D T : Nat} {items : List Value} {block : List (String × Value)} {state : State} (declared_is : state.read (sharing% "declared") = some (.object D))
    (D_there : state.objects[D]? = some (.record "InductiveBlock" block)) (T_is : block.lookup "types" = some (.object T)) (listed : state.objects[T]? = some (.list items))
    (goes : post (.value (.int items.length)) (state.write (sharing% "written") (.int items.length))) : does (checking depth) (sharing_statement% 2) state post := by
  turning [declared_is, part_is D_there, T_is]
  refine (written_family_list_count _ (by exact listed) _).mpr ?_
  exact goes
theorem checker_shared {depth : Nat} {post : Post} (easy : post.easy) {own : Nat → Bool} {e lv : Value} {names : List String} {state : State} (e_is : state.read (sharing% "e") = some e) (levels_is : state.read (sharing% "levels") = some lv) (ready : Ready world own e state.globals state.objects) (named : Items (hide own state.objects) (names.map .text) lv)
    (goes : ∀ (s : Site) objects', Sees (hide own state.objects) ((s.by []).seen objects') → Beside world [] s [] objects' → state.globals = s.shared → (∀ address object, own address = true → state.objects[address]? = some object → (address, object) ∈ s.outside) → post (.value (.object s.checker)) (({ state with objects := objects' } : State).write (sharing% "c") (.object s.checker))) :
    does (checking depth) (sharing_statement% 3) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  turning [e_is, levels_is]
  onward (checker_comes (state := State.mk _ _ _ _) (by exact ready) (by exact named))
  rintro _ _ ⟨s, more, rfl, -, -, shares, rfl, stands, sees, outside⟩
  turning []
  exact goes s _ (Sees.then sees (Site.with_sees (places := s.beside) (fewer := []) (by simp))) (.nothing (Stands.with_fewer (places := s.beside) stands (by simp) (by simp))) shares.symm outside
rests_on checker_shared
/-- The types: the block's own as constants, then a variable for each it was given for a container. -/
theorem types_shared {depth : Nat} {post : Post} (easy : post.easy) {f written : Nat} {K c : Value} {constants : List Term} {plain : WrittenBlock} {facts : List (String × Value)} {state : State} (h : Beside world types s [] state.objects)
    (facts_is : state.read (sharing% "facts") = some (.object f)) (c_is : state.read (sharing% "c") = some (.object s.checker)) (written_is : state.read (sharing% "written") = some (.int written)) (f_there : ((s.by []).seen state.objects)[f]? = some (.record "InductiveFacts" facts))
    (K_is : facts.lookup "types" = some K) (held_ : AllHeld ((s.by []).seen state.objects) constants K) (plain_is : facts.lookup "plain" = some c) (writes : Writes ((s.by []).seen state.objects) plain c) (within : written ≤ plain.types.length) (headers : ∀ type ∈ plain.types, Fit world types 0 type.type)
    (goes : ∀ types' objects' t items news, Since world types (s.by []) state.objects types' objects' → Beside world types' s [] objects' → ((s.by []).seen objects')[t]? = some (.list items) → AllHeld ((s.by []).seen objects') (constants ++ news.map .free) (.object t) → news.length = plain.types.length - written →
      Chained types (Supposes ((plain.types.drop written).map (·.type))) news types' → (∀ (place : Nat) key, news[place]? = some key → ∃ item, items[constants.length + place]? = some item ∧ Varies ((s.by []).seen objects') key item) →
      post (.value (.object t)) (({ state with objects := objects' } : State).write (sharing% "types") (.object t))) : does (checking depth) (sharing_statement% 4) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  have facts_now := fun objects => (show (State.mk locals globals objects world').read (sharing% "facts") = some (.object f) from facts_is)
  have c_now := fun objects => (show (State.mk locals globals objects world').read (sharing% "c") = some (.object s.checker) from c_is)
  have written_now := fun objects => (show (State.mk locals globals objects world').read (sharing% "written") = some (.int written) from written_is)
  obtain ⟨k, standing, rfl, k_there, k_long, k_each⟩ := held_
  obtain ⟨B, levels, _, rfl, block_there, Q, families, rfl, families_there, families_long, families_each⟩ := writes
  turning [facts_now, part_is (hide_sees f_there (by nofun)), K_is, plain_is, part_is (hide_sees block_there (by nofun)), List.lookup, written_now]
  onward family_list_dropped (State.mk _ _ _ _) (by exact hide_sees families_there (by nofun)) (n := written) (by omega)
  rintro _ _ ⟨more, S, rfl, rfl, high, there⟩
  obtain ⟨since1, h1⟩ := h.makes more
  turning [c_now]
  onward types_added_goes (all := plain.types.drop written) (state := State.mk _ _ _ _) (by exact h1) (by exact h.stands.sees_new high there) (fun place item is => by
      rw [List.getElem?_drop] at is
      have low : written + place < plain.types.length := by have := (List.getElem?_eq_some_iff.mp is).1; omega
      obtain ⟨item', is', held_⟩ := families_each _ _ (List.getElem?_eq_getElem low)
      cases is.symm.trans is'
      exact ⟨_, by rw [List.getElem?_drop]; exact List.getElem?_eq_getElem low, held_.seen since1.sees⟩) (by simp; omega) (fun type among => headers type (List.mem_of_mem_drop among))
  rintro _ _ ⟨types2, objects2, rfl, since2, h2, news, out, results, rfl, out_there, results_long, news_long, chain, vary⟩
  turning []
  onward term_list_joined (State.mk _ _ _ _) (by exact hide_sees ((since1.then since2).sees k_there (by nofun)) (by nofun)) (by exact hide_sees out_there (by nofun))
  rintro _ _ ⟨more3, t, rfl, rfl, high3, there3⟩
  obtain ⟨since3, h3⟩ := h2.makes more3
  turning []
  have since13 := (since1.then since2).then since3
  have seen3 := h2.stands.sees_new high3 there3
  have varying : ∀ (place : Nat) key, news[place]? = some key → ∃ item, (standing ++ results)[constants.length + place]? = some item ∧ Varies ((s.by []).seen (objects2 ++ more3)) key item := fun place key is => by
    obtain ⟨item, is', varies⟩ := vary place key is
    exact ⟨item, by rw [List.getElem?_append_right (by omega), show constants.length + place - standing.length = place by omega]; exact is', varies.seen since3.sees⟩
  refine goes types2 _ t (standing ++ results) news since13 h3 (by exact seen3) ⟨t, _, rfl, seen3, by simp [k_long, results_long], fun place term is => ?_⟩ (by simpa using news_long) (chain.sooner fun is => is) varying
  rcases Nat.lt_or_ge place constants.length with low | high
  · rw [List.getElem?_append_left low] at is
    obtain ⟨item, is', held_⟩ := k_each place term is
    exact ⟨item, by rw [List.getElem?_append_left (by omega)]; exact is', held_.seen since13.sees⟩
  · rw [List.getElem?_append_right high, List.getElem?_map] at is
    obtain ⟨key, key_is, rfl⟩ := Option.map_eq_some_iff.mp is
    obtain ⟨item, is', varies⟩ := varying _ key key_is
    exact ⟨item, by rw [show constants.length + (place - constants.length) = place by omega] at is'; exact is', varies.held⟩
rests_on types_shared
/-- The block made plain, over what stands for its types. -/
theorem block_shared {depth : Nat} {post : Post} (easy : post.easy) {f : Nat} {t c : Value} {given : List Term} {plain : WrittenBlock} {facts : List (String × Value)} {state : State} (h : Beside world types s [] state.objects)
    (facts_is : state.read (sharing% "facts") = some (.object f)) (types_is : state.read (sharing% "types") = some t) (f_there : ((s.by []).seen state.objects)[f]? = some (.record "InductiveFacts" facts)) (plain_is : facts.lookup "plain" = some c)
    (writes : Writes ((s.by []).seen state.objects) plain c) (standing : AllHeld ((s.by []).seen state.objects) given t) (closed : ∀ value ∈ given, value.loose = 0) (long : given.length = plain.types.length)
    (goes : ∀ types' objects' b, Since world types (s.by []) state.objects types' objects' → Beside world types' s [] objects' → Writes ((s.by []).seen objects') (plain.turned (plain.given · given)) b → post (.value b) (({ state with objects := objects' } : State).write (sharing% "block") b)) :
    does (checking depth) (sharing_statement% 5) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  turning [facts_is, types_is, part_is (hide_sees f_there (by nofun)), plain_is]
  onward types_given_goes (state := State.mk _ _ _ _) (by exact h) (by exact writes) (standing.fills closed) long
  rintro b _ ⟨types1, objects1, rfl, since1, h1, writes1, -⟩
  turning []
  exact goes types1 _ b since1 h1 writes1
rests_on block_shared
/-- The record, with nothing bound yet. -/
def made_fields (F c lv b t C T P Q D I : Value) : List (String × Value) := [("facts", F), ("c", c), ("levels", lv), ("block", b), ("types", t), ("cases_standing", C), ("parameters", P), ("motives", Q), ("cases", D), ("turned", T), ("ids", I)]
theorem making_made (F c lv b t C P Q D T I : Value) (state : State) (post : Post) :
    Calls exported (key% "Making (InductiveFacts, Checker, list<text>, InductiveBlock, list<Term>, list<list<Term>>, list<Local>, list<Local>, list<list<CaseMade>>, map<int, Turned>, list<int>) -> Making") [F, c, lv, b, t, C, P, Q, D, T, I] state post ↔
      post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Making" (made_fields F c lv b t C T P Q D I)] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
  rfl
theorem record_shared {depth : Nat} {post : Post} (easy : post.easy) {F c lv b t : Value} {state : State} (h : Beside world types s [] state.objects)
    (facts_is : state.read (sharing% "facts") = some F) (c_is : state.read (sharing% "c") = some c) (levels_is : state.read (sharing% "levels") = some lv) (block_is : state.read (sharing% "block") = some b) (types_is : state.read (sharing% "types") = some t)
    (goes : ∀ more R T p C P Q D I, Beside world types s ((R, .record "Making" (made_fields F c lv b t C (.object T) P Q D I)) :: mapped "map<int, Turned>" T p [] [] []) (state.objects ++ more) → MapOf "map<int, Turned>" (state.objects ++ more) ([] : List Int) [] T p →
      Sees ((s.by []).seen state.objects) ((s.with [R, T, p.1, p.2.1, p.2.2]).seen (state.objects ++ more)) → post (.value (.object R)) (({ state with objects := state.objects ++ more } : State).write (sharing% "m") (.object R))) :
    does (checking depth) (sharing_statement% 6) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  have facts_now := fun objects => (show (State.mk locals globals objects world').read (sharing% "facts") = some F from facts_is)
  have c_now := fun objects => (show (State.mk locals globals objects world').read (sharing% "c") = some c from c_is)
  have levels_now := fun objects => (show (State.mk locals globals objects world').read (sharing% "levels") = some lv from levels_is)
  have block_now := fun objects => (show (State.mk locals globals objects world').read (sharing% "block") = some b from block_is)
  have types_now := fun objects => (show (State.mk locals globals objects world').read (sharing% "types") = some t from types_is)
  turning [facts_now, c_now, levels_now, block_now, types_now]
  refine (making_made _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ?_
  turning []
  have one {objects : List Object} {held : List (Nat × Object)} (h : Beside world types s held objects) (object : Object) (shown : object ≠ .hidden) {place : Nat} (is : place = objects.length) : Beside world types s ((place, object) :: held) (objects ++ [object]) := h.more [object] (by omega) (by subst is; exact List.getElem?_concat_length) shown
  have h1 := (h.makes [.list [], .list [], .list [], .list []]).2
  have h2 := one h1 (.list []) (by nofun) (place := objects.length + 4) (by simp)
  have h3 := one h2 (.list []) (by nofun) (place := objects.length + 5) (by simp)
  have h4 := one h3 (.list []) (by nofun) (place := objects.length + 6) (by simp)
  have h5 := one h4 (.record "map<int, Turned>" [("keys", .object (objects.length + 4)), ("values", .object (objects.length + 5)), ("slots", .object (objects.length + 6))]) (by nofun) (place := objects.length + 7) (by simp)
  have h6 := (h5.makes [.list []]).2
  have h7 := one h6 (.record "Making" (made_fields F c lv b t (.object objects.length) (.object (objects.length + 7)) (.object (objects.length + 1)) (.object (objects.length + 2)) (.object (objects.length + 3)) (.object (objects.length + 8)))) (by nofun) (place := objects.length + 9) (by simp)
  have h8 := h7.fewer (fewer := (objects.length + 9, .record "Making" (made_fields F c lv b t (.object objects.length) (.object (objects.length + 7)) (.object (objects.length + 1)) (.object (objects.length + 2)) (.object (objects.length + 3)) (.object (objects.length + 8)))) :: mapped "map<int, Turned>" (objects.length + 7) (objects.length + 4, objects.length + 5, objects.length + 6) [] [] [])
    (by simp [mapped]) (by simp [mapped])
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h8 ⊢
  exact goes _ _ (objects.length + 7) (objects.length + 4, objects.length + 5, objects.length + 6) _ _ _ _ _ h8 ⟨h8.is (by simp [mapped]), h8.is (by simp [mapped]), h8.is (by simp [mapped]), ⟨[], Slots.none, h8.is (by simp [mapped])⟩, by simp, by simp, by simp, rfl⟩
    (Site.with_more (places := []) (news := [objects.length + 9, objects.length + 7, objects.length + 4, objects.length + 5, objects.length + 6]) (by simp) _)

rests_on record_shared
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
  rintro _ _ ⟨types1, objects1, C, items, rfl, rfl, since1, h1, count, sees1, each⟩
  turning [m_now]
  rw [changed_is (h1.is (place := R) (object := .record "Making" fields) (by simp)) _ _ _ rfl]
  obtain ⟨since2, h2⟩ := making_put [(C, .list items)] (T := T) (p := p) (keys := []) (values := []) (slots := []) (by exact h1) "cases_standing" (.object C)
  refine ⟨by nofun, ?_⟩
  refine goes types1 _ C items since1.fits since1.extends (Sees.then sees1 since2.sees) h2 (is.beside (held := [(R, .record "Making" fields)]) (held' := [(C, .list items), (R, .record "Making" (replaced "cases_standing" (.object C) fields))]) h h2) ⟨by simpa using count, fun place row at_ => ?_⟩
  rw [List.getElem?_map] at at_
  obtain ⟨family, family_is, rfl⟩ := Option.map_eq_some_iff.mp at_
  obtain ⟨item, item_is, held_⟩ := each place family family_is
  exact ⟨item, item_is, held_.seen since2.sees⟩
rests_on standing_shared

/-- Goes on with all the statements left. -/
theorem statements_rest {program : Program} {statements : List Form} {now : State} {value : Value} {next : Value → List Value → State → Prop} {post other : Post} (h : doesAll program statements now (next value) post) :
    Post.onValue (fun value state => doesAll program statements state (next value) post) other (.value value) now := h
/-- The list of the cases that stand changes no more. -/
theorem Beside.closes {C R T : Nat} {p : Nat × Nat × Nat} {fields : List (String × Value)} {standing values slots : List Value} {keys : List Int} {objects : List Object} (h : Beside world types s (filling C R T p fields standing keys values slots) objects) : Beside world types s (closing R T p fields keys values slots) objects := by
  have apart := h.stands.checking.apart
  rw [Site.with_owned, List.nodup_append] at apart
  exact h.fewer (fun one among => by simp only [closing, List.mem_cons] at among; simp only [filling, List.cons_append, List.nil_append, List.mem_cons]; exact .inr among) (List.nodup_cons.mp apart.2.1).2
rests_on Beside.closes
theorem Beside.standing_seen {C R T : Nat} {p : Nat × Nat × Nat} {fields : List (String × Value)} {standing values slots : List Value} {keys : List Int} {objects : List Object} (h : Beside world types s (filling C R T p fields standing keys values slots) objects) : ((s.closes R T p).seen objects)[C]? = some (.list standing) := by
  have apart := h.stands.checking.apart
  rw [Site.with_owned, List.nodup_append] at apart
  have there := h.is (place := C) (object := .list standing) (by simp [filling])
  have free : (s.closes R T p).own C = false := by
    refine Bool.eq_false_iff.mpr fun owned => ?_
    rw [Site.own_is, Site.with_owned, List.mem_append] at owned
    rcases owned with owned | owned
    · exact apart.2.2 C owned C (by simp [filling]) rfl
    · exact (List.nodup_cons.mp apart.2.1).1 (by simpa [filling, mapped] using owned)
  simp [Site.seen, hide, List.getElem?_mapIdx, there, free]
rests_on Beside.standing_seen
/-- What the recursors of a block share before anything is bound: the variables given for the types of its containers, and what stands for each. -/
def sharing_from (block : Block) (levels : List Level) (anywhere : Bool) (news : List Int) (adds : List StandIn) : Making where
  level := motive_level anywhere
  types := (block.families.map fun family => .constant family.id levels) ++ news.map .free
  cases := block.families.map (·.standing levels) ++ adds.map (·.cases.map .free)
  containers := adds.flatMap (·.containers)
  parameters := []
  motives := []
  minors := []
/-- The block whose types and cases say what stands for the types of the block. -/
def WrittenBlock.stood (plain : WrittenBlock) (standing : List Term) : WrittenBlock := plain.turned (plain.given · standing)
/-- What `making` gives, as the objects hold it. -/
structure AllMade (world : World) (own : Nat → Bool) (before : State) (block : Block) (levels : List Level) (names : List String) (plain : WrittenBlock) (nested : List Term) (counts : List Nat) (anywhere : Bool) (found : List (List CaseFound)) (f : Nat)
    (types : List Term) (s : Site) (m : Making) (news : List Int) (adds : List StandIn) (made : List (List (Term × Minor))) (R T : Nat) (p : Nat × Nat × Nat) (fields : List (String × Value)) (keys : List Int) (values slots : List Value) (objects : List Object) : Prop where
  shared : before.globals = s.shared
  outside : ∀ address object, own address = true → before.objects[address]? = some object → (address, object) ∈ s.outside
  stands : Beside world types s (closing R T p fields keys values slots) objects
  sees : Sees (hide own before.objects) ((s.closes R T p).seen objects)
  count : news.length = nested.length ∧ adds.length = nested.length
  bound : ∃ types1 types2 types3 types4, Chained [] (Supposes ((plain.types.drop block.families.length).map (·.type))) news types1 ∧ Later (typedBy types1) (typedBy types2) ∧
    Chained types2 (StoodIn news nested ((plain.stood (sharing_from block levels anywhere news adds).types).types.drop block.families.length)) adds types3 ∧ Later (typedBy types3) (typedBy types4) ∧
    BindersMade world types4 (sharing_from block levels anywhere news adds) (plain.stood (sharing_from block levels anywhere news adds).types) counts (motive_level anywhere) found m.parameters m.motives made types
  is : m = { sharing_from block levels anywhere news adds with parameters := m.parameters, motives := m.motives }
  shares : Shares world types s m (plain.stood m.types) counts anywhere ((s.closes R T p).seen objects) fields
  shares_cases : SharesCases world types m (plain.stood m.types) found ((s.closes R T p).seen objects) fields
  cases : ∃ D, fields.lookup "cases" = some D ∧ Each ((s.closes R T p).seen objects) (Each ((s.closes R T p).seen objects) (MinorHeld ((s.closes R T p).seen objects))) made D
  names : ∃ l, fields.lookup "levels" = some l ∧ Items ((s.closes R T p).seen objects) ((recursor_levels anywhere names).map .text) l
  containers : fields.lookup "turned" = some (.object T) ∧ MapOf "map<int, Turned>" objects keys values T p ∧ Turnings ((s.closes R T p).seen objects) m.containers keys values
  ids : ∃ i, fields.lookup "ids" = some i
  facts : fields.lookup "facts" = some (.object f)
theorem making_goes {depth : Nat} (less : Below world depth) {own : Nat → Bool} {e : Value} {f : Nat} {block : Block} {levels : List Level} {names : List String} {plain : WrittenBlock} {nested : List Term} {counts : List Nat} {anywhere : Bool} {found : List (List CaseFound)} {first : WrittenType} {state : State}
    (ready : Ready world own e state.globals state.objects) (given : FactsGiven (hide own state.objects) block levels names plain nested counts anywhere found f) (apart : block.Apart) (first_is : plain.types[0]? = some first) (long : plain.types.length = block.families.length + nested.length)
    (constants_fit : ∀ family ∈ block.families, Fit world [] 0 (.constant family.id levels)) (standing_fit : ∀ family ∈ block.families, ∀ case ∈ family.cases, Fit world [] 0 (.constant case.id levels)) (headers_fit : ∀ type ∈ plain.types, Fit world [] 0 type.type) (cases_fit : ∀ type ∈ plain.types, ∀ case ∈ type.cases, Fit world [] 0 case) :
    Calls (checking depth) (key% "making (Environment, InductiveFacts) -> Making") [e, .object f] state (Right fun value after => ∃ types s m news adds made R T p fields keys values slots objects', value = .object R ∧ after = { state with objects := objects' } ∧
      AllMade world own state block levels names plain nested counts anywhere found f types s m news adds made R T p fields keys values slots objects') := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  obtain ⟨says, facts, D, l, T, K, c, d, i, g, h, f_there, D_is, K_is, c_is, d_is, i_is, any_is, g_is, h_is, D_there, named, families, constants, writes, nesteds, counted, fielded, recursed⟩ := given
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth deeper => block_starts ?_
  refine statement_first (declared_shared (f := f) (by reads) (by exact hide_sees f_there (by nofun)) D_is ?_)
  refine statement_next (levels_shared (f := f) (D := D) (by easily) (by reads) (by reads) (by exact hide_sees f_there (by nofun)) any_is (by exact hide_sees D_there (by nofun)) (by rfl) ready.old named fun more1 lv levelled => ?_)
  obtain ⟨T', families_, rfl, families_there, families_long, -⟩ := id families
  have sees1 : Sees (hide own objects) (hide own (objects ++ more1)) := hide_grows ready.old more1
  refine statement_next (written_shared (D := D) (by reads) (by exact hide_sees (sees1 D_there (by nofun)) (by nofun)) (by rfl) (by exact hide_sees (sees1 families_there (by nofun)) (by nofun)) ?_)
  refine statement_next (checker_shared (e := e) (lv := lv) (by easily) (by reads) (by reads) (by exact ready.more more1) (by exact levelled) fun s objects2 sees2 h2 shares outside => ?_)
  replace sees2 : Sees (hide own (objects ++ more1)) ((s.by []).seen objects2) := sees2
  replace shares : globals = s.shared := shares
  replace outside : ∀ address object, own address = true → objects[address]? = some object → (address, object) ∈ s.outside := fun address object mine at_ => outside address object mine (kept more1 at_)
  have to2 : Sees (hide own objects) ((s.by []).seen objects2) := Sees.then sees1 sees2
  refine statement_next (types_shared (f := f) (written := families_.length) (constants := block.families.map fun family => .constant family.id levels) (plain := plain) (by easily) h2 (by reads) (by reads) (by reads) (to2 f_there (by nofun)) K_is (constants.seen to2) c_is (writes.seen to2) (by omega) headers_fit
    fun types3 objects3 t items news since3 h3 t_there standing3 news_long supposed vary => ?_)
  have to3 : Sees (hide own objects) ((s.by []).seen objects3) := Sees.then to2 since3.sees
  have given_fits : ∀ type ∈ (block.families.map fun family => Term.constant family.id levels) ++ news.map .free, Fit world types3 0 type := by
    intro type among
    rcases List.mem_append.mp among with among | among
    · obtain ⟨family, inside, rfl⟩ := List.mem_map.mp among
      exact (constants_fit family inside).anywhere _
    · obtain ⟨id, inside, rfl⟩ := List.mem_map.mp among
      obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp inside
      obtain ⟨-, type, -, known⟩ := (Supposes.known supposed).2 place id at_
      exact ⟨type, known⟩
  refine statement_next (block_shared (f := f) (t := .object t) (plain := plain) (by easily) h3 (by reads) (by reads) (to3 f_there (by nofun)) c_is (writes.seen to3) standing3 (Fit.all_closed given_fits) (by simp; omega) fun types4 objects4 b since4 h4 writes4 => ?_)
  have given_long : ((block.families.map fun family => Term.constant family.id levels) ++ news.map Term.free).length = plain.types.length := by simp; omega
  replace writes4 : Writes ((s.by []).seen objects4) (plain.stood ((block.families.map fun family => Term.constant family.id levels) ++ news.map Term.free)) b := writes4
  have to4 : Sees (hide own objects) ((s.by []).seen objects4) := Sees.then to3 since4.sees
  refine statement_next (record_shared (F := .object f) (c := .object s.checker) (lv := lv) (b := b) (t := .object t) (by easily) h4 (by reads) (by reads) (by reads) (by reads) (by reads) fun more5 R T p C0 P Q D0 I h5 map5 sees5 => ?_)
  have to5 : Sees (hide own objects) ((s.with [R, T, p.1, p.2.1, p.2.2]).seen (objects4 ++ more5)) := Sees.then to4 sees5
  refine statement_next (cases_closure (D := .object D) (F := .object f) (by reads) (by reads) fun closure closure_is => ?_)
  refine statement_next (standing_shared (D := D) (f := f) (levels := levels) (by easily) h5 map5 (by reads) (by reads) (by subst closure_is; reads) (says.seen to5) apart (to5 f_there (by nofun)) K_is (constants.seen to5) (to5 D_there (by nofun)) (families.seen to5 fun _ _ is => is.seen to5)
    fun types6 objects6 C standing6 fit6 later6 sees6 h6 map6 rows6 => ?_)
  have to6 : Sees (hide own objects) ((s.fills C R T p).seen objects6) := Sees.then to5 sees6
  have from4 : Sees ((s.by []).seen objects4) ((s.fills C R T p).seen objects6) := Sees.then sees5 sees6
  have from3 : Sees ((s.by []).seen objects3) ((s.fills C R T p).seen objects6) := Sees.then since4.sees from4
  have given_fits6 := fun type among => fit6 (since4.fits (given_fits type among))
  have stood_fits : ∀ type ∈ (plain.stood ((block.families.map fun family => Term.constant family.id levels) ++ news.map Term.free)).types, ∀ case ∈ type.cases, Fit world types6 0 case := by
    intro type among case inside
    obtain ⟨written, from_, rfl⟩ := List.mem_map.mp among
    obtain ⟨other, from_', rfl⟩ := List.mem_map.mp inside
    exact Fit.placed given_fits6 (by rw [given_long]; exact ((cases_fit written from_ other from_').anywhere types6).under plain.types.length)
  refine statement_next (containers_filled (block := plain.stood ((block.families.map fun family => Term.constant family.id levels) ++ news.map Term.free)) (news := news) (nested := nested) (base := block.families.map (·.standing levels)) (written := families_.length) (F := f) (t := t) (b := b) (keys := []) (values := []) (slots := []) depth (by easily) (by rfl) (by rfl) h6
    ⟨by reads, by reads, by reads, by reads, by reads, by reads⟩ (to6 f_there (by nofun)) d_is (nesteds.seen to6) (writes4.seen from4) (from3 t_there (by nofun)) (fun place key at_ => by
      obtain ⟨item, item_is, varies⟩ := vary place key at_
      exact ⟨item, by simpa [families_long] using item_is, varies.seen from3⟩) (by omega) (by simp [WrittenBlock.stood, WrittenBlock.turned]; omega) stood_fits map6 ⟨by simp, by simp⟩ rows6
    fun locals7 types7 objects7 fields7 adds standing7 keys7 values7 slots7 since7 fields_same h7 knows7 stood adds_long map7 turnings7 rows7 => ?_)
  replace since7 : Since world types6 (s.fills C R T p) objects6 types7 objects7 := since7
  replace knows7 : Knows (.object R) (.object f) (.object s.checker) b (.object t) families_.length ⟨locals7, globals, objects7, world'⟩ := knows7
  have to7 : Sees (hide own objects) ((s.fills C R T p).seen objects7) := Sees.then to6 since7.sees
  have to_closes : Sees ((s.fills C R T p).seen objects7) ((s.closes R T p).seen objects7) := Site.with_sees (by simp)
  have h7' : Beside world types7 s (closing R T p fields7 keys7 values7 slots7) objects7 := h7.closes
  have to_end : Sees (hide own objects) ((s.closes R T p).seen objects7) := Sees.then to7 to_closes
  have cases_known : ∀ one ∈ adds, ∀ id ∈ one.cases, ∃ type, typedBy types7 id = some type := fun one among id inside => by
    obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp among
    obtain ⟨_, _, -, ⟨-, -, _, -, -, chain⟩, later⟩ := (stood.each StoodIn.grows).2 place one at_
    obtain ⟨place', at_'⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨-, type, -, known⟩ := (Supposes.known chain).2 place' id at_'
    exact ⟨type, later known⟩
  have gathered : Gathered world types7 s (sharing_from block levels anywhere news adds) (plain.stood ((block.families.map fun family => Term.constant family.id levels) ++ news.map Term.free)) counts anywhere found ((s.closes R T p).seen objects7) fields7 := by
    refine ⟨⟨f, facts, i, g, h, by rw [fields_same]; rfl, to_end f_there (by nofun), i_is, counted.seen to_end, any_is, g_is, h_is, fielded.seen to_end fun _ _ is => is.seen to_end, recursed.seen to_end fun _ _ is => is.seen to_end fun _ _ is => is.seen to_end⟩, by rw [fields_same]; rfl,
      ⟨b, by rw [fields_same]; rfl, writes4.seen (Sees.then (Sees.then from4 since7.sees) to_closes)⟩, ⟨.object t, by rw [fields_same]; rfl, standing3.seen (Sees.then (Sees.then from3 since7.sees) to_closes)⟩, ⟨.object C, by rw [fields_same]; rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨count, each⟩ := rows7
      exact ⟨C, standing7, rfl, h7.standing_seen, count, fun place row at_ => let ⟨item, item_is, held_⟩ := each place row at_; ⟨item, item_is, held_.seen to_closes⟩⟩
    · simpa [sharing_from, WrittenBlock.stood, WrittenBlock.turned] using given_long
    · exact fun type among => since7.fits (given_fits6 type among)
    · intro type among
      obtain ⟨written, from_, rfl⟩ := List.mem_map.mp among
      exact (headers_fit written from_).anywhere _
    · intro cases among case inside
      rcases List.mem_append.mp among with among | among
      · obtain ⟨family, from_, rfl⟩ := List.mem_map.mp among
        obtain ⟨other, from_', rfl⟩ := List.mem_map.mp inside
        exact (standing_fit family from_ other from_').anywhere _
      · obtain ⟨one, from_, rfl⟩ := List.mem_map.mp among
        obtain ⟨id, from_', rfl⟩ := List.mem_map.mp inside
        exact cases_known one from_ id from_'
    · exact fun type among case inside => since7.fits (stood_fits type among case inside)
  refine statements_rest (making_closes (less.under (by omega)) (Ending.easy _ _) (first := first.turned (plain.given · ((block.families.map fun family => Term.constant family.id levels) ++ news.map Term.free))) shares h7' knows7 (by simp [WrittenBlock.stood, WrittenBlock.turned, first_is]) (by rw [fields_same]; rfl) gathered
    fun locals8 types8 objects8 fields8 parameters motives made D8 since8 h8 others8 bound shares8 cases8 D_is8 made_held _ _ _ => ?_)
  have to8 : Sees (hide own objects) ((s.closes R T p).seen objects8) := Sees.then to_end since8.sees
  have to8' : Sees ((s.fills C R T p).seen objects7) ((s.closes R T p).seen objects8) := Sees.then to_closes since8.sees
  have levels_there : Items ((s.closes R T p).seen objects8) ((recursor_levels anywhere names).map .text) lv := by
    obtain ⟨list, rfl, listed⟩ := levelled
    exact ⟨list, rfl, Sees.then (Sees.then (Sees.then (Sees.then sees2 since3.sees) from3) since7.sees) to8' listed (by nofun)⟩
  exact ⟨types8, s, { sharing_from block levels anywhere news adds with parameters, motives }, news, adds, made, R, T, p, fields8, keys7, values7, slots7, objects8, rfl, rfl,
    { shared := shares, outside := outside, stands := h8, sees := to8, count := ⟨by omega, adds_long⟩,
      bound := ⟨types3, types6, types7, types7, by simpa [families_long] using supposed, fun is => later6 (since4.extends is), families_long ▸ stood, fun is => is, bound⟩
      is := rfl, shares := shares8, shares_cases := cases8, cases := ⟨D8, D_is8, made_held⟩, names := ⟨lv, by rw [others8 _ (by simp), fields_same]; rfl, levels_there⟩
      containers := ⟨by rw [others8 _ (by simp), fields_same]; rfl, map7.beside (held := [(R, .record "Making" fields7)]) (held' := [(R, .record "Making" fields8)]) h7' h8, turnings7.seen to8'⟩
      ids := ⟨I, by rw [others8 _ (by simp), fields_same]; rfl⟩, facts := by rw [others8 _ (by simp), fields_same]; rfl }⟩
rests_on making_goes
end Language.Kernel
