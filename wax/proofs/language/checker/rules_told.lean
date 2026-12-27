/- What every recursor of a block takes first, a recursor as a constant, and the rule of a case. -/
import contained_back
import shared_lists
import declared_parts
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)} {m : Making} {block : WrittenBlock} {counts : List Nat} {anywhere : Bool} {r : Nat} {fields : List (String × Value)}

list_flattens premises_joined minors_list "list<CaseMade>" local_list "Local"
list_news premises_picked minor_list "CaseMade" local_list "Local"
list_maps hypotheses_built induction_list "Induction" term_list "Term"

/-- What changes about the checker stands, so a list made anew is made beside it. -/
theorem Beside.old {objects : List Object} (h : Beside world types s held objects) : Old (s.by held).own objects := fun address is => h.stands.checking.inside address (Site.own_is.mp is)
theorem Beside.adds {key : String} {values : List Value} {state : State} {holds : List Object → Value → Prop} {caught : List (String × Value)} (h : Beside world types s held state.objects) (call : Calls exported key values state (Adds (s.by held).own state holds) caught) :
    Calls exported key values state (ComesBeside world types s held state fun _ => holds) caught := by
  refine call.rightly ?_
  rintro value _ ⟨more, rfl, is⟩
  obtain ⟨since, h'⟩ := h.makes more
  exact ⟨types, _, rfl, since, h', is⟩

/-- What a recursor is made of besides what a case is: the cases as they were made, the level parameters and the ids. -/
structure SharesMade (m : Making) (made : List (List (Term × Minor))) (names : List String) (ids : List Int) (objects : List Object) (fields : List (String × Value)) : Prop where
  minors : m.minors = made.map (·.map Prod.snd)
  motives : ∃ q, fields.lookup "motives" = some q ∧ Each objects (Binding objects) m.motives q
  cases : ∃ d, fields.lookup "cases" = some d ∧ Each objects (Each objects (MinorHeld objects)) made d
  names : ∃ l, fields.lookup "levels" = some l ∧ Items objects (names.map .text) l
  ids : ∃ i, fields.lookup "ids" = some i ∧ Items objects (ids.map .int) i
theorem SharesMade.seen {made : List (List (Term × Minor))} {names : List String} {ids : List Int} {objects others : List Object} (h : SharesMade m made names ids objects fields) (sees : Sees objects others) : SharesMade m made names ids others fields := by
  obtain ⟨minors, ⟨q, q_is, hq⟩, ⟨d, d_is, hd⟩, ⟨l, l_is, hl⟩, ⟨i, i_is, hi⟩⟩ := h
  exact ⟨minors, ⟨q, q_is, hq.seen sees fun _ _ is => is.seen sees⟩, ⟨d, d_is, hd.seen sees fun _ _ is => is.seen sees fun _ _ is => is.seen sees⟩, ⟨l, l_is, hl.seen sees⟩, ⟨i, i_is, hi.seen sees⟩⟩
variable {made : List (List (Term × Minor))} {names : List String} {ids : List Int}

/-- The premises' binders of one type's cases. -/
theorem premises_picked_goes {cases : List (Term × Minor)} {d : Value} {state : State} {own : Nat → Bool} (old : Old own state.objects) (there : Each (hide own state.objects) (MinorHeld (hide own state.objects)) cases d) :
    Calls exported (key% "λ (fn λ, list<CaseMade>) -> list<Local>" ∈ "shared (Making) -> list<Local>") [d] state (Adds own state fun objects value => ∃ group, Items objects group value ∧ Paired (Binding objects) (cases.map (·.2.premise)) group) := by
  obtain ⟨list, items, rfl, there, long, each⟩ := there
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  ending premises_picked (key := key% "λ (fn λ, CaseMade) -> Local" ∈ "λ (fn λ, list<CaseMade>) -> list<Local>") (caught := []) (own := own) (state := State.mk _ _ _ _) (by exact old) (fun place objects value => ∃ one, cases[place]? = some one ∧ Binding objects one.2.premise value) (fun sees ⟨one, at_, is⟩ => ⟨one, at_, is.seen sees⟩) (by exact hide_sees there (by nofun)) (by
    rintro place item at_ ⟨locals, _, _, _⟩ own' rfl rfl old' sees
    have few : place < cases.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
    have one_is := List.getElem?_eq_getElem few
    obtain ⟨other, at_other, address, v, f, i, d, p, rfl, there1, -, -, -, -, bound⟩ := each _ _ one_is
    cases at_.symm.trans at_other
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is (hide_sees (sees there1 (by nofun)) (by nofun)), List.lookup]
    exact ⟨_, _, one_is, bound.seen sees⟩)
  rintro value _ ⟨more, rfl, out, results, rfl, there1, long1, told⟩
  refine ⟨more, rfl, results, ⟨out, rfl, there1⟩, by simp [long1, long], fun place one is => ?_⟩
  obtain ⟨before, at_, rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ is)
  have low : place < results.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
  obtain ⟨other, is', bound⟩ := told place _ (List.getElem?_eq_getElem low)
  cases at_.symm.trans is'
  exact ⟨_, List.getElem?_eq_getElem low, bound⟩
rests_on premises_picked_goes
/-- `shared`: what every recursor of the block takes first. -/
theorem shared_goes {state : State} (h : Beside world types s held state.objects) (r_in : (r, .record "Making" fields) ∈ held) (parameters : ∃ p, fields.lookup "parameters" = some p ∧ Each ((s.by held).seen state.objects) (Binding ((s.by held).seen state.objects)) m.parameters p)
    (shares : SharesMade m made names ids ((s.by held).seen state.objects) fields) :
    Calls exported (key% "shared (Making) -> list<Local>") [.object r] state (ComesBeside world types s held state fun _ objects value => Each objects (Binding objects) m.shared value) := by
  obtain ⟨p, p_is, parameters⟩ := parameters
  obtain ⟨minors, ⟨q, q_is, motives⟩, ⟨_, d_is, d, items, rfl, d_there, long, each⟩, -, -⟩ := shares
  have shared_is : m.shared = m.parameters ++ m.motives ++ (made.map fun cases => cases.map (·.2.premise)).flatten := by
    simp [Making.shared, minors, List.map_flatten, List.map_map, Function.comp_def]
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is (h.is r_in), p_is, q_is]
  onward locals_joined_goes (state := State.mk _ _ _ _) (by exact h) (by exact parameters) (by exact motives)
  rintro a _ ⟨types1, objects1, rfl, since1, h1, joined⟩
  straight [part_is (h1.is r_in), d_is]
  onward h1.adds (premises_joined (state := State.mk _ _ _ _) (by exact h1.old) (fun place objects group => ∃ one, (made.map fun cases => cases.map (·.2.premise))[place]? = some one ∧ Paired (Binding objects) one group) (fun sees ⟨one, at_, long, each⟩ => ⟨one, at_, long, fun place one is => let ⟨item, at_, bound⟩ := each place one is; ⟨item, at_, bound.seen sees⟩⟩) (by exact hide_sees (since1.sees d_there (by nofun)) (by nofun)) (by
    rintro place item at_ ⟨locals, _, _, _⟩ own' rfl rfl old' sees
    have few : place < made.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
    have one_is := List.getElem?_eq_getElem few
    obtain ⟨other, at_other, there⟩ := each _ _ one_is
    cases at_.symm.trans at_other
    refine (premises_picked_goes old' (there.seen (Sees.then since1.sees sees) fun _ _ is => is.seen (Sees.then since1.sees sees))).rightly ?_
    rintro value _ ⟨more, rfl, group, there, alike⟩
    exact ⟨more, rfl, group, there, _, by rw [List.getElem?_map, one_is]; rfl, alike⟩))
  rintro b _ ⟨types2, objects2, rfl, since2, h2, out, groups, rfl, out_there, count, told⟩
  have joined2 : Each ((s.by held).seen objects2) (Binding ((s.by held).seen objects2)) (m.parameters ++ m.motives) a := joined.seen since2.sees fun _ _ is => is.seen since2.sees
  have premises : Each ((s.by held).seen objects2) (Binding ((s.by held).seen objects2)) (made.map fun cases => cases.map (·.2.premise)).flatten (.object out) := ⟨out, _, rfl, out_there, Paired.flat (by simp [count, long]) fun place one group is is' => by
    obtain ⟨_, is'', alike⟩ := told place group is'; cases is.symm.trans is''; exact alike⟩
  straight []
  ending locals_joined_goes (state := State.mk _ _ _ _) (by exact h2) (by exact joined2) (by exact premises)
  rintro value _ ⟨types3, objects3, rfl, since3, h3, all⟩
  exact ⟨types3, objects3, rfl, since1.then (since2.then since3), h3, by rw [shared_is]; exact all⟩
rests_on shared_goes

/-- A recursor's level parameters as levels. -/
theorem level_parameters_goes {l : Value} {state : State} {own : Nat → Bool} (old : Old own state.objects) (named : Items (hide own state.objects) (names.map .text) l) :
    Calls exported (key% "map (list<text>, (text) -> Level) -> list<Level>") [l, .function (key% "λ (fn λ, text) -> Level" ∈ "recursor_at (Making, int) -> Term") []] state (Adds own state fun objects value => Items objects ((names.map Level.parameter).map Level.held) value) := by
  obtain ⟨l, rfl, names_there⟩ := named
  refine (made_levels (state := state) old (fun place _ value => ∃ name, names[place]? = some name ∧ value = (Level.parameter name).held) (fun _ is => is) (by exact hide_sees names_there (by nofun)) (by
    intro at_ item is now own' _ _ _ _
    obtain ⟨name, name_is, rfl⟩ := by simpa using is
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    exact ⟨name, name_is, rfl⟩)).rightly ?_
  rintro value _ ⟨more, rfl, out, results, rfl, levels_there, count, told⟩
  have results_is : results = (names.map Level.parameter).map Level.held := by
    refine List.ext_getElem (by simpa using count) fun place low low' => ?_
    obtain ⟨name, is, held_⟩ := told place _ (List.getElem?_eq_getElem low)
    obtain ⟨low'', is⟩ := List.getElem?_eq_some_iff.mp is
    simp [held_, is]
  exact ⟨more, rfl, out, rfl, by rw [← results_is]; exact levels_there⟩
rests_on level_parameters_goes
/-- `recursor_at`: the recursor of the type at this place, a constant. -/
theorem recursor_at_goes {place : Nat} {state : State} (h : Beside world types s held state.objects) (r_in : (r, .record "Making" fields) ∈ held) (shares : Shares world types s m block counts anywhere ((s.by held).seen state.objects) fields)
    (mades : SharesMade m made names ids ((s.by held).seen state.objects) fields) :
    Calls exported (key% "recursor_at (Making, int) -> Term") [.object r, .int (1 + place)] state (ComesBeside world types s held state fun _ objects value => place < ids.length ∧ place < block.types.length ∧ Held objects (recursor_constant ids names place) value) := by
  obtain ⟨-, -, ⟨w, w_is, writes⟩, -, -, -, -, -, -⟩ := id shares
  obtain ⟨-, -, -, ⟨l, l_is, named⟩, ⟨i, i_is, ⟨i_at, rfl, ids_there⟩⟩⟩ := mades
  obtain ⟨b, levels, _, rfl, b_there, t, items, rfl, t_there, long, each⟩ := writes
  obtain ⟨word, word_is⟩ : ∃ name, Gives exported (key% "RECURSOR () -> text") [] (.text name) := ⟨".recursor", by word_does []⟩
  have called (one : String) : Gives exported (key% "recursor_name (text) -> text") [.text one] (.text (one ++ word)) := by word_does [↓word_is.calls, ↓(texts_joined _ _).calls]
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is (h.is r_in), i_is]
  onward int_list_item _ (State.mk _ _ _ _) (by exact hide_sees ids_there (by nofun))
  rintro _ _ ⟨rfl, -, is⟩
  have is := is (by omega)
  rw [show (1 + (place : Int) - 1).toNat = place by omega] at is
  have low : place < ids.length := by have := (List.getElem?_eq_some_iff.mp is).1; simpa using this
  rw [ids_at low] at is
  cases is
  straight [part_is (h.is r_in), w_is, part_is (hide_sees b_there (by nofun)), List.lookup]
  onward written_family_list_item _ (State.mk _ _ _ _) (by exact hide_sees t_there (by nofun))
  rintro item _ ⟨rfl, is⟩
  obtain ⟨type, type_is, address, name, x, _, rfl, there, -⟩ := Each.standing_at long each is
  straight [part_is (hide_sees there (by nofun)), List.lookup, ↓(called _).calls, part_is (h.is r_in), l_is]
  onward Beside.adds (state := State.mk _ _ _ _) (by exact h) (level_parameters_goes (state := State.mk _ _ _ _) (by exact h.old) (by exact named))
  rintro v _ ⟨types1, objects1, rfl, since1, h1, levels_⟩
  straight []
  ending Beside.makes_term (state := State.mk _ _ _ _) (by exact h1) fun {seen} sees => constant_made (ids.getD place 0) _ seen (levels_.seen sees)
  rintro value _ ⟨types2, objects2, rfl, since2, h2, made⟩
  exact ⟨types2, objects2, rfl, since1.then since2, h2, low, (List.getElem?_eq_some_iff.mp type_is).1, made⟩
rests_on recursor_at_goes
/-- One term as a list. -/
theorem Beside.one_term {one : Term} {v : Value} {objects : List Object} (h : Beside world types s held objects) (is : Held ((s.by held).seen objects) one v) : Since world types (s.by held) objects types (objects ++ [.list [v]]) ∧ Beside world types s held (objects ++ [.list [v]]) ∧
    AllHeld ((s.by held).seen (objects ++ [.list [v]])) [one] (.object objects.length) := by
  obtain ⟨since1, h1⟩ := h.makes [.list [v]]
  refine ⟨since1, h1, objects.length, [v], rfl, h.stands.sees_new (Nat.le_refl _) (by simp), rfl, fun place term at_ => ?_⟩
  obtain _ | place := place
  · cases at_; exact ⟨v, rfl, is.seen since1.sees⟩
  · simp at at_

/-- The hypothesis a rule gives for a field. -/
theorem built_goes {one : Induction} {x : Value} {state : State} (h : Beside world types s held state.objects) (r_in : (r, .record "Making" fields) ∈ held) (shares : Shares world types s m block counts anywhere ((s.by held).seen state.objects) fields)
    (mades : SharesMade m made names ids ((s.by held).seen state.objects) fields) (induction_ : InductionHeld ((s.by held).seen state.objects) one x) :
    Calls exported (key% "λ (fn λ<Making>, Induction) -> Term" ∈ "rule_made (Making, CaseMade) -> Term") [x] state (ComesBeside world types s held state fun _ objects value => Held objects (m.built ids names one) value) [(variable% "m" ∈ "rule_made (Making, CaseMade) -> Term", .object r)] := by
  obtain ⟨address, b, i, f, y, rfl, there, binders, indices, field, -⟩ := induction_
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  onward recursor_at_goes (state := State.mk _ _ _ _) (by exact h) r_in (by exact shares) (by exact mades)
  rintro c _ ⟨types1, objects1, rfl, since1, h1, -, -, recursor⟩
  straight [part_is (hide_sees (since1.sees there (by nofun)) (by nofun)), List.lookup]
  have binders1 : Each ((s.by held).seen objects1) (Binding ((s.by held).seen objects1)) one.binders b := binders.seen since1.sees fun _ _ is => is.seen since1.sees
  onward variables_goes (state := State.mk _ _ _ _) (by exact h1) (by exact binders1)
  rintro v _ ⟨types2, objects2, rfl, since2, h2, variables_, -⟩
  straight []
  onward Beside.makes_term (state := State.mk _ _ _ _) (by exact h2) fun {seen} sees => apply_all_is seen ((field.held.seen (since1.then since2).sees).seen sees) (variables_.seen sees)
  rintro a _ ⟨types3, objects3, rfl, since3, h3, applied⟩
  have since13 := since1.then (since2.then since3)
  have mades3 := mades.seen since13.sees
  have parameters3 := (shares.seen since13.sees fun is => since13.fits is).parameters
  straight [part_is (hide_sees (since13.sees there (by nofun)) (by nofun)), List.lookup]
  onward shared_goes (state := State.mk _ _ _ _) (by exact h3) r_in (by exact parameters3) (by exact mades3)
  rintro z _ ⟨types4, objects4, rfl, since4, h4, shared_⟩
  straight []
  onward variables_goes (state := State.mk _ _ _ _) (by exact h4) (by exact shared_)
  rintro z' _ ⟨types5, objects5, rfl, since5, h5, shared_variables, -⟩
  have since15 := since13.then (since4.then since5)
  straight [part_is (hide_sees (since15.sees there (by nofun)) (by nofun)), List.lookup]
  onward terms_joined_goes (state := State.mk _ _ _ _) (by exact h5) (by exact shared_variables) (by exact indices.seen since15.sees)
  rintro j _ ⟨types6, objects6, rfl, since6, h6, first⟩
  straight []
  obtain ⟨since7, h7, last⟩ := h6.one_term (applied.seen (since4.then (since5.then since6)).sees)
  onward terms_joined_goes (state := State.mk _ _ _ _) (by exact h7) (by exact first.seen since7.sees) (by exact last)
  rintro l _ ⟨types8, objects8, rfl, since8, h8, all⟩
  have since28 := since2.then (since3.then (since4.then (since5.then (since6.then (since7.then since8)))))
  straight []
  onward Beside.makes_term (state := State.mk _ _ _ _) (by exact h8) fun {seen} sees => apply_all_is seen ((recursor.seen since28.sees).seen sees) (all.seen sees)
  rintro t _ ⟨types9, objects9, rfl, since9, h9, body⟩
  have binders9 : Each ((s.by held).seen objects9) (Binding ((s.by held).seen objects9)) one.binders b := binders1.seen (since28.then since9).sees fun _ _ is => is.seen (since28.then since9).sees
  straight []
  ending lambdas_goes (state := State.mk _ _ _ _) (by exact h9) (by exact body) (by exact binders9)
  rintro value _ ⟨types10, objects10, rfl, since10, h10, made⟩
  exact ⟨types10, objects10, rfl, since1.then (since28.then (since9.then since10)), h10, made⟩
rests_on built_goes
/-- `rule_made`: what the recursor computes to at a case. -/
theorem rule_made_goes {term : Term} {minor : Minor} {x : Value} {state : State} (h : Beside world types s held state.objects) (r_in : (r, .record "Making" fields) ∈ held) (shares : Shares world types s m block counts anywhere ((s.by held).seen state.objects) fields)
    (mades : SharesMade m made names ids ((s.by held).seen state.objects) fields) (case_ : MinorHeld ((s.by held).seen state.objects) (term, minor) x) :
    Calls exported (key% "rule_made (Making, CaseMade) -> Term") [.object r, x] state (ComesBeside world types s held state fun _ objects value => Held objects (m.rule ids names minor) value) := by
  obtain ⟨address, v, f, i, d, p, rfl, there, -, fields_, -, ⟨list, items, rfl, list_there, long, each⟩, premise⟩ := case_
  replace long : items.length = minor.inductions.length := long
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  onward hypotheses_built (depth := 0) (key := key% "λ (fn λ<Making>, Induction) -> Term" ∈ "rule_made (Making, CaseMade) -> Term") (Itemwise minor.inductions fun one objects value => Held objects (m.built ids names one) value) (Itemwise.lasts fun sees is => is.seen sees) (state := State.mk _ _ _ _) (by exact h) (by exact list_there) (by intro place item at_; simp at at_) (by
    rintro out results item types1 ⟨locals, _, _, _⟩ at_ h1 rfl rfl grown sees told
    have few : results.length < minor.inductions.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
    have one_is := List.getElem?_eq_getElem few
    obtain ⟨other, at_other, induction_⟩ := each _ _ one_is
    cases at_.symm.trans at_other
    obtain ⟨more, rfl⟩ := grown
    refine Calls.beside_so (built_goes (state := State.mk _ _ _ _) h1 (List.mem_cons_of_mem _ r_in) (shares.seen sees fun is => is.still (typedBy_later _ _)) (mades.seen sees) (induction_.seen sees)) ?_
    rintro types2 objects2 value _ sees2 made_
    exact told.next (fun sees is => is.seen sees) sees2 one_is made_)
  rintro _ _ ⟨types1, objects1, rfl, since1, h1, out, results, rfl, out_there, count, told⟩
  have hypotheses : AllHeld ((s.by held).seen objects1) (minor.inductions.map (m.built ids names)) (.object out) := told.each _ out_there (by omega) fun _ _ is => is
  have mades1 := mades.seen since1.sees
  have parameters1 := (shares.seen since1.sees fun is => since1.fits is).parameters
  straight []
  onward shared_goes (state := State.mk _ _ _ _) (by exact h1) r_in (by exact parameters1) (by exact mades1)
  rintro z _ ⟨types2, objects2, rfl, since2, h2, shared_⟩
  have since12 := since1.then since2
  have fields2 : Each ((s.by held).seen objects2) (Binding ((s.by held).seen objects2)) minor.fields f := fields_.seen since12.sees fun _ _ is => is.seen since12.sees
  straight [part_is (hide_sees (since12.sees there (by nofun)) (by nofun)), List.lookup]
  onward locals_joined_goes (state := State.mk _ _ _ _) (by exact h2) (by exact shared_) (by exact fields2)
  rintro b _ ⟨types3, objects3, rfl, since3, h3, binders⟩
  have since13 := since12.then since3
  obtain ⟨p, binder, dx, y, rfl, p_there, -, varies⟩ := premise
  have fields3 : Each ((s.by held).seen objects3) (Binding ((s.by held).seen objects3)) minor.fields f := fields2.seen since3.sees fun _ _ is => is.seen since3.sees
  straight [part_is (hide_sees (since13.sees there (by nofun)) (by nofun)), part_is (hide_sees (since13.sees p_there (by nofun)) (by nofun)), List.lookup]
  onward variables_goes (state := State.mk _ _ _ _) (by exact h3) (by exact fields3)
  rintro v _ ⟨types4, objects4, rfl, since4, h4, variables_, -⟩
  straight []
  onward terms_joined_goes (state := State.mk _ _ _ _) (by exact h4) (by exact variables_) (by exact hypotheses.seen (since2.then (since3.then since4)).sees)
  rintro l _ ⟨types5, objects5, rfl, since5, h5, given⟩
  straight []
  onward Beside.makes_term (state := State.mk _ _ _ _) (by exact h5) fun {seen} sees => apply_all_is seen ((varies.held.seen (since13.then (since4.then since5)).sees).seen sees) (given.seen sees)
  rintro t _ ⟨types6, objects6, rfl, since6, h6, body⟩
  have since46 := since4.then (since5.then since6)
  have binders6 : Each ((s.by held).seen objects6) (Binding ((s.by held).seen objects6)) (m.shared ++ minor.fields) b := binders.seen since46.sees fun _ _ is => is.seen since46.sees
  straight []
  ending lambdas_goes (state := State.mk _ _ _ _) (by exact h6) (by exact body) (by exact binders6)
  rintro value _ ⟨types7, objects7, rfl, since7, h7, made⟩
  exact ⟨types7, objects7, rfl, since13.then (since46.then since7), h7, made⟩
rests_on rule_made_goes
end Language.Kernel
