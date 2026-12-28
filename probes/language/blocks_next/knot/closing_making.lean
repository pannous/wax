/- `making`'s last statements: the block's parameters, the motives and the minor premises, each put into the record. -/
import filling
import shared_lists
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
variable {world : World} {types types' : List Term} {s : Site} {block : WrittenBlock} {counts : List Nat} {anywhere : Bool} {found : List (List CaseFound)}

/-- What `making` holds before anything is bound: the block's facts and what stands for its types and cases. -/
structure Gathered (world : World) (types : List Term) (s : Site) (m : Making) (written : WrittenBlock) (counts : List Nat) (anywhere : Bool) (found : List (List CaseFound)) (objects : List Object) (fields : List (String × Value)) : Prop where
  facts : ∃ (f : Nat) (facts : List (String × Value)) (i g h : Value), fields.lookup "facts" = some (.object f) ∧ objects[f]? = some (.record "InductiveFacts" facts) ∧ facts.lookup "indices" = some i ∧ Items objects (counts.map fun (count : Nat) => .int count) i ∧
    facts.lookup "any_motive" = some (.truth anywhere) ∧ facts.lookup "fields" = some g ∧ facts.lookup "recursive" = some h ∧
    Each objects (PlacesHeld objects) (found.map fun cases => cases.map (·.fields)) g ∧ Each objects (Each objects (PlacesHeld objects)) (found.map fun cases => cases.map (·.recursive)) h
  checker : fields.lookup "c" = some (.object s.checker)
  block : ∃ b, fields.lookup "block" = some b ∧ Writes objects written b
  standing : ∃ t, fields.lookup "types" = some t ∧ AllHeld objects m.types t
  cases : ∃ c, fields.lookup "cases_standing" = some c ∧ Each objects (AllHeld objects) m.cases c
  long : m.types.length = written.types.length
  fits : ∀ type ∈ m.types, Fit world types 0 type
  headers : ∀ type ∈ written.types, Fit world types 0 type.type
  standing_fits : ∀ cases ∈ m.cases, ∀ case ∈ cases, Fit world types 0 case
  cases_fit : ∀ type ∈ written.types, ∀ case ∈ type.cases, Fit world types 0 case
theorem Gathered.seen {m : Making} {objects others : List Object} {fields : List (String × Value)} (h : Gathered world types s m block counts anywhere found objects fields) (sees : Sees objects others) (fit : ∀ {term}, Fit world types 0 term → Fit world types' 0 term) : Gathered world types' s m block counts anywhere found others fields := by
  obtain ⟨⟨f, facts, i, g, h, a, b, c, ⟨list, rfl, d⟩, e, a', b', c', d'⟩, checker, ⟨w, w_is, writes⟩, ⟨t, t_is, standing⟩, ⟨z, z_is, cases⟩, long, fits, headers, standing_fits, cases_fit⟩ := h
  exact ⟨⟨f, facts, _, g, h, a, sees b (by nofun), c, ⟨list, rfl, sees d (by nofun)⟩, e, a', b', c'.seen sees fun _ _ is => is.seen sees, d'.seen sees fun _ _ is => is.seen sees fun _ _ is => is.seen sees⟩, checker, ⟨w, w_is, writes.seen sees⟩, ⟨t, t_is, standing.seen sees⟩,
    ⟨z, z_is, cases.seen sees fun _ _ is => is.seen sees⟩, long, fun type among => fit (fits type among), fun type among => fit (headers type among), fun all inside one among => fit (standing_fits all inside one among), fun type inside one among => fit (cases_fit type inside one among)⟩
/-- Another field is put. -/
theorem Gathered.put {m : Making} {objects : List Object} {fields fields' : List (String × Value)} (h : Gathered world types s m block counts anywhere found objects fields)
    (same : ∀ name ∈ ["facts", "c", "block", "types", "cases_standing"], fields'.lookup name = fields.lookup name) : Gathered world types s m block counts anywhere found objects fields' := by
  have facts := same "facts" (by simp); have c := same "c" (by simp); have b := same "block" (by simp); have t := same "types" (by simp); have z := same "cases_standing" (by simp)
  exact ⟨by rw [facts]; exact h.facts, by rw [c]; exact h.checker, by rw [b]; exact h.block, by rw [t]; exact h.standing, by rw [z]; exact h.cases, h.long, h.fits, h.headers, h.standing_fits, h.cases_fit⟩
theorem Gathered.shares {m : Making} {objects : List Object} {fields : List (String × Value)} (h : Gathered world types s m block counts anywhere found objects fields) (parameters : ∃ p, fields.lookup "parameters" = some p ∧ Each objects (Binding objects) m.parameters p)
    (known : ∀ one ∈ m.parameters, Fit world types 0 (.free one.1)) : Shares world types s m block counts anywhere objects fields :=
  let ⟨f, facts, i, _, _, a, b, c, d, e, _⟩ := h.facts; ⟨⟨f, facts, i, a, b, c, d, e⟩, h.checker, h.block, h.standing, parameters, h.long, known, h.fits, h.headers⟩
theorem Gathered.shares_cases {m : Making} {objects : List Object} {fields : List (String × Value)} (h : Gathered world types s m block counts anywhere found objects fields) (motives : ∃ p, fields.lookup "motives" = some p ∧ Each objects (Binding objects) m.motives p)
    (known : ∀ one ∈ m.motives, Fit world types 0 (.free one.1)) : SharesCases world types m block found objects fields :=
  let ⟨f, facts, _, g, i, a, b, _, _, _, c, d, e, e'⟩ := h.facts; ⟨⟨f, facts, g, i, a, b, c, d, e, e'⟩, h.cases, motives, known, h.standing_fits, h.cases_fit⟩
/-- The record and the map of containers change beside the checker. -/
noncomputable def closing (R T : Nat) (p : Nat × Nat × Nat) (fields : List (String × Value)) (keys : List Int) (values slots : List Value) : List (Nat × Object) := (R, .record "Making" fields) :: mapped "map<int, Turned>" T p keys values slots
/-- The checker with these changing. -/
abbrev Site.closes (s : Site) (R T : Nat) (p : Nat × Nat × Nat) : Site := s.with [R, T, p.1, p.2.1, p.2.2]
/-- A field of the record is put beside the checker. -/
theorem making_put (front : List (Nat × Object)) {R T : Nat} {p : Nat × Nat × Nat} {fields : List (String × Value)} {values slots : List Value} {keys : List Int} {objects : List Object} (h : Beside world types s (front ++ closing R T p fields keys values slots) objects) (name : String) (value : Value) :
    Since world types (s.with (front.map (·.1) ++ [R, T, p.1, p.2.1, p.2.2])) objects types (objects.set R (.record "Making" (replaced name value fields))) ∧ Beside world types s (front ++ closing R T p (replaced name value fields) keys values slots) (objects.set R (.record "Making" (replaced name value fields))) :=
  Beside.changes_at front (place := R) (old := .record "Making" fields) (by exact h) (.record "Making" (replaced name value fields)) (by nofun)
rests_on making_put

/-- What `making` binds, one after another: the parameters, a motive for each type, and what is asked for at each case. -/
structure BindersMade (world : World) (types : List Term) (m : Making) (block : WrittenBlock) (counts : List Nat) (level : Level) (found : List (List CaseFound)) (parameters motives : List (Int × Term)) (made : List (List (Term × Minor))) (types' : List Term) : Prop where
  parts : ∃ types1 types2 first rest, block.types[0]? = some first ∧ Entrance world types types1 first.type parameters rest ∧ parameters.length ≤ block.parameters ∧ (parameters.length < block.parameters → ∀ domain body, rest ≠ .pi domain body) ∧ Later (typedBy types) (typedBy types1) ∧
    Chained types1 (MotiveAt world { m with parameters } block counts level) motives types2 ∧ Chained types2 (MinorsAt world { m with parameters, motives } block found) made types'
  motives : motives.length = block.types.length
  minors : made.length = block.types.length
/-- `making`'s last statements. -/
theorem making_closes {depth : Nat} (less : Below world depth) {post : Post} (easy : post.easy) {next : List Value → State → Prop} {m : Making} {first : WrittenType} {written F t R T : Nat} {p : Nat × Nat × Nat} {fields : List (String × Value)} {b : Value} {values slots : List Value} {keys : List Int} {state : State}
    (globals_ : state.globals = s.shared) (h : Beside world types s (closing R T p fields keys values slots) state.objects) (knows : Knows (.object R) (.object F) (.object s.checker) b (.object t) written state) (first_is : block.types[0]? = some first)
    (block_is : fields.lookup "block" = some b) (gathered : Gathered world types s m block counts anywhere found ((s.closes R T p).seen state.objects) fields)
    (goes : ∀ locals types' objects' fields' parameters motives made D, Since world types (s.closes R T p) state.objects types' objects' → Beside world types' s (closing R T p fields' keys values slots) objects' → (∀ name, name ∉ ["parameters", "motives", "cases"] → fields'.lookup name = fields.lookup name) →
      BindersMade world types m block counts (motive_level anywhere) found parameters motives made types' → Shares world types' s { m with parameters, motives } block counts anywhere ((s.closes R T p).seen objects') fields' → SharesCases world types' { m with parameters, motives } block found ((s.closes R T p).seen objects') fields' →
      fields'.lookup "cases" = some D → Each ((s.closes R T p).seen objects') (Each ((s.closes R T p).seen objects') (MinorHeld ((s.closes R T p).seen objects'))) made D → ∀ a b c, next [a, b, c, .object R] ⟨locals, state.globals, objects', state.world⟩) :
    doesAll (checking depth) [sharing_statement% 10, sharing_statement% 11, sharing_statement% 12, sharing_statement% 13] state next post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  have all := fun globals objects world => (show Knows (.object R) (.object F) (.object s.checker) b (.object t) written (State.mk locals globals objects world) from knows)
  have m_is := fun globals objects world => (all globals objects world).1
  have c_is := fun globals objects world => (all globals objects world).2.2.1
  have b_is := fun globals objects world => (all globals objects world).2.2.2.1
  obtain ⟨_, block_is', writes⟩ := id gathered.block
  obtain rfl := Option.some.inj (block_is.symm.trans block_is')
  obtain ⟨B, levels, _, rfl, block_there, Q, families, rfl, families_there, families_long, families_each⟩ := id writes
  obtain ⟨item, item_is, address, name, header, _, rfl, first_there, hx, -⟩ := families_each _ _ first_is
  refine statement_first ?_
  turning [m_is, b_is, c_is, part_is (hide_sees block_there (by nofun)), List.lookup]
  onward written_family_list_item _ (State.mk _ _ _ _) (by exact hide_sees families_there (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  have item_at := item_at (by omega)
  cases item_is.symm.trans item_at
  turning [m_is, b_is, c_is, part_is (hide_sees first_there (by nofun)), part_is (hide_sees block_there (by nofun)), List.lookup]
  onward opened_goes (state := State.mk _ _ _ _) (by exact h) (by exact hx) (gathered.headers _ (List.mem_of_getElem? first_is))
  rintro _ _ ⟨types1, objects1, rfl, since1, h1, parameters, rest, o, l, y, rfl, o_there, entrance, few, ends, binds, -⟩
  turning [part_is (hide_sees o_there (by nofun)), List.lookup, m_is]
  rw [changed_is (h1.is (place := R) (object := .record "Making" fields) (by simp [closing])) _ _ _ rfl]
  obtain ⟨since2, h2⟩ := making_put [] h1 "parameters" l
  generalize objects1.set R (.record "Making" (replaced "parameters" l fields)) = objects2 at since2 h2 ⊢
  have known : ∀ one ∈ parameters, Fit world types1 0 (.free one.1) := fun one among => ⟨_, (entrance.news one among).2⟩
  have gathered2 := ((gathered.seen since1.sees since1.fits).seen since2.sees since2.fits).put (fields' := replaced "parameters" l fields) (by intro name among; rw [lookup_replaced, ite_eq_right]; simp at among; rintro rfl; simp at among)
  have gathered2 : Gathered world types1 s { m with parameters } block counts anywhere found _ _ := ⟨gathered2.facts, gathered2.checker, gathered2.block, gathered2.standing, gathered2.cases, gathered2.long, gathered2.fits, gathered2.headers, gathered2.standing_fits, gathered2.cases_fit⟩
  have shares2 := gathered2.shares ⟨l, by simp [lookup_replaced], binds.seen since2.sees fun _ _ is => is.seen since2.sees⟩ known
  refine ⟨by nofun, ?_⟩
  turning [m_is, b_is, part_is (hide_sees ((since1.then since2).sees block_there (by nofun)) (by nofun)), List.lookup]
  refine (written_family_list_count _ (by exact hide_sees ((since1.then since2).sees families_there (by nofun)) (by nofun)) _).mpr ?_
  turning []
  refine (range_makes _ _ _ _).mpr ?_
  turning []
  onward places_listed h2 families.length _ _ _
  rintro _ _ ⟨types3, objects3, P, rfl, since3, h3, rfl, places_there⟩
  turning [m_is]
  have shares3 := shares2.seen since3.sees since3.fits
  onward all_motives_goes (fields := replaced "parameters" l fields) (state := State.mk _ _ _ _) (by exact h3) (by simp [closing]) (by exact shares3) (by exact places_there)
  rintro q _ ⟨types4, objects4, rfl, since4, h4, motives, motived, motives_long, motives_held⟩
  turning [m_is]
  rw [changed_is (h4.is (place := R) (object := .record "Making" (replaced "parameters" l fields)) (by simp [closing])) _ _ _ rfl]
  obtain ⟨since5, h5⟩ := making_put [] h4 "motives" q
  generalize objects4.set R (.record "Making" (replaced "motives" q (replaced "parameters" l fields))) = objects5 at since5 h5 ⊢
  have since25 := ((since2.then since3).then since4).then since5
  have since15 := since1.then since25
  have motives_known : ∀ one ∈ motives, Fit world types4 0 (.free one.1) := fun one among => by
    obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
    obtain ⟨_, _, -, ⟨-, _, _, _, _, -, -, -, -, -, -, -, typed, -⟩, later⟩ := (motived.each fun step => step.1).2 place _ (List.getElem?_eq_getElem low)
    exact ⟨_, later typed⟩
  have gathered5 := ((gathered.seen since1.sees since1.fits).seen since25.sees since25.fits).put (fields' := replaced "motives" q (replaced "parameters" l fields)) (by intro name among; rw [lookup_replaced, ite_eq_right, lookup_replaced, ite_eq_right]; all_goals (simp at among; rintro rfl; simp at among))
  have gathered5 : Gathered world types4 s { m with parameters, motives } block counts anywhere found _ _ := ⟨gathered5.facts, gathered5.checker, gathered5.block, gathered5.standing, gathered5.cases, gathered5.long, gathered5.fits, gathered5.headers, gathered5.standing_fits, gathered5.cases_fit⟩
  have shares5 := gathered5.shares ⟨l, by simp [lookup_replaced], binds.seen since25.sees fun _ _ is => is.seen since25.sees⟩ fun one among => since25.fits (known one among)
  have cases5 := gathered5.shares_cases ⟨q, by simp [lookup_replaced], motives_held.seen since5.sees fun _ _ is => is.seen since5.sees⟩ motives_known
  refine ⟨by nofun, ?_⟩
  turning [m_is, b_is, part_is (hide_sees (since15.sees block_there (by nofun)) (by nofun)), List.lookup]
  refine (written_family_list_count _ (by exact hide_sees (since15.sees families_there (by nofun)) (by nofun)) _).mpr ?_
  turning []
  refine (range_makes _ _ _ _).mpr ?_
  turning []
  onward places_listed h5 families.length _ _ _
  rintro _ _ ⟨types6, objects6, P', rfl, since6, h6, rfl, places_there'⟩
  turning [m_is, b_is]
  onward all_minors_goes less (fields := replaced "motives" q (replaced "parameters" l fields)) (state := State.mk _ _ _ _) (by exact h6) (by exact globals_) (by simp [closing]) (by exact shares5.seen since6.sees since6.fits) (by exact cases5.seen since6.sees since6.fits) (by exact writes.seen (since15.then since6).sees) (by exact families_long ▸ places_there')
  rintro D _ ⟨types7, objects7, rfl, since7, h7, made, minored, made_long, made_held⟩
  turning [m_is]
  rw [changed_is (h7.is (place := R) (object := .record "Making" (replaced "motives" q (replaced "parameters" l fields))) (by simp [closing])) _ _ _ rfl]
  obtain ⟨since8, h8⟩ := making_put [] h7 "cases" D
  generalize objects7.set R (.record "Making" (replaced "cases" D (replaced "motives" q (replaced "parameters" l fields)))) = objects8 at since8 h8 ⊢
  have since58 := (since6.then since7).then since8
  have gathered8 := (gathered5.seen since58.sees since58.fits).put (fields' := replaced "cases" D (replaced "motives" q (replaced "parameters" l fields))) (by intro name among; rw [lookup_replaced, ite_eq_right]; simp at among; rintro rfl; simp at among)
  refine ⟨by nofun, ?_⟩
  turning [m_is]
  exact goes _ _ _ _ parameters motives made D (since15.then since58) h8 (fun name among => by simp at among; simp [lookup_replaced, among])
    ⟨⟨types1, types4, first, rest, first_is, entrance, few, ends, since1.extends, motived.sooner (since2.then since3).extends, (minored.sooner (since5.then since6).extends).later since8.extends⟩, by omega, by omega⟩
    (gathered8.shares ⟨l, by simp [lookup_replaced], (binds.seen since25.sees fun _ _ is => is.seen since25.sees).seen since58.sees fun _ _ is => is.seen since58.sees⟩ fun one among => (since25.then since58).fits (known one among))
    (gathered8.shares_cases ⟨q, by simp [lookup_replaced], (motives_held.seen since5.sees fun _ _ is => is.seen since5.sees).seen since58.sees fun _ _ is => is.seen since58.sees⟩ fun one among => (since5.then since58).fits (motives_known one among))
    (by simp [lookup_replaced]) (made_held.seen since8.sees fun _ _ is => is.seen since8.sees fun _ _ => MinorHeld.seen since8.sees) _ _ _
rests_on making_closes
end Language.Kernel
