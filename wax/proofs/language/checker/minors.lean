/- What a recursor asks for at a case, as the kernel makes it: the case's fields, a hypothesis for each that holds a type of the block, and the premise. -/
import field_hypotheses
import chains
import new_lists
import projecting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)} {m : Making} {block : WrittenBlock} {counts : List Nat} {anywhere : Bool} {r : Nat} {fields : List (String × Value)} {found : List (List CaseFound)}

list_words induction_list "Induction"
list_words terms_list "list<Term>"
list_maps inductions_made int_list "int" induction_list "Induction" followed
list_maps hypotheses_picked induction_list "Induction" local_list "Local"

/-- What stands at a place counted from 1 in a list read. -/
theorem Each.standing_at {α : Type} {holds : α → Value → Prop} {all : List α} {items : List Value} {place : Nat} {item : Value} (long : items.length = all.length) (each : ∀ (place : Nat) one, all[place]? = some one → ∃ item, items[place]? = some item ∧ holds one item)
    (is : Item items (1 + place) item) : ∃ one, all[place]? = some one ∧ holds one item := by
  have at_ := is.2 (by omega)
  rw [show ((1 : Int) + place - 1).toNat = place by omega] at at_
  have low : place < all.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
  obtain ⟨_, is, held⟩ := each _ _ (List.getElem?_eq_getElem low)
  cases at_.symm.trans is
  exact ⟨_, List.getElem?_eq_getElem low, held⟩
theorem PlacesHeld.standing_at {places : List Nat} {items : List Value} {place : Nat} {item : Value} (are : items = places.map fun (place : Nat) => Value.int place) (is : Item items (1 + place) item) : ∃ one : Nat, places[place]? = some one ∧ item = .int one := by
  have at_ := is.2 (by omega)
  rw [show ((1 : Int) + place - 1).toNat = place by omega, are, List.getElem?_map] at at_
  obtain ⟨one, one_is, rfl⟩ := Option.map_eq_some_iff.mp at_
  exact ⟨one, one_is, rfl⟩

/-- What the record says besides once the motives stand: what the checks found of each case, what stands for it, the motives. -/
structure SharesCases (world : World) (types : List Term) (m : Making) (written : WrittenBlock) (found : List (List CaseFound)) (objects : List Object) (fields : List (String × Value)) : Prop where
  facts : ∃ (f : Nat) (facts : List (String × Value)) (g h : Value), fields.lookup "facts" = some (.object f) ∧ objects[f]? = some (.record "InductiveFacts" facts) ∧ facts.lookup "fields" = some g ∧ facts.lookup "recursive" = some h ∧
    Each objects (PlacesHeld objects) (found.map fun cases => cases.map (·.fields)) g ∧ Each objects (Each objects (PlacesHeld objects)) (found.map fun cases => cases.map (·.recursive)) h
  standing : ∃ c, fields.lookup "cases_standing" = some c ∧ Each objects (AllHeld objects) m.cases c
  motives : ∃ q, fields.lookup "motives" = some q ∧ Each objects (Binding objects) m.motives q
  known : ∀ one ∈ m.motives, Fit world types 0 (.free one.1)
  fits : ∀ cases ∈ m.cases, ∀ case ∈ cases, Fit world types 0 case
  cases : ∀ type ∈ written.types, ∀ case ∈ type.cases, Fit world types 0 case
theorem SharesCases.seen {objects others : List Object} (h : SharesCases world types m block found objects fields) (sees : Sees objects others) (fit : ∀ {term}, Fit world types 0 term → Fit world types' 0 term) : SharesCases world types' m block found others fields := by
  obtain ⟨⟨f, facts, g, h, a, b, c, d, hg, hh⟩, ⟨c', c_is, standing⟩, ⟨q, q_is, motives⟩, known, fits, cases⟩ := h
  exact ⟨⟨f, facts, g, h, a, sees b (by nofun), c, d, hg.seen sees fun _ _ is => is.seen sees, hh.seen sees fun _ _ is => is.seen sees fun _ _ is => is.seen sees⟩, ⟨c', c_is, standing.seen sees fun _ _ is => is.seen sees⟩, ⟨q, q_is, motives.seen sees fun _ _ is => is.seen sees⟩,
    fun one among => fit (known one among), fun all inside one among => fit (fits all inside one among), fun type inside one among => fit (cases type inside one among)⟩

/-- The hypotheses for the fields at these places, one after another. -/
def Hypothesized (world : World) (m : Making) (entered : List (Int × Term)) (places : List Nat) (at_ : Nat) (before after : List Term) (one : Induction) : Prop :=
  Later (typedBy before) (typedBy after) ∧ ∃ place field, places[at_]? = some place ∧ 0 < place ∧ entered[place - 1]? = some field ∧ InductionMade world before m field after one
/-- What is asked for at this case of this type. -/
def MinorMade (world : World) (m : Making) (block : WrittenBlock) (found : List (List CaseFound)) (place at_ : Nat) (types types' : List Term) (made : Term × Minor) : Prop := ∃ type case facts standing types1 types2 rest, block.types[place]? = some type ∧ type.cases[at_]? = some case ∧
  (found.getD place [])[at_]? = some facts ∧ (m.cases.getD place [])[at_]? = some standing ∧ made.1 = standing.applied (variables_of m.parameters ++ variables_of made.2.fields) ∧
  Entrance world types types1 (m.within case) made.2.fields rest ∧ made.2.fields.length ≤ facts.fields ∧ (made.2.fields.length < facts.fields → ∀ domain body, rest ≠ .pi domain body) ∧
  Later (typedBy types) (typedBy types1) ∧ Chained types1 (Hypothesized world m made.2.fields facts.recursive) made.2.inductions types2 ∧ made.2.inductions.length = facts.recursive.length ∧
  made.2.indices = rest.arguments.drop m.parameters.length ∧ Later (typedBy types2) (typedBy types') ∧ typedBy types2 made.2.premise.1 = none ∧ typedBy types' made.2.premise.1 = some made.2.premise.2 ∧ Fit world types' 0 (.free made.2.premise.1) ∧
  made.2.premise.2 = Term.over false (made.2.fields ++ made.2.inductions.map (·.hypothesis)) (m.motive place made.2.indices made.1)
/-- It is read of the kernel's record of it, with the case at the parameters and its fields. -/
def MinorHeld (objects : List Object) (made : Term × Minor) (value : Value) : Prop := ∃ address v f i d p, value = .object address ∧
  objects[address]? = some (.record "CaseMade" [("value", v), ("fields", f), ("indices", i), ("inductions", d), ("minor", p)]) ∧ Held objects made.1 v ∧ Each objects (Binding objects) made.2.fields f ∧ AllHeld objects made.2.indices i ∧
  Each objects (InductionHeld objects) made.2.inductions d ∧ Binding objects made.2.premise p
theorem MinorHeld.seen {objects others : List Object} {made : Term × Minor} {value : Value} (sees : Sees objects others) (h : MinorHeld objects made value) : MinorHeld others made value := by
  obtain ⟨address, v, f, i, d, p, rfl, there, hv, hf, hi, hd, hp⟩ := h
  exact ⟨address, v, f, i, d, p, rfl, sees there (by nofun), hv.seen sees, hf.seen sees fun _ _ is => is.seen sees, hi.seen sees, hd.seen sees fun _ _ is => is.seen sees, hp.seen sees⟩
theorem case_made' (a b c d e : Value) (state : State) (post : Post) : Calls exported (key% "CaseMade (Term, list<Local>, list<Term>, list<Induction>, Local) -> CaseMade") [a, b, c, d, e] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "CaseMade" [("value", a), ("fields", b), ("indices", c), ("inductions", d), ("minor", e)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does

macro "casing_% " : term => `(key% "case_made (Making, int, int) -> CaseMade")
/-- The hypotheses made for a case's fields. -/
theorem inductions_made_goes {depth : Nat} (less : Below world depth) {entered : List (Int × Term)} {places : List Nat} {o : Nat} {l y : Value} {p : Value} {state : State} (h : Beside world types s held state.objects) (globals : state.globals = s.shared) (r_in : (r, .record "Making" fields) ∈ held)
    (shares : Shares world types s m block counts anywhere ((s.by held).seen state.objects) fields) (standing : SharesCases world types m block found ((s.by held).seen state.objects) fields)
    (opened : ((s.by held).seen state.objects)[o]? = some (.record "Opened" [("binders", l), ("rest", y)])) (binds : Each ((s.by held).seen state.objects) (Binding ((s.by held).seen state.objects)) entered l) (typed : ∀ one ∈ entered, typedBy types one.1 = some one.2)
    (placed : PlacesHeld ((s.by held).seen state.objects) places p) :
    Calls (checking depth) (key% "map (list<int>, (int) -> Induction) -> list<Induction>") [p, .function (key% "λ (fn λ<Making, Opened>, int) -> Induction" ∈ "case_made (Making, int, int) -> CaseMade") [(variable% "m" ∈ "case_made (Making, int, int) -> CaseMade", .object r), (variable% "inside" ∈ "case_made (Making, int, int) -> CaseMade", .object o)]] state
      (ComesBeside world types s held state fun types' objects value => ∃ made, Chained types (Hypothesized world m entered places) made types' ∧ made.length = places.length ∧ Each objects (InductionHeld objects) made value) := by
  obtain ⟨list, rfl, listed⟩ := placed
  obtain ⟨b, items, rfl, b_there, long, each⟩ := id binds
  refine Calls.beside_so (inductions_made (depth := depth) (Chains types (Hypothesized world m entered places) InductionHeld) (Chains.lasts (holds := InductionHeld) InductionHeld.seen) (state := state) (by exact h) (by exact listed) Chains.begins ?_) ?_
  · rintro less' low out results item types1 ⟨locals, _, _, _⟩ at_ h1 rfl rfl ⟨more, rfl⟩ sees told
    rw [List.getElem?_map] at at_
    obtain ⟨place, place_is, rfl⟩ := Option.map_eq_some_iff.mp at_
    have grown : Later (typedBy types) (typedBy (types ++ more)) := typedBy_later types more
    have shares1 := shares.seen (types' := types ++ more) sees (Fit.later more)
    have standing1 := standing.seen (types' := types ++ more) sees (Fit.later more)
    obtain ⟨-, -, ⟨q, q_is, motives⟩, known, -, -⟩ := standing1
    refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
    straight [part_is (hide_sees (sees opened (by nofun)) (by nofun)), List.lookup]
    rcases place with _ | place
    · refine Calls.go (local_list_none (State.mk _ _ _ _) (by exact hide_sees (sees b_there (by nofun)) (by nofun))) (by easily) ?_
      rintro _ _ bad; exact bad.elim
    onward local_list_item (((place + 1 : Nat)) : Int) (State.mk _ _ _ _) (by exact hide_sees (sees b_there (by nofun)) (by nofun))
    rintro item _ ⟨rfl, is⟩
    rw [show ((place + 1 : Nat) : Int) = 1 + place by omega] at is
    obtain ⟨field, field_is, bound⟩ := Each.standing_at long each is
    straight []
    ending induction_made_goes (m := m) (less.under (by omega)) (state := State.mk _ _ _ _) (by exact h1) (by exact globals) (by exact List.mem_cons_of_mem _ r_in) (by exact shares1) q_is (by exact motives) known (by exact bound.seen sees) (grown (typed _ (List.mem_of_getElem? field_is)))
    rintro value _ ⟨types2, objects2, rfl, since2, h2, one, made, is_⟩
    exact ⟨types2, objects2, rfl, since2, h2, Chains.next (holds := InductionHeld) InductionHeld.seen told since2.sees ⟨since2.extends, _, field, place_is, by omega, field_is, made⟩ is_⟩
  · rintro types1 objects1 value _ _ ⟨out, results, rfl, there1, long1, told⟩
    obtain ⟨made, chain, long2, held_⟩ := told.made there1
    exact ⟨made, chain, by simp at long1; omega, held_⟩
rests_on inductions_made_goes
/-- The hypotheses' binders. -/
theorem hypotheses_picked_goes {made : List Induction} {d : Value} {state : State} (h : Beside world types s held state.objects) (inductions : Each ((s.by held).seen state.objects) (InductionHeld ((s.by held).seen state.objects)) made d) :
    Calls exported (key% "map (list<Induction>, (Induction) -> Local) -> list<Local>") [d, .function (key% "λ (fn λ, Induction) -> Local" ∈ "case_made (Making, int, int) -> CaseMade") []] state
      (ComesBeside world types s held state fun _ objects value => Each objects (Binding objects) (made.map (·.hypothesis)) value) := by
  obtain ⟨list, items, rfl, there, long, each⟩ := inductions
  refine Calls.beside_so (hypotheses_picked (depth := 0) (Itemwise made fun one objects value => Binding objects one.hypothesis value) (Itemwise.lasts fun sees is => is.seen sees) (state := state) h there (by intro place item at_; simp at at_) ?_) ?_
  · rintro out results item types1 ⟨locals, _, _, _⟩ at_ h1 rfl rfl grown sees told
    have few : results.length < made.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
    have one_is := List.getElem?_eq_getElem few
    obtain ⟨other, at_other, address, b, i, f, v, rfl, there1, -, -, -, bound⟩ := each _ _ one_is
    cases at_.symm.trans at_other
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is (hide_sees (sees there1 (by nofun)) (by nofun)), List.lookup]
    exact ⟨types1, .here h1.stands, h1, told.next (fun sees is => is.seen sees) (fun is _ => is) one_is (bound.seen sees)⟩
  · rintro types1 objects1 value _ _ ⟨out, results, rfl, there1, long1, told⟩
    exact told.each (·.hypothesis) there1 (by omega) fun _ _ is => is
rests_on hypotheses_picked_goes

/-- `case_made`. -/
theorem case_made_goes {depth : Nat} (less : Below world depth) {place at_ : Nat} {state : State} (h : Beside world types s held state.objects) (globals : state.globals = s.shared) (r_in : (r, .record "Making" fields) ∈ held)
    (shares : Shares world types s m block counts anywhere ((s.by held).seen state.objects) fields) (cased : SharesCases world types m block found ((s.by held).seen state.objects) fields) :
    Calls (checking depth) (key% "case_made (Making, int, int) -> CaseMade") [.object r, .int (1 + place), .int (1 + at_)] state (ComesBeside world types s held state fun types' objects value => ∃ made, MinorMade world m block found place at_ types types' made ∧ MinorHeld objects made value) := by
  have named : ∃ name, Gives exported (key% "MINOR () -> text") [] (.text name) := ⟨"minor", by word_does []⟩
  obtain ⟨name, named⟩ := named
  obtain ⟨-, c_is, ⟨w, w_is, writes⟩, -, ⟨p, p_is, bounds⟩, -, known, -, -⟩ := id shares
  obtain ⟨⟨f, facts, _, _, f_is, f_there, g_is, h_is, ⟨g, gs, rfl, g_there, g_long, g_each⟩, ⟨h', hs, rfl, h_there, h_long, h_each⟩⟩, ⟨_, z_is, z, zs, rfl, z_there, z_long, z_each⟩, ⟨q, q_is, motives⟩, motives_known, standing_fits, cases_fit⟩ := id cased
  obtain ⟨b, levels, _, rfl, b_there, l, items, rfl, l_there, long, each⟩ := writes
  obtain ⟨p', ps, rfl, p_there, p_long, -⟩ := id bounds
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is (h.is r_in), w_is, part_is (hide_sees b_there (by nofun)), List.lookup]
  onward written_family_list_item _ (State.mk _ _ _ _) (by exact hide_sees l_there (by nofun))
  rintro item _ ⟨rfl, is⟩
  obtain ⟨type, type_is, address, _, x, _, rfl, there, hx, a, as, rfl, a_there, a_long, a_each⟩ := Each.standing_at long each is
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  onward written_list_item _ (State.mk _ _ _ _) (by exact hide_sees a_there (by nofun))
  rintro item _ ⟨rfl, is⟩
  obtain ⟨case, case_is, address', _, y, rfl, there', hy⟩ := Each.standing_at a_long a_each is
  have case_fits : Fit world types 0 case := cases_fit type (List.mem_of_getElem? type_is) case (List.mem_of_getElem? case_is)
  straight [part_is (h.is r_in), c_is, part_is (hide_sees there' (by nofun)), List.lookup]
  onward with_parameters_goes (m := m) (state := State.mk _ _ _ _) (by exact h) (by exact r_in) p_is (by exact bounds) (by exact hy)
  rintro x' _ ⟨types1, objects1, rfl, since1, h1, hx'⟩
  straight [part_is (h1.is r_in), f_is, part_is (hide_sees (since1.sees f_there (by nofun)) (by nofun)), g_is]
  onward places_list_item _ (State.mk _ _ _ _) (by exact hide_sees (since1.sees g_there (by nofun)) (by nofun))
  rintro item _ ⟨rfl, is⟩
  obtain ⟨_, found_is, g1, rfl, g1_there⟩ := Each.standing_at g_long g_each is
  rw [List.getElem?_map] at found_is
  obtain ⟨tally, tally_is, rfl⟩ := Option.map_eq_some_iff.mp found_is
  straight []
  onward int_list_item _ (State.mk _ _ _ _) (by exact hide_sees (since1.sees g1_there (by nofun)) (by nofun))
  rintro item _ ⟨rfl, is⟩
  obtain ⟨_, many_is, rfl⟩ := PlacesHeld.standing_at rfl is
  rw [List.getElem?_map] at many_is
  obtain ⟨fact, fact_is, rfl⟩ := Option.map_eq_some_iff.mp many_is
  straight []
  onward opened_goes (state := State.mk _ _ _ _) (by exact h1) (by exact hx') (since1.fits (Making.within_fit known case_fits))
  rintro _ _ ⟨types2, objects2, rfl, since2, h2, entered, rest, o, l', y', rfl, opened, entrance, few, ends, binds, hrest⟩
  have since02 := since1.then since2
  have shares2 := shares.seen since02.sees since02.fits
  have cased2 := cased.seen since02.sees since02.fits
  straight [part_is (h2.is r_in), f_is, part_is (hide_sees (since02.sees f_there (by nofun)) (by nofun)), h_is]
  onward tally_list_item _ (State.mk _ _ _ _) (by exact hide_sees (since02.sees h_there (by nofun)) (by nofun))
  rintro item _ ⟨rfl, is⟩
  obtain ⟨_, found_is', h1', hs1, rfl, h1_there, h1_long, h1_each⟩ := Each.standing_at h_long h_each is
  rw [List.getElem?_map, tally_is] at found_is'
  cases found_is'
  straight []
  onward places_list_item _ (State.mk _ _ _ _) (by exact hide_sees (since02.sees h1_there (by nofun)) (by nofun))
  rintro places _ ⟨rfl, is⟩
  obtain ⟨_, fact_is', placed⟩ := Each.standing_at h1_long h1_each is
  rw [List.getElem?_map, fact_is] at fact_is'
  cases fact_is'
  straight []
  onward inductions_made_goes (less.under (by omega)) (state := State.mk _ _ _ _) (by exact h2) (by exact globals) (by exact r_in) (by exact shares2) (by exact cased2) (by exact opened) (by exact binds) (fun one among => (entrance.news one among).2) (by exact placed.seen since02.sees)
  rintro d _ ⟨types3, objects3, rfl, since3, h3, made, chain, made_long, inductions⟩
  have since03 := since02.then since3
  have opened3 := since3.sees opened (by nofun)
  straight [part_is (h3.is r_in), z_is]
  onward terms_list_item _ (State.mk _ _ _ _) (by exact hide_sees (since03.sees z_there (by nofun)) (by nofun))
  rintro item _ ⟨rfl, is⟩
  obtain ⟨stands_, stands_is, z1, zs1, rfl, z1_there, z1_long, z1_each⟩ := Each.standing_at z_long z_each is
  straight []
  onward term_list_item _ (State.mk _ _ _ _) (by exact hide_sees (since03.sees z1_there (by nofun)) (by nofun))
  rintro item _ ⟨rfl, is⟩
  obtain ⟨standing, standing_is, hstanding⟩ := Each.standing_at z1_long z1_each is
  straight [part_is (h3.is r_in), p_is]
  onward variables_goes (state := State.mk _ _ _ _) (by exact h3) (by exact bounds.seen since03.sees fun _ _ is => is.seen since03.sees)
  rintro v1 _ ⟨types4, objects4, rfl, since4, h4, hv1, -⟩
  have since24 := since3.then since4
  straight [part_is (hide_sees (since24.sees opened (by nofun)) (by nofun)), List.lookup]
  onward variables_goes (state := State.mk _ _ _ _) (by exact h4) (by exact binds.seen since24.sees fun _ _ is => is.seen since24.sees)
  rintro v2 _ ⟨types5, objects5, rfl, since5, h5, hv2, -⟩
  straight []
  onward terms_joined_goes (state := State.mk _ _ _ _) (by exact h5) (by exact hv1.seen since5.sees) (by exact hv2)
  rintro v3 _ ⟨types6, objects6, rfl, since6, h6, hv3⟩
  have since36 := since4.then (since5.then since6)
  straight []
  onward Beside.makes_term (state := State.mk _ _ _ _) (by exact h6) fun {seen} sees => apply_all_is seen ((hstanding.seen (since03.then since36).sees).seen sees) (hv3.seen sees)
  rintro v _ ⟨types7, objects7, rfl, since7, h7, hv⟩
  have since37 := since36.then since7
  have since27 := since3.then since37
  straight [part_is (hide_sees (since27.sees opened (by nofun)) (by nofun)), List.lookup]
  onward h7.goes (state := State.mk _ _ _ _) fun places stands sees => arguments_comes stands ((hrest.seen since27.sees).seen sees)
  rintro a1 _ ⟨types8, objects8, rfl, since8, h8, ha1⟩
  have since08 := since02.then (since27.then since8)
  straight [part_is (h8.is r_in), p_is]
  refine (local_list_count _ (by exact hide_sees (since08.sees p_there (by nofun)) (by nofun)) _).mpr ?_
  rw [p_long]
  straight []
  onward h8.goes (state := State.mk _ _ _ _) fun places stands sees => stands.makes (dropped_any (state := (State.mk _ _ _ _).hiding (s.with places).own) m.parameters.length (ha1.seen sees)) fun sees held => held.seen sees
  rintro i _ ⟨types9, objects9, rfl, since9, h9, hi⟩
  have since39 := since37.then (since8.then since9)
  straight []
  onward hypotheses_picked_goes (state := State.mk _ _ _ _) (by exact h9) (by exact inductions.seen since39.sees fun _ _ is => is.seen since39.sees)
  rintro e _ ⟨types10, objects10, rfl, since10, h10, he⟩
  have since310 := since39.then since10
  have since210 := since3.then since310
  straight [part_is (hide_sees (since210.sees opened (by nofun)) (by nofun)), List.lookup]
  onward locals_joined_goes (state := State.mk _ _ _ _) (by exact h10) (by exact binds.seen since210.sees fun _ _ is => is.seen since210.sees) (by exact he)
  rintro j _ ⟨types11, objects11, rfl, since11, h11, hj⟩
  have since711 := since8.then (since9.then (since10.then since11))
  have since011 := since03.then (since37.then since711)
  straight []
  onward motive_applied_goes (m := m) (state := State.mk _ _ _ _) (by exact h11) (by exact r_in) q_is (by exact motives.seen since011.sees fun _ _ is => is.seen since011.sees) (by exact hi.seen (since10.then since11).sees) (by exact hv.seen since711.sees)
  rintro z' _ ⟨types12, objects12, rfl, since12, h12, low, hz⟩
  straight []
  onward pis_goes (state := State.mk _ _ _ _) (by exact h12) (by exact hz) (by exact hj.seen since12.sees fun _ _ is => is.seen since12.sees)
  rintro u _ ⟨types13, objects13, rfl, since13, h13, hu⟩
  have since313 := since310.then (since11.then (since12.then since13))
  have since213 := since3.then since313
  have since013 := since02.then since213
  have grows : ∀ {place t t' one}, Hypothesized world m entered fact.recursive place t t' one → Later (typedBy t) (typedBy t') := fun is => is.1
  have premise_fits : Fit world types13 0 (Term.over false (entered ++ made.map (·.hypothesis)) (m.motive place (rest.arguments.drop m.parameters.length) (standing.applied (variables_of m.parameters ++ variables_of entered)))) := by
    refine Fit.over (fun one among => ?_) (Fit.applied (fun value among => ?_) (variables_fit (fun one among => since013.fits (motives_known one among)) _ (by
      have low' : place < (variables_of m.motives).length := by simpa [variables_of] using low
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem low']; exact List.getElem_mem low')))
    · refine h13.stands.checking.supposed_fits (id := one.1) ?_
      rcases List.mem_append.mp among with among | among
      · exact since213.extends (entrance.news one among).2
      · obtain ⟨induction, inside, rfl⟩ := List.mem_map.mp among
        obtain ⟨nth, nth_is⟩ := List.getElem?_of_mem inside
        obtain ⟨_, _, _, ⟨_, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, known_, _⟩⟩, last⟩ := (chain.each grows).2 nth induction nth_is
        exact since313.extends (last known_)
    · rcases List.mem_append.mp among with among | among
      · exact since213.fits ((Term.heads rest entrance.fits).2 value (List.mem_of_mem_drop among))
      · obtain rfl := List.mem_singleton.mp among
        refine Fit.applied (fun value among => ?_) (since013.fits (standing_fits _ (List.mem_of_getElem? stands_is) _ (List.mem_of_getElem? standing_is)))
        rcases List.mem_append.mp among with among | among
        · exact since013.fits (variables_fit known value among)
        · exact since213.fits (variables_fit (fun one among => ⟨_, (entrance.news one among).2⟩) value among)
  straight [part_is (h13.is r_in), c_is, ↓named.calls, part_is (hide_sees (since213.sees opened (by nofun)) (by nofun)), List.lookup]
  onward Beside.enters_local name (state := State.mk _ _ _ _) (by exact h13) (by exact hu) premise_fits
  rintro value _ ⟨types14, objects14, rfl, since14, h14, key, new, bound14, free14, known14, -⟩
  straight [↓case_made']
  obtain ⟨since15, h15⟩ := h14.makes [.record "CaseMade" [("value", v), ("fields", l'), ("indices", i), ("inductions", d), ("minor", value)]]
  have since1415 := since14.then since15
  have since315 := since313.then since1415
  have since215 := since3.then since315
  refine ⟨types14, since013.then since1415, h15, standing.applied (variables_of m.parameters ++ variables_of entered), ⟨entered, rest.arguments.drop m.parameters.length, made, (key, _)⟩,
    ⟨type, case, fact, standing, types2, types3, rest, type_is, case_is, by rw [List.getD_eq_getElem?_getD, tally_is]; exact fact_is, by rw [List.getD_eq_getElem?_getD, stands_is]; exact standing_is, rfl,
      ⟨entrance.opens, entrance.apart, fun one among => ⟨since1.before (entrance.news one among).1, (entrance.news one among).2⟩, entrance.fits⟩, few, ends, since02.extends, chain, made_long, rfl, since315.extends, since313.before new, known14, free14, rfl⟩,
    _, v, l', i, d, value, rfl, h14.stands.sees_new (Nat.le_refl _) (by simp), hv.seen (since711.then (since12.then (since13.then since1415))).sees, binds.seen since215.sees fun _ _ is => is.seen since215.sees, hi.seen (since10.then (since11.then (since12.then (since13.then since1415)))).sees, inductions.seen since315.sees fun _ _ is => is.seen since315.sees, bound14.seen since15.sees⟩
rests_on case_made_goes
end Language.Kernel
