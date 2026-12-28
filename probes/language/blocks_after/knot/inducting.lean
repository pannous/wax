/- The checks of a block as a whole, the kernel's `inductive_checked`: what it lets in is licensed, and its record says what was found. -/
import supposing
import headed_block
import facts_told
import licensed_plain
import licensing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {written : WrittenBlock} {state : State} {post : Post} {keys : List Int} {items : List Value} {names : List String} {constants : List Term} {w e levels : Value} {own : Nat → Bool}

/-- The next statement, after one that gave this value. -/
theorem statement_next {program : Program} {statement : Form} {statements : List Form} {now : State} {value : Value} {next : Value → List Value → State → Prop} {post other : Post}
    (h : does program statement now (.onValue (fun one state => doesAll program statements state (fun values => next value (one :: values)) post) post)) : Post.onValue (fun value state => doesAll program (statement :: statements) state (next value) post) other (.value value) now :=
  statement_first h
theorem levels_told (easy : post.easy) (w_is : state.read (judging% "written") = some w) (levelled : Levelled state.objects levels w) (named : Items state.objects (names.map .text) levels)
    (goes : ∀ more value, names.Nodup → post (.value value) { state with objects := state.objects ++ more }) : does (checking depth) (judging_statement% 0) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  obtain ⟨address, fields, rfl, there, levels_is⟩ := levelled
  turning [w_is, part_is there, levels_is]
  refine Calls.passes (levels_distinct_is (State.mk _ _ _ _) (by exact named)) easy ?_
  rintro value _ ⟨⟨more, rfl⟩, apart⟩
  exact goes more value apart
theorem checker_told (easy : post.easy) (e_is : state.read (judging% "e") = some e) (w_is : state.read (judging% "written") = some w) (ready : Ready world own e state.globals state.objects) (levelled : Levelled (hide own state.objects) levels w) (named : Items (hide own state.objects) (names.map .text) levels)
    (goes : ∀ (s : Site) objects', Sees (hide own state.objects) ((s.by []).seen objects') → Beside world [] s [] objects' → state.globals = s.shared → (∀ address object, own address = true → state.objects[address]? = some object → (address, object) ∈ s.outside) → s.names = names → post (.value (.object s.checker)) (({ state with objects := objects' } : State).write (judging% "c") (.object s.checker))) :
    does (checking depth) (judging_statement% 1) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  obtain ⟨address, fields, rfl, there, levels_is⟩ := levelled
  turning [e_is, w_is, part_is (hide_sees there (by nofun)), levels_is]
  onward (checker_comes (state := State.mk _ _ _ _) (by exact ready) (by exact named))
  rintro _ _ ⟨s, more, rfl, -, named_, shares, rfl, stands, sees, outside⟩
  turning []
  exact goes s _ (Sees.then sees (Site.with_sees (places := s.beside) (fewer := []) (by simp))) (.nothing (Stands.with_fewer (places := s.beside) stands (by simp) (by simp))) shares.symm outside named_
rests_on levels_told
rests_on checker_told

/-! ### What stands between the statements -/

theorem WrittenBlock.over_type {type : WrittenType} (among : type ∈ (written.over keys).types) : ∃ type' ∈ written.types, type.type = type'.type ∧ ∀ case ∈ type.cases, ∃ case' ∈ type'.cases, case = written.given case' (keys.map .free) := by
  obtain ⟨type', here, rfl⟩ := List.mem_map.mp among
  exact ⟨type', here, rfl, fun case among => let ⟨case', here, is⟩ := List.mem_map.mp among; ⟨case', here, is.symm⟩⟩
theorem StandIns.typed {before : List Term} {objects : List Object} (h : StandIns before types written keys items objects) : ∀ key ∈ keys, ∃ type, typedBy types key = some type := fun key among =>
  let ⟨place, is⟩ := List.getElem?_of_mem among; let ⟨_, type, _, known⟩ := h.stood.2 place key is; ⟨_, known⟩
/-- A closed case over the variables names no others. -/
theorem StandIns.cases_known {before : List Term} {objects : List Object} (h : StandIns before types written keys items objects) (whole : ∀ type ∈ written.types, Sealed world names types' type) : ∀ type ∈ (written.over keys).types, ∀ case ∈ type.cases, case.Known types := by
  rintro type among case among' id is
  obtain ⟨type', type_in, -, cases_⟩ := WrittenBlock.over_type among
  obtain ⟨case', case_in, rfl⟩ := cases_ case among'
  rcases frees_placed_all is with is | ⟨value, among, is⟩
  · obtain ⟨_, is⟩ := closed_known ((whole type' type_in).2.2.2.2.2 case' case_in).2 id (frees_under is); simp [typedBy] at is
  · obtain ⟨key, key_in, rfl⟩ := List.mem_map.mp among
    obtain rfl : id = key := by simpa [Term.frees] using is
    exact h.typed id key_in
/-- What a term names with values put in, it names or one of them does. -/
theorem Term.named_placed {values : List Term} {part : Int × Nat} {term : Term} : ∀ {depth}, part ∈ (term.placed values depth).named → part ∈ term.named ∨ ∃ value ∈ values, part ∈ value.named := by
  induction term with
  | bound index =>
    intro depth is
    simp only [Term.placed] at is
    split at is
    · exact .inl is
    · split at is
      · rcases found : values[values.length - 1 - (index - depth)]? with _ | value
        · rw [found] at is; simp [Term.named] at is
        · rw [found] at is; exact .inr ⟨value, List.mem_of_getElem? found, is⟩
      · simp [Term.named] at is
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro depth is; simp only [Term.placed, Term.named, List.mem_append] at is ⊢; exact is.elim (fun is => (ih is).imp_left .inl) fun is => (jh is).imp_left .inr
  | letIn _ _ _ ih jh kh => intro depth is; simp only [Term.placed, Term.named, List.mem_append] at is ⊢; exact is.elim (·.elim (fun is => (ih is).imp_left fun is => .inl (.inl is)) fun is => (jh is).imp_left fun is => .inl (.inr is)) fun is => (kh is).imp_left .inr
  | projection _ _ _ ih => exact fun is => ih is
  | _ => exact fun is => .inl is
/-- What a founded function type is opened to is founded: the type of each variable, and the rest. -/
theorem Opens.founded {hypotheses : Hypotheses} {term rest : Term} {entered : List (Int × Term)} (h : Opens hypotheses term entered rest) : term.Founded world → (∀ one ∈ entered, one.2.Founded world) ∧ rest.Founded world := by
  induction h with
  | rest => exact fun founded => ⟨by simp, founded⟩
  | binder _ _ _ ih =>
    intro founded
    obtain ⟨each, last⟩ := ih fun part is => (Term.named_placed is).elim (fun is => founded part (by simp [Term.named, is])) fun ⟨value, among, is⟩ => by simp at among; subst among; simp [Term.named] at is
    exact ⟨fun one among => (List.mem_cons.mp among).elim (fun is => is ▸ fun part is => founded part (by simp [Term.named, is])) (each one), last⟩
/-- The nesting before any type is added. -/
theorem StandIns.begins {before between : List Term} {objects others : List Object} {held : List (Nat × Object)} {header rest : Term} {entered : List (Int × Term)} (h : StandIns before types written keys items others) (beside : Beside world types s held objects)
    (entrance : Entrance world between types header entered rest) (founded : header.Founded world) (filled : 0 < (written.over keys).types.length) : (Nesting.mk entered keys []).Stood world types (written.over keys) [] 0 where
  parameters := fun one among => have is := (entrance.news one among).2; ⟨is, (beside.stands.checking.supposed_fits is).solid ((entrance.opens.founded founded).1 one among)⟩
  long := by simpa [WrittenBlock.over, WrittenBlock.turned] using h.count
  filled := filled
  headers := fun place key at_ => by
    obtain ⟨-, type, is, known⟩ := h.stood.2 place key at_
    exact ⟨type.turned _, by simp only [WrittenBlock.over, WrittenBlock.turned, List.getElem?_map, is]; rfl, known⟩
  count := rfl
  contains := by simp
  raw := fun one _ key _ is => by simp at is
  copies := by simp
  fits := by simp
  apart := by simpa [Nesting.keys] using h.stood.1
rests_on StandIns.begins

/-! ### What is let in, and what is told of it -/

/-- The block made plain, each case closed over a variable for each type. -/
def Nesting.closing (nesting : Nesting) (parameters : Nat) (all : List WrittenType) : WrittenBlock := (WrittenBlock.mk parameters all).turned (Term.over false ((WrittenBlock.mk parameters all).entered nesting.keys))
/-- What stands where a block is let in: no level is named twice; each header is a closed type and each case, over a variable for each type, a type; made plain, with a type added for each container, it is licensed. -/
structure Inducted (world : World) (names : List String) (written : WrittenBlock) (types : List Term) (nesting : Nesting) (made plain : List WrittenType) (frame : Frame) (found : List (List CaseFound)) (taken : Taken) : Prop where
  distinct : names.Nodup
  whole : ∀ type ∈ written.types, Sealed world names types type
  typing : ∀ type ∈ (written.over nesting.types).types, ∀ case ∈ type.cases, Typing world names types case
  unwound : ∃ before, Unwound world before ⟨nesting.parameters, nesting.types, []⟩ nesting (written.over nesting.types) made plain types
  framed : frame.types = nesting.keys ∧ frame.parameters = nesting.parameters.map (·.1)
  licensed : LicensedBlock world (nesting.closing written.parameters (made ++ plain)) frame found taken
  opened : ∃ first rest, (written.over nesting.types).types[0]? = some first ∧ Opens (typedBy types) first.type nesting.parameters rest
/-- How its record reads: the block at its constants, the block made plain, the containers it stands for, and what the checks found. None of these is the record itself, whose cases are written once their ids are known. -/
def Inducts (objects : List Object) (levels k : Value) (written : WrittenBlock) (constants : List Term) (nesting : Nesting) (made plain : List WrittenType) (frame : Frame) (found : List (List CaseFound)) (taken : Taken) (ids value : Value) : Prop :=
  ∃ address fields a c d i g h, value = .object address ∧ objects[address]? = some (.record "InductiveFacts" fields) ∧ (∀ one ∈ [("block", a), ("types", k), ("plain", c), ("nested", d), ("level", frame.level.held), ("indices", i), ("fields", g), ("recursive", h),
      ("any_motive", .truth taken.anywhere), ("structure", .truth taken.plain), ("k", .truth taken.k), ("cases", ids)], fields.lookup one.1 = some one.2) ∧
    ∃ others, others = hide (· == address) objects ∧ Writes others (written.turned (written.given · constants)) a ∧ Levelled others levels a ∧ Writes others (nesting.closing written.parameters (made ++ plain)) c ∧ Levelled others levels c ∧
    AllHeld others ((nesting.added.map fun one => Term.over true nesting.parameters one.2).map (Term.instead (nesting.keys.zip constants))) d ∧ Items others (frame.indices.map fun (count : Nat) => .int count) i ∧
    Each others (PlacesHeld others) (found.map fun cases => cases.map (·.fields)) g ∧ Each others (Each others (PlacesHeld others)) (found.map fun cases => cases.map (·.recursive)) h

theorem finds_seen {objects others : List Object} {found : List (List CaseFound)} {value : Value} (sees : Sees objects others) (h : Each objects (Each objects (FindsCase objects)) found value) : Each others (Each others (FindsCase others)) found value :=
  h.seen sees fun _ _ h => h.seen sees fun _ _ h => h.seen sees

/-- `inductive_checked`. -/
theorem inductive_checked_goes (whole : world.Whole) (owned : world.Owned) (depth : Nat) {k : Value} (ready : Ready world own e state.globals state.objects) (writes : Writes (hide own state.objects) written w) (levelled : Levelled (hide own state.objects) levels w) (named : Items (hide own state.objects) (names.map .text) levels)
    (constants_ : AllHeld (hide own state.objects) constants k) (closed : ∀ one ∈ constants, one.loose = 0) (long : constants.length = written.types.length) :
    Calls (checking depth) (key% "inductive_checked (Environment, InductiveBlock, list<Term>) -> InductiveFacts") [e, w, k] state (Right fun value after => ∃ objects', after = { state with objects := objects' } ∧ Sees state.objects objects' ∧ Sees (hide own state.objects) (hide own objects') ∧
      ∃ types nesting made plain frame found taken, Inducted world names written types nesting made plain frame found taken ∧ (∃ ids, Inducts (hide own objects') levels k written constants nesting made plain frame found taken ids value) ∧ ∀ address object, value = .object address → (hide own state.objects)[address]? = some object → object = .hidden) := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  refine Calls.right (function := function% "inductive_checked (Environment, InductiveBlock, list<Term>) -> InductiveFacts") (by known) (by known) (by rfl) fun depth _ => block_starts ?_
  refine statement_first (levels_told (w := w) (by easily) (by reads) (by exact levelled.seen hide_sees) (by exact named.seen hide_sees) fun more1 _ apart => ?_)
  have more1_ : Sees (hide own objects) (hide own (objects ++ more1)) := hide_grows ready.old more1
  refine statement_next (checker_told (e := e) (w := w) (by easily) (by reads) (by reads) (by exact ready.more more1) (by exact levelled.seen more1_) (by exact named.seen more1_) fun s objects1 sees1 h1 shares outside named_ => ?_)
  subst named_
  replace outside : ∀ address object, own address = true → objects[address]? = some object → (address, object) ∈ s.outside := fun address object is there => outside address object is (kept more1 there)
  have owns : ∀ address, own address = true → (s.by []).own address = true := fun address is => let ⟨object, there, _⟩ := ready.stand address is
    Site.own_is.mpr ((s.by []).naming_owned (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (f := (·.1)) (outside address object is there)))))
  replace sees1 : Sees (hide own objects) ((s.by []).seen objects1) := Sees.then more1_ sees1
  refine statement_next (written_sealed (k := k) whole _ (by easily) h1 shares ⟨by reads, by reads, by reads⟩ (writes.seen sees1) fun locals2 types2 objects2 since2 h2 sealed2 carries2 => ?_)
  have sees2 : Sees _ _ := Sees.then sees1 since2.sees
  refine statement_next (types_supposed (by easily) h2 carries2.1 carries2.2.1 (writes.seen sees2) (fun type among => (sealed2 type among).2.2.2.1) fun types3 objects3 T keys items since3 h3 sees3 supposed3 => ?_)
  replace sees3 : Sees _ _ := Sees.then sees2 sees3
  refine statement_next (block_given (by easily) h3 (by carried carries2.2.1) (by carried rfl) (writes.seen sees3) supposed3 fun types4 objects4 v since4 h4 writes4 levelled4 => ?_)
  have sees4 : Sees _ _ := Sees.then sees3 since4.sees
  replace levelled4 := levelled4 levels (levelled.seen sees3)
  have supposed4 := supposed3.later since4.extends since4.sees
  refine statement_next (cases_typed (t := .object T) (v := v) whole _ (by easily) h4 shares ⟨⟨by carried carries2.1, by carried carries2.2.1, by carried carries2.2.2⟩, by carried rfl, by carried rfl⟩ writes4 (supposed4.cases_known sealed2) fun locals5 types5 objects5 since5 h5 typing5 holds5 => ?_)
  have sees5 : Sees _ _ := Sees.then sees4 since5.sees
  have supposed5 := supposed4.later since5.extends since5.sees
  have sealed5 := fun type among => ((((sealed2 type among).later since3).later since4).later since5)
  have fits5 : ∀ type ∈ (written.over keys).types, (familyKind world).fits types5 type := fun type among =>
    ⟨by obtain ⟨type', among, is, -⟩ := WrittenBlock.over_type among; rw [is]; exact (sealed5 type' among).2.2.2.1.solid (let ⟨_, _, ranks, _⟩ := (sealed5 type' among).2.2.1; ranks.founded), fun case among' => (typing5 type among case among').2.1.solid (let ⟨_, _, ranks, _⟩ := (typing5 type among case among').1; ranks.founded)⟩
  refine statement_next (parameters_made _ (by easily) h5 holds5.1.1 holds5.2.2 (writes4.seen since5.sees) (fun type among => (fits5 type among).1.fit) fun types6 objects6 p first entered rest since6 h6 first_is entrance long6 params6 => ?_)
  have supposed6 := supposed5.later since6.extends since6.sees
  refine statement_next (plain_made (T := T) (v := v) (p := p) whole owned _ (by easily) (parameters := entered) h6 (by carried holds5.1.1) (by carried holds5.2.2) (by carried rfl) (by carried holds5.2.1) ((writes4.seen since5.sees).seen since6.sees) params6 supposed6.long supposed6.each
    (supposed6.begins h6 entrance (fits5 _ (List.mem_of_getElem? first_is)).1.founded (List.getElem?_eq_some_iff.mp first_is).1) (fun type among => (fits5 type among).imp since6.solid fun fits case among => since6.solid (fits case among)) fun types7 objects7 nesting made plain value7 since7 h7 unwound7 unwinds7 => ?_)
  obtain ⟨more, rfl, -⟩ := id unwound7.grows
  obtain ⟨q, b7, nested, nested_items, rfl, plain_there7, writes7, levelled7, types_held7, nested_there7, nested_long, nested_each⟩ := unwinds7
  replace writes7 : Writes _ ⟨written.parameters, made ++ plain⟩ b7 := writes7
  replace levelled7 := levelled7 levels ((levelled4.seen since5.sees).seen since6.sees)
  have sees7 : Sees ((s.by [(T, .list items)]).seen objects6) ((s.by []).seen objects7) := Sees.then since7.sees (Site.with_sees (by simp))
  have params7 := params6.seen sees7
  refine statement_next (check_made (r := objects7.length) (c := .object s.checker) (p := p) (v := b7) (t := .object T) (by easily) rfl (by carried holds5.1.1) (by carried rfl) (by carried rfl) (hide_sees plain_there7 (by nofun)) ?_)
  generalize rec_is : ([("block", b7), ("c", .object s.checker), ("parameters", p), ("types", .object T), ("level", Level.zero.held), ("indices", .object objects7.length)] : List (String × Value)) = fields8
  have h8 := (h7.more [.list []] (place := objects7.length) (object := .list []) (Nat.le_refl _) (by simp) (by nofun)).more [.record "BlockCheck" fields8] (place := objects7.length + 1) (object := .record "BlockCheck" fields8) (by simp) (by simp) (by nofun)
  have sees8 : Sees ((s.by []).seen objects7) ((s.by [(objects7.length + 1, .record "BlockCheck" fields8), (objects7.length, .list [])]).seen (objects7 ++ [.list []] ++ [.record "BlockCheck" fields8])) := by
    intro address object there shown
    have := Site.with_more (s := s) (objects := objects7) (places := []) (news := [objects7.length + 1, objects7.length]) (by simp) [.list [], .record "BlockCheck" fields8] there shown
    simpa [Site.by, List.append_assoc] using this
  have told := unwound7.apart supposed5.typed rfl entrance
  have params_known7 : ∀ key ∈ entered.map (·.1), ∃ type, typedBy types7 key = some type := fun key among => by
    obtain ⟨one, one_in, rfl⟩ := List.mem_map.mp among; exact ⟨_, since7.extends (entrance.news one one_in).2⟩
  have fits7 : ∀ type ∈ made ++ plain, (familyKind world).fits types7 type := fun type among => (List.mem_append.mp among).elim (unwound7.fits type) (unwound7.stood.fits type)
  have enters8 : Enters s (Nesting.keys ⟨entered, keys, [] ++ more⟩) (entered.map (·.1)) ((s.by [(objects7.length + 1, .record "BlockCheck" fields8), (objects7.length, .list [])]).seen (objects7 ++ [.list []] ++ [.record "BlockCheck" fields8])) fields8 :=
    ⟨by subst rec_is; rfl, ⟨p, by subst rec_is; rfl, params7.seen sees8⟩, ⟨_, by subst rec_is; rfl, types_held7.seen sees8⟩⟩
  refine statement_next (headers_right (b := objects7.length + 1) (r := objects7.length) (fields := fields8) whole _ (by easily) (block := ⟨written.parameters, made ++ plain⟩) (keys := Nesting.keys _) (parameters := entered.map (·.1)) (by exact h8) shares (by carried rfl)
    enters8 (by subst rec_is; rfl) (by subst rec_is; rfl) (by subst rec_is; rfl) (by exact writes7.seen sees8) params_known7 (fun type among => (fits7 type among).1.fit)
    fun value9 types9 objects9 since9 headed9 => ?_)
  obtain ⟨fields9, indices, level, h9, level_is, same, counted, headers⟩ := headed9
  have turned9 := h9.fewer (fewer := [(objects7.length, .list (indices.map fun (count : Nat) => .int count))] ++ [(objects7.length + 1, .record "BlockCheck" fields9)]) (by simp) (by simp)
  have indices_there := turned9.outside (place := objects7.length) (List.mem_singleton.mpr rfl)
  have h9b := turned9.drops
  have sees9 : Sees _ ((s.by [(objects7.length + 1, .record "BlockCheck" fields9)]).seen objects9) := Sees.then (Sees.then sees8 since9.sees) (Site.with_sees (by simp))
  have since9' := since9
  refine statement_next (cases_right whole _ (by easily) (block := ⟨written.parameters, made ++ plain⟩) (frame := ⟨Nesting.keys _, indices, entered.map (·.1), level⟩) h9b (List.mem_singleton.mpr rfl) shares (by carried rfl) (by carried rfl)
    ⟨⟨(same _ (by decide)).trans (by subst rec_is; rfl), ⟨p, (same _ (by decide)).trans (by subst rec_is; rfl), params7.seen sees9⟩, ⟨_, (same _ (by decide)).trans (by subst rec_is; rfl), types_held7.seen sees9⟩⟩, level_is, ⟨_, (same _ (by decide)).trans (by subst rec_is; rfl), _, rfl, indices_there⟩⟩
    ((same _ (by decide)).trans (by subst rec_is; rfl)) (sees9 plain_there7 (by nofun)) rfl (writes7.seen sees9) (fun key among => let ⟨type, is⟩ := params_known7 key among; ⟨type, since9.extends is⟩) entrance.apart
    (fun type among case among' => since9.fits ((fits7 type among).2 case among').fit) fun types10 objects10 cases found since10 h10 finds10 holds10 => ?_)
  have b_there := Beside.outside (news := [_]) (held := []) h10 (List.mem_singleton.mpr rfl)
  have h10' := Beside.drops (news := [_]) (held := []) h10
  have onto10 : Sees ((s.by [(objects7.length + 1, .record "BlockCheck" fields9)]).seen objects9) ((s.by []).seen objects10) := Sees.then since10.sees (Site.with_sees (by simp))
  have sees10 : Sees _ _ := Sees.then sees9 onto10
  have finds := finds_seen (Site.with_sees (places := [_]) (fewer := []) (by simp)) finds10
  have r_there := onto10 indices_there (by nofun)
  have writes10 := writes7.seen sees10
  have plain_there := sees10 plain_there7 (by nofun)
  refine statement_next (one_told (by easily) (block := ⟨written.parameters, made ++ plain⟩) (by carried rfl) (hide_sees plain_there (by nofun)) rfl (writes10.seen hide_sees) ?_)
  refine statement_next (only_told (by easily) (block := ⟨written.parameters, made ++ plain⟩) (by carried rfl) (by carried rfl) (hide_sees plain_there (by nofun)) rfl (writes10.seen hide_sees) fun only only_means => ?_)
  have unwound10 := (unwound7.later since9).later since10
  have all_sees : Sees (hide own objects) ((s.by []).seen objects10) := Sees.then (Sees.then (Sees.then sees5 since6.sees) sees7) sees10
  refine statement_next (call_starts (by rfl) ?_)
  refine statement_first (given_told (by easily) h10' (by carried holds5.1.2.1) (by carried holds5.1.2.2) (writes.seen all_sees) (constants_.seen all_sees) closed long fun types11 objects11 a since11 h11 writes_a levelled_a => ?_)
  replace levelled_a := levelled_a levels (levelled.seen all_sees)
  refine statement_next (name_told (value := k) (by carried holds5.1.2.2) ?_)
  have typed11 : ∀ key ∈ Nesting.keys _, ∃ type, typedBy types11 key = some type := fun key among => by
    obtain ⟨place, is⟩ := List.getElem?_of_mem among
    exact ⟨_, since11.extends (unwound10.headers is (List.getElem?_eq_getElem (by rw [← unwound10.keys_long]; exact (List.getElem?_eq_some_iff.mp is).1)))⟩
  refine statement_next (closed_told (by easily) (block := ⟨written.parameters, made ++ plain⟩) h11 (by carried holds5.1.1) (by carried rfl) (since11.sees plain_there (by nofun)) rfl rfl ((types_held7.seen sees10).seen since11.sees) (writes10.seen since11.sees) unwound10.keys_long unwound10.stood.apart typed11
    fun types12 objects12 c since12 h12 writes_c levelled_c => ?_)
  replace levelled_c := levelled_c levels ((levelled7.seen sees10).seen since11.sees)
  have upto12 := since11.then since12
  have sees12 : Sees _ _ := Sees.then sees10 upto12.sees
  have nested_held : AllHeld ((s.by []).seen objects12) (more.map fun one => Term.over true entered one.2) (.object nested) := by
    refine AllHeld.seen sees12 ⟨nested, nested_items, rfl, nested_there7, by simpa using nested_long, fun place term is => ?_⟩
    rw [List.getElem?_map] at is; obtain ⟨one, one_is, rfl⟩ := Option.map_eq_some_iff.mp is
    have low : place < nested_items.length := by rw [nested_long]; simpa using (List.getElem?_eq_some_iff.mp one_is).1
    obtain ⟨other, other_is, holds⟩ := nested_each place _ (List.getElem?_eq_getElem low)
    simp only [List.nil_append] at other_is
    cases one_is.symm.trans other_is
    exact ⟨_, List.getElem?_eq_getElem low, holds⟩
  refine statement_next (nested_told (by easily) h12 (by carried rfl) (by carried holds5.1.2.1) (by carried holds5.1.2.2) (upto12.sees plain_there (by nofun)) rfl rfl ((types_held7.seen sees10).seen upto12.sees) ((writes.seen all_sees).seen upto12.sees) nested_held ((constants_.seen all_sees).seen upto12.sees)
    (fun one among => by
      obtain ⟨one, one_in, rfl⟩ := List.mem_map.mp among
      exact (Solid.over (fun one among => (unwound10.stood.parameters one among).2) (unwound10.stood.contains one (by simpa using one_in)).1).fit.closed) closed long (by
      have := supposed5.count; simp only [Nesting.keys, List.length_append]; omega) fun types13 objects13 d since13 h13 nested_d => ?_)
  have upto13 := upto12.then since13
  have b_there13 := upto13.sees b_there (by nofun)
  refine statement_next (part_told (by carried rfl) (hide_sees b_there13 (by nofun)) level_is ?_)
  refine statement_next (part_told (by carried rfl) (hide_sees b_there13 (by nofun)) ((same "indices" (by decide)).trans (by subst rec_is; rfl)) ?_)
  refine statement_next (fields_told (by easily) h13 (by carried rfl) (finds_seen upto13.sees finds) fun types14 objects14 g since14 h14 fields_g => ?_)
  refine statement_next (recursive_told (by easily) h14 (by carried rfl) (finds_seen (upto13.then since14).sees finds) fun types15 objects15 h since15 h15 recursive_h => ?_)
  have upto15 := (upto13.then since14).then since15
  refine statement_next (anywhere_told (level := level) (indices := indices) (found := found) (one := decide ((made ++ plain).length = 1)) (only := only) (by easily) ?_ fun anywhere locals16 anywhere_means tells => ?_)
  · refine ⟨⟨_, fields9, objects7.length, by carried rfl, hide_sees (upto15.sees b_there (by nofun)) (by nofun), level_is, (same "indices" (by decide)).trans (by subst rec_is; rfl), hide_sees (upto15.sees r_there (by nofun)) (by nofun)⟩, ⟨cases, by carried rfl, finds_seen (Sees.then upto15.sees hide_sees) finds⟩,
      by carried rfl, by carried rfl, by rw [decide_eq_true_eq, holds10.1], ?_, by rw [counted, holds10.1]⟩
    rw [only_means]
    constructor
    · rintro ⟨type, case, is, cases_is⟩
      obtain ⟨one, rfl⟩ := List.length_eq_one_iff.mp (holds10.1.trans (by simp only at is; rw [is]; rfl))
      obtain ⟨facts, rfl⟩ := List.length_eq_one_iff.mp ((holds10.2 0 type one (by simp only at is; rw [is]; rfl) rfl).1.trans (by rw [cases_is]; rfl))
      exact ⟨facts, rfl⟩
    · rintro ⟨facts, rfl⟩
      obtain ⟨type, is⟩ := List.length_eq_one_iff.mp holds10.1.symm
      obtain ⟨case, cases_is⟩ := List.length_eq_one_iff.mp (holds10.2 0 type [facts] (by rw [is]; rfl) rfl).1.symm
      exact ⟨type, case, is, cases_is⟩
  refine statement_next (plain_told (by easily) (by exact tells) fun structure_ structure_means => ?_)
  refine statement_next (one_case_told (by easily) (by exact tells) fun k_ k_means => ?_)
  refine statement_next (none_told ?_)
  refine Calls.followed ((facts_made _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ?_)
  have last (one two : Object) : Sees ((s.by []).seen objects15) (hide own (objects15 ++ [one] ++ [two])) := fun {address _} there shown => by
    obtain ⟨free, there⟩ := hidden_at there shown
    refine shown_at (by rw [List.append_assoc]; exact kept _ there) ?_
    cases is : own address
    · rfl
    · rw [owns _ is] at free; cases free
  have beside (one two : Object) : Sees ((s.by []).seen objects15) (hide (· == (objects15 ++ [one]).length) (hide own (objects15 ++ [one] ++ [two]))) := fun there shown => by
    have low := (List.getElem?_eq_some_iff.mp (hide_sees there shown)).1
    exact shown_at (last one two there shown) (by simp; omega)
  have fresh (one : Object) : own (objects15 ++ [one]).length = false := by
    cases is : own (objects15 ++ [one]).length
    · rfl
    · have := h15.stands.checking.inside _ (Site.own_is.mp (owns _ is)); simp at this; omega
  have raw (one two : Object) : Sees objects (objects15 ++ [one] ++ [two]) := fun {address object} there shown => by
    cases is : own address
    · exact hide_sees (last one two (Sees.then all_sees upto15.sees (shown_at there is) shown) shown) shown
    · rw [List.append_assoc]; exact kept _ (h15.stands.checking.naming.2 _ (outside address object is there))
  have licensed := plain_licensed (taken := ⟨anywhere, structure_, k_⟩) unwound10 first_is (((entrance.opens.later since7.extends).later since9.extends).later since10.extends) long6 told.1 counted
    (fun place type is => let ⟨count, is', header⟩ := headers place type (List.getElem?_eq_some_iff.mp is).1 is; ⟨count, is', header.later since10.extends⟩) holds10 anywhere_means structure_means k_means
  refine ⟨_, rfl, raw _ _, Sees.then (Sees.then all_sees upto15.sees) (last _ _), types10, _, made, plain, _, found, _, ⟨apart, fun type among => ((((sealed5 type among).later since6).later since7).later since9).later since10,
    fun type among case among' => ((((typing5 type among case among').later since6).later since7).later since9).later since10, ⟨_, unwound10⟩, ⟨rfl, rfl⟩, licensed, ⟨_, _, first_is, ((entrance.opens.later since7.extends).later since9.extends).later since10.extends⟩⟩, ?_, ?_⟩
  have from13 := since14.then since15
  have from12 := since13.then from13
  have from11 := since12.then from12
  rotate_left
  · rintro address object ⟨⟩ there
    refine Classical.byContradiction fun shown => ?_
    have low := (List.getElem?_eq_some_iff.mp (Sees.then all_sees (Sees.then upto15.sees hide_sees) there shown)).1
    simp at low; omega
  exact ⟨_, _, _, a, c, d, _, g, h, rfl, shown_at List.getElem?_concat_length (fresh _), by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; and_intros <;> rfl, _, rfl, writes_a.seen (Sees.then from11.sees (beside _ _)), levelled_a.seen (Sees.then from11.sees (beside _ _)), writes_c.seen (Sees.then from12.sees (beside _ _)), levelled_c.seen (Sees.then from12.sees (beside _ _)), nested_d.seen (Sees.then from13.sees (beside _ _)),
      ⟨_, rfl, beside _ _ (upto15.sees r_there (by nofun)) (by nofun)⟩, (fields_g.seen since15.sees fun _ _ h => h.seen since15.sees).seen (beside _ _) fun _ _ h => h.seen (beside _ _), recursive_h.seen (beside _ _) fun _ _ h => h.seen (beside _ _) fun _ _ h => h.seen (beside _ _)⟩
rests_on inductive_checked_goes
end Language.Kernel
