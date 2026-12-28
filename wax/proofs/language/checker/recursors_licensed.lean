/- What the kernel makes of a block's recursors is what the rules license. -/
import bringing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World} {types types' : List Term} {m : Making} {block : WrittenBlock} {frame : Frame} {counts : List Nat} {level : Level} {found : List (List CaseFound)}

/-- Every header has room for the parameters and its indices, every case for those and its fields. -/
structure Roomy (block : WrittenBlock) (counts : List Nat) (found : List (List CaseFound)) : Prop where
  headers : ∀ (place : Nat) type, block.types[place]? = some type → ∃ count, counts[place]? = some count ∧ block.parameters + count ≤ type.type.spans
  cases : ∀ (place at_ : Nat) type case facts, block.types[place]? = some type → type.cases[at_]? = some case → (found.getD place [])[at_]? = some facts → block.parameters + facts.fields ≤ case.spans
/-- So have they with what stands for the block's types put in. -/
theorem Spans.stood {plain : WrittenBlock} {standing : List Term} (h : Spans plain counts found) (flat : ∀ value ∈ standing, value.spans = 0) : Roomy (plain.stood standing) counts found := by
  refine ⟨fun place type is => ?_, fun place at_ type case facts is case_is facts_is => ?_⟩
  · obtain ⟨written, at_place, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans is)
    exact h.headers place written at_place
  · obtain ⟨written, at_place, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans is)
    obtain ⟨other, at_case, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans case_is)
    obtain ⟨founds, founds_is, -, all⟩ := h.cases place written at_place
    rw [List.getD_eq_getElem?_getD, founds_is] at facts_is
    have : (plain.given other standing).spans = other.spans - plain.types.length := (spans_placed flat).trans spans_under
    exact this ▸ all at_ other facts at_case facts_is

theorem EntersIndices.major {types0 types1 : List Term} {place : Nat} {indices : List (Int × Term)} {major : Int} (h : EntersIndices world types0 m block counts place types1 indices) (count : m.parameters.length = block.parameters) (room : Roomy block counts found) (counts_are : frame.indices = counts)
    (later : Later (typedBy types1) (typedBy types)) (known : typedBy types major = some (m.type place (variables_of indices))) (apart : ((m.shared ++ indices ++ [(major, m.type place (variables_of indices))]).map (·.1)).Nodup) :
    m.Major (typedBy types) block frame place indices (major, m.type place (variables_of indices)) := by
  obtain ⟨type, number, rest, is, number_is, enters, most, stops, -⟩ := h
  refine ⟨⟨type, rest, is, enters.opens.later later⟩, ?_, known, rfl, apart⟩
  obtain ⟨_, same, enough⟩ := room.headers place type is
  cases number_is.symm.trans same
  rw [counts_are, number_is, enters.opens.full most stops (by rw [Making.within_spans]; omega)]
theorem apart_beside {shared mine : List (Int × Term)} (one : (shared.map (·.1)).Nodup) (other : (mine.map (·.1)).Nodup) (differ : ∀ key ∈ mine.map (·.1), key ∉ shared.map (·.1)) : ((shared ++ mine).map (·.1)).Nodup := by
  rw [List.map_append]
  exact List.nodup_append.mpr ⟨one, other, fun key first other last same => differ other last (same ▸ first)⟩

theorem MinorMade.asks {types0 : List Term} {place at_ : Nat} {made : Term × Minor} (h : MinorMade world m block found place at_ types0 types made) (count : m.parameters.length = block.parameters) (room : Roomy block counts found) (later : Later (typedBy types) (typedBy types'))
    (apart : ((m.shared ++ (made.2.fields ++ made.2.inductions.map (·.hypothesis))).map (·.1)).Nodup) {type : WrittenType} {case standing : Term} {facts : CaseFound} (type_is : block.types[place]? = some type) (case_is : type.cases[at_]? = some case) (facts_is : (found.getD place [])[at_]? = some facts)
    (standing_is : (m.cases.getD place [])[at_]? = some standing) : m.Asks world (typedBy types') place case standing facts made.2 := by
  obtain ⟨_, _, _, _, types1, types2, rest, type_is', case_is', facts_is', standing_is', made_is, enters, most, stops, -, chain, long, indices_is, later2, -, known, -, is⟩ := h
  cases type_is.symm.trans type_is'; cases case_is.symm.trans case_is'; cases facts_is.symm.trans facts_is'; cases standing_is.symm.trans standing_is'
  have each := chain.each Hypothesized.grows
  have onto : Later (typedBy types1) (typedBy types') := fun is => later (later2 (each.1 is))
  refine ⟨⟨rest, enters.opens.later onto, indices_is⟩, enters.opens.full most stops ?_, ⟨long, fun at_ one field one_is field_is => ?_⟩, later known, made_is ▸ is, by rw [List.append_assoc]; exact apart⟩
  · rw [Making.within_spans]; have := room.cases place at_ type case facts type_is case_is facts_is; omega
  obtain ⟨t, t', -, ⟨-, _, entered, field_is', positive, entered_is, made⟩, last⟩ := each.2 at_ one one_is
  cases field_is.symm.trans field_is'
  obtain ⟨types3, rest', given, -, later3, named, uncovers, nodup, -, low, rest_is, given_is, -, known_, type_is, -, -, -⟩ := made
  have onto' : Later (typedBy t') (typedBy types') := fun is => later (later2 (last is))
  have onto3 : Later (typedBy types3) (typedBy types') := fun is => onto' (later3 is)
  have field_at : made.2.fields[field - 1]? = some (one.field, entered.2) := by rw [named]; exact entered_is
  exact ⟨positive, ⟨_, field_at⟩, ⟨entered.2, rest', List.mem_of_getElem? field_at, uncovers.later onto3, low, given, rest_is, given_is⟩, onto' known_, type_is, nodup⟩

/-! ### The same at a later table -/

theorem Making.Major.later {before after : Hypotheses} {place : Nat} {indices : List (Int × Term)} {major : Int × Term} (h : m.Major before block frame place indices major) (more : Later before after) : m.Major after block frame place indices major :=
  { h with opens := let ⟨type, rest, is, opens⟩ := h.opens; ⟨type, rest, is, opens.later more⟩, known := more h.known }
theorem Making.Asks.later {before after : Hypotheses} {place : Nat} {type case : Term} {facts : CaseFound} {minor : Minor} (h : m.Asks world before place type case facts minor) (more : Later before after) : m.Asks world after place type case facts minor :=
  { h with opens := let ⟨rest, opens, is⟩ := h.opens; ⟨rest, opens.later more, is⟩, known := more h.known,
           inductions := ⟨h.inductions.1, fun at_ one field one_is field_is => let ⟨positive, there, one⟩ := h.inductions.2 at_ one field one_is field_is; ⟨positive, there, { one with field := let ⟨type, rest, among, uncovers, others⟩ := one.field; ⟨type, rest, among, uncovers.later more, others⟩, known := more one.known }⟩⟩ }
theorem Making.Right.later {before after : Hypotheses} (h : m.Right world before block frame found) (more : Later before after) : m.Right world after block frame found :=
  { h with parameters := let ⟨first, rest, is, opens, count⟩ := h.parameters; ⟨first, rest, is, opens.later more, count⟩,
           motives := ⟨h.motives.1, fun place motive is => let ⟨known, indices, major, right, is⟩ := h.motives.2 place motive is; ⟨more known, indices, major, right.later more, is⟩⟩,
           minors := ⟨h.minors.1, fun place type minors type_is minors_are => let ⟨long, each⟩ := h.minors.2 place type minors type_is minors_are; ⟨long, fun at_ case facts standing minor a b c d => (each at_ case facts standing minor a b c d).later more⟩⟩ }

/-- What is made of the block's binders is right. -/
theorem BindersMade.right {parameters motives : List (Int × Term)} {made : List (List (Term × Minor))} (h : BindersMade world types m block counts m.level found parameters motives made types') (count : parameters.length = block.parameters) (room : Roomy block counts found) (counts_are : frame.indices = counts) :
    Making.Right { m with parameters, motives, minors := made.map (·.map Prod.snd) } world (typedBy types') block frame found := by
  obtain ⟨mines, brings, own_motives, own_minors⟩ := h.brings
  rw [← Making.filled_shared (m := { m with parameters, motives })] at brings
  refine ⟨?_, ⟨h.motives, fun place motive at_ => ?_⟩, ⟨by simpa using h.minors, fun place type minors type_is minors_are => ?_⟩, brings.apart⟩
  · obtain ⟨types1, types2, first, rest, is, enters, -, -, -, chain, chains⟩ := h.parts
    have onto : Later (typedBy types1) (typedBy types') := fun is => (chains.each MinorsAt.grows).1 ((chain.each MotiveAt.grows).1 is)
    exact ⟨first, rest, is, enters.opens.later onto, count⟩
  · obtain ⟨types1, _, ⟨types2, types3, indices, major, rfl, nodup, enters, later, major_known, known, is⟩, later1, within⟩ := own_motives place motive at_
    refine ⟨later1 known, indices, _, EntersIndices.major (m := { m with parameters, motives, minors := made.map (·.map Prod.snd) }) enters count room counts_are (fun is => later1 (later is)) (later1 major_known) ?_, is⟩
    rw [List.append_assoc]
    exact apart_beside brings.apart nodup fun key among => brings.differ key (within key among)
  · obtain ⟨row, row_is, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans minors_are)
    obtain ⟨types1, mine, ⟨⟨other, other_is, long⟩, each⟩, later, within⟩ := own_minors place row row_is
    cases type_is.symm.trans other_is
    refine ⟨by simpa using long, fun at_ case facts standing minor case_is facts_is standing_is minor_is => ?_⟩
    obtain ⟨one, one_is, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans minor_is)
    obtain ⟨types2, _, ⟨rfl, nodup, types3, asked⟩, later2, within2⟩ := each at_ one one_is
    exact MinorMade.asks (m := { m with parameters, motives, minors := made.map (·.map Prod.snd) }) asked count room (fun is => later (later2 is)) (apart_beside brings.apart nodup fun key among => brings.differ key (within key (within2 key among))) type_is case_is facts_is standing_is
rests_on BindersMade.right
/-- A recursor made is one the rules license. -/
theorem RecursorMade.licensed {row : List (Term × Minor)} {names : List String} {ids : List Int} {taken : Taken} {place : Nat} {types0 : List Term} {type : Term} {facts : Recursor} {standing : List Term} (h : RecursorMade world m block counts row names ids taken.k place types0 types type facts)
    (apart : (m.shared.map (·.1)).Nodup) (count : m.parameters.length = block.parameters) (room : Roomy block counts found) (counts_are : frame.indices = counts) (row_is : m.minors[place]? = some (row.map Prod.snd)) (standing_is : m.cases[place]? = some standing) (long : standing.length = row.length)
    (valued : ∀ (at_ : Nat) one case, row[at_]? = some one → standing[at_]? = some case → one.1 = case.applied (variables_of m.parameters ++ variables_of one.2.fields)) : m.Licenses world (typedBy types) block frame taken ids names place type facts := by
  obtain ⟨types1, indices, major, enters, later, new, known, indices_are, turns, domain⟩ := h.given
  obtain ⟨_, _, _, -, -, entrance, -, -, at_first⟩ := id enters
  have right := enters.major count room counts_are later known (by
    rw [List.append_assoc]
    refine apart_beside apart (enters.apart new) fun key among shared => ?_
    obtain ⟨one, inside, rfl⟩ := List.mem_map.mp shared
    have before := h.before one inside
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with among | same
    · rw [(variables_new entrance among).1] at before; cases before
    · rw [same, at_first.unknown new] at before; cases before)
  refine ⟨⟨indices, _, right, turns, domain⟩, h.shared, by rw [right.long, indices_are], h.k, ⟨_, standing, row_is, standing_is, by rw [h.fields, List.map_map]; rfl, by simpa using h.rules.1, fun at_ rule minor rule_is minor_is => ?_, by rw [h.cases.1, long], fun at_ id case minor id_is case_is minor_is => ?_⟩⟩
  · obtain ⟨one, one_is, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans minor_is)
    exact (h.rules.2 at_ one rule one_is rule_is).1
  · obtain ⟨one, one_is, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans minor_is)
    exact valued at_ one case one_is case_is ▸ h.cases.2 at_ one id one_is id_is
rests_on RecursorMade.licensed

section
variable {own : Nat → Bool} {before : State} {owner : Block} {levels : List Level} {names : List String} {plain : WrittenBlock} {nested : List Term} {anywhere : Bool} {f : Nat} {s : Site} {news : List Int} {adds : List StandIn} {made : List (List (Term × Minor))} {R T : Nat} {p : Nat × Nat × Nat} {fields : List (String × Value)}
  {keys : List Int} {values slots : List Value} {objects : List Object}
/-- What a making has for every type's cases, as many as the type has. -/
theorem AllMade.standing_long (h : AllMade world own before owner levels names plain nested counts anywhere found f types s m news adds made R T p fields keys values slots objects) (long : plain.types.length = owner.families.length + nested.length)
    (cases_long : ∀ (place : Nat) family type, owner.families[place]? = some family → plain.types[place]? = some type → family.cases.length = type.cases.length) {place : Nat} {type : WrittenType} (is : plain.types[place]? = some type) : ∃ standing, m.cases[place]? = some standing ∧ standing.length = type.cases.length := by
  have cases_is : m.cases = owner.families.map (·.standing levels) ++ adds.map (·.cases.map .free) := by rw [h.is]; rfl
  have low := (List.getElem?_eq_some_iff.mp is).1
  rcases Nat.lt_or_ge place owner.families.length with first | last
  · have family_is := List.getElem?_eq_getElem first
    exact ⟨_, by rw [cases_is, List.getElem?_append_left (by simpa using first), List.getElem?_map, family_is]; rfl, by simpa [Family.standing] using cases_long place _ type family_is is⟩
  · obtain ⟨_, _, _, _, -, -, chain, -⟩ := h.bound
    have add_low : place - owner.families.length < adds.length := by rw [h.count.2]; omega
    have add_is := List.getElem?_eq_getElem add_low
    obtain ⟨_, _, -, ⟨-, -, type', type_is, cases_count, -⟩, -⟩ := (chain.each StoodIn.grows).2 _ _ add_is
    rw [List.getElem?_drop, show owner.families.length + (place - owner.families.length) = place by omega] at type_is
    obtain ⟨other, other_is, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans type_is)
    cases is.symm.trans other_is
    exact ⟨_, by rw [cases_is, List.getElem?_append_right (by simpa using last), List.length_map, List.getElem?_map, add_is]; rfl, by simpa [WrittenType.turned] using cases_count⟩
/-- The making of a block's recursors is right, and each recursor made is licensed by it. -/
theorem AllMade.licensed (h : AllMade world own before owner levels names plain nested counts anywhere found f types s m news adds made R T p fields keys values slots objects) (count : m.parameters.length = plain.parameters) (stood : ∀ type ∈ m.types, m.Stood type) (spans : Spans plain counts found) (counts_are : frame.indices = counts)
    (long : plain.types.length = owner.families.length + nested.length) (cases_long : ∀ (place : Nat) family type, owner.families[place]? = some family → plain.types[place]? = some type → family.cases.length = type.cases.length)
    {others : List Object} {told : List (Term × Recursor)} {value : Value} {recursor_names : List String} {ids : List Int} {taken : Taken} (all : MadeRecursors world types (m.filled made) (plain.stood m.types) counts made recursor_names ids taken.k others told value) :
    ∃ hypotheses, (m.filled made).Right world hypotheses (plain.stood m.types) frame found ∧ told.length = plain.types.length ∧ ∀ (place : Nat) type facts, told[place]? = some (type, facts) → (m.filled made).Licenses world hypotheses (plain.stood m.types) frame taken ids recursor_names place type facts := by
  have room : Roomy (plain.stood m.types) counts found := spans.stood fun value among => by rcases stood value among with ⟨_, _, rfl⟩ | ⟨_, _, rfl, -⟩ <;> rfl
  obtain ⟨_, _, types3, _, -, -, -, -, binds⟩ := h.bound
  have types_is : (sharing_from owner levels anywhere news adds).types = m.types := by rw [h.is]
  have whole_is : m.filled made = { sharing_from owner levels anywhere news adds with parameters := m.parameters, motives := m.motives, minors := made.map (·.map Prod.snd) } := by
    have := congrArg (Making.filled · made) h.is; exact this
  rw [types_is] at binds
  have right := binds.right (frame := frame) count room counts_are
  rw [← whole_is] at right
  obtain ⟨types1, out, results, later, -, -, results_long, told_long, each⟩ := all
  have made_long : made.length = plain.types.length := by have := binds.minors; simpa [WrittenBlock.stood, WrittenBlock.turned] using this
  refine ⟨typedBy types1, right.later later, told_long.trans made_long, fun place type facts at_ => ?_⟩
  have low := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨⟨row, types0, row_is, one, -⟩, -⟩ := each place _ _ (List.getElem?_eq_getElem (by omega)) at_
  have type_is : plain.types[place]? = some plain.types[place] := List.getElem?_eq_getElem (by omega)
  obtain ⟨standing, standing_is, standing_count⟩ := h.standing_long long cases_long type_is
  obtain ⟨_, _, -, own_minors⟩ := binds.brings
  obtain ⟨types2, _, ⟨⟨other, other_is, count_is⟩, own_each⟩, -⟩ := own_minors place row row_is
  obtain ⟨_, same, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans other_is)
  cases type_is.symm.trans same
  refine one.licensed right.apart count room counts_are (by simp [Making.filled, row_is]) standing_is (by rw [standing_count, count_is]; simp [WrittenType.turned]) fun at_ one case one_is case_is => ?_
  obtain ⟨types4, _, ⟨-, -, _, asked⟩, -⟩ := own_each at_ one one_is
  obtain ⟨_, _, _, other, _, _, _, -, -, -, other_at, made_is, -⟩ := asked
  have cases_are : (sharing_from owner levels anywhere news adds).cases = m.cases := by rw [h.is]
  have other_at : (m.cases.getD place [])[at_]? = some other := by rw [← cases_are]; exact other_at
  rw [List.getD_eq_getElem?_getD, standing_is] at other_at
  cases case_is.symm.trans other_at
  exact made_is
rests_on AllMade.licensed
end
end Language.Kernel
