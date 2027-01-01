/- A recursor taken apart at a case. -/
import casing
import making
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
variable {world : World} {types : List Term} {s : Site}

/-- What the major premise computes to, a literal opened to its case. -/
abbrev CaseComputed (world : World) (depth : Nat) : Prop := ∀ {types : List Term} {s : Site} {state : State} {term : Term} {x : Value}, Stands world types s state.objects → state.globals = s.shared → Held (s.seen state.objects) term x → Fit world types 0 term →
    Calls (checking depth) (key% "case_computed (Checker, Term) -> Term") [.object s.checker, x] state (Comes world types s state (Result world term))
/-- A value that is no case is nothing, or the first case it equals. -/
def Cases (world : World) (facts : Recursor) (of : Term) (types : List Term) (objects : List Object) (value : Value) : Prop := ∃ result case, Held objects result value ∧ Becoming world types of result ∧ facts.cases[0]? = some case ∧ result.head.is case
abbrev CaseStanding (world : World) (depth : Nat) : Prop := ∀ {types : List Term} {s : Site} {state : State} {term : Term} {x value : Value} {id : Int} {names : List String} {type : Term} {facts : Recursor},
    world.declared id = some ⟨names, type, .recursor facts⟩ → Recurs (s.seen state.objects) value facts → Stands world types s state.objects → state.globals = s.shared → Held (s.seen state.objects) term x → Fit world types 0 term →
    Calls (checking depth) (key% "case_standing (Checker, RecursorFacts, Term) -> Term?") [.object s.checker, value, x] state (Comes world types s state (Perhaps (Cases world facts term)))

theorem Recurs.seen {objects others : List Object} {value : Value} {facts : Recursor} (h : Recurs objects value facts) (sees : Sees objects others) : Recurs others value facts := by
  have := (Kinded.recursor h).seen sees
  generalize whole : Value.case _ _ = held at this
  generalize same : Kind.recursor facts = kind at this
  cases this <;> simp at whole same
  subst whole same; assumption
/-- The rule at the levels the recursor is used at. -/
theorem at_levels_comes {names : List String} {type rule : Term} {kind : Kind} {id : Int} {levels : List Level} {d x r : Value} {state : State} (h : Stands world types s state.objects)
    (says : Declares (s.seen state.objects) ⟨names, type, kind⟩ d) (hx : Held (s.seen state.objects) (.constant id levels) x) (hr : Held (s.seen state.objects) rule r) (long : levels.length = names.length) :
    Calls exported (key% "λ (fn λ<Declaration, Term>, Term) -> Term" ∈ "eliminated (Checker, Term, list<Term>) -> Term?") [r] state (Comes world types s state fun _ => (Held · (rule.given names levels)))
      [(variable% "d" ∈ "eliminated (Checker, Term, list<Term>) -> Term?", d), (variable% "constant" ∈ "eliminated (Checker, Term, list<Term>) -> Term?", x)] := by
  obtain ⟨address, name, names', type', kind', rfl, there, listed, -⟩ := says
  obtain ⟨shape, ⟨name', list, rfl, levels_there⟩, reads⟩ := hx.sight hide_sees
  have part := part_is (hide_sees there (by nofun))
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part, List.lookup]
  have levels_is : ∀ locals, Calls exported (key% "constant_levels (Term) -> list<Level>") [x] ⟨locals, state.globals, state.objects, state.world⟩ (Right fun value after => after = ⟨locals, state.globals, state.objects, state.world⟩ ∧ value = .object list) := fun locals => by
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [reads]
  onward levels_is _
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  refine (levels_comes (state := State.mk _ _ _ _) (by exact h) long (by exact hr) (by exact listed) ⟨_, rfl, by exact levels_there⟩).ends_so ?_
  rintro v _ ⟨types1, objects1, rfl, since1, held⟩
  exact ⟨types1, _, rfl, since1, held⟩
rests_on at_levels_comes
set_option hygiene false in
macro "at_levels_value% " d:term:max x:term:max : term => `(Value.function (key% "λ (fn λ<Declaration, Term>, Term) -> Term" ∈ "eliminated (Checker, Term, list<Term>) -> Term?") [(variable% "d" ∈ "eliminated (Checker, Term, list<Term>) -> Term?", $d), (variable% "constant" ∈ "eliminated (Checker, Term, list<Term>) -> Term?", $x)])

/-- What a recursor applied to a case is equal to. -/
theorem iota_computes (whole : world.Whole) {names : List String} {type value made rule : Term} {facts : Recursor} {id case : Int} {levels : List Level} {given : List Term} {index taken count : Nat}
    (known : world.declared id = some ⟨names, type, .recursor facts⟩) (taken_is : facts.shared + facts.indices = taken) (fits : ∀ value ∈ given, Fit world types 0 value) (at_ : given[taken]? = some value)
    (computes : Becoming world types value made) (case_at : facts.cases[index]? = some case) (is_case : made.head.is case) (rule_at : facts.rules[index]? = some rule) (count_at : facts.fields[index]? = some count) (enough : count ≤ made.arguments.length) :
    Computes world types ((Term.constant id levels).applied given) ((rule.given names levels).applied (given.take facts.shared ++ made.arguments.drop (made.arguments.length - count) ++ given.drop (taken + 1))) := by
  obtain ⟨others, made_is⟩ := is_case.whole
  have within := (List.getElem?_eq_some_iff.mp at_).1
  have cut := cut_at at_
  have length : (given.take taken).length = facts.shared + facts.indices := by simp; omega
  have parts := (made_is ▸ computes.2 : Fit world types 0 ((Term.constant case others).applied made.arguments)).parts
  have split := List.take_append_drop (made.arguments.length - count) made.arguments
  have few : (made.arguments.drop (made.arguments.length - count)).length = count := by simp; omega
  have all := Term.Within.arguments (hypotheses := typedBy types) (function := .constant id levels) (given := given)
  have made_all := computes.3.then (all value (List.mem_of_getElem? at_))
  have pieces := (Inside.applied.mp (made_is ▸ made_all : ((Term.constant case others).applied made.arguments).Within _ _)).2
  refine ⟨?_, ?_, Inside.applied.mpr ⟨.bare (by rw [frees_given]; exact (whole.rules id _ facts known rfl rule (List.mem_of_getElem? rule_at)).names_none), fun one at_one => ?_⟩, fun idle => absurd idle.of_applied fun no => no⟩
  · rw [show (Term.constant id levels).applied given = _ from congrArg _ cut]
    refine .past (fun id at_ => (cut ▸ (Inside.applied.mpr ⟨.bare rfl, fun one among => ?_⟩ : ((Term.constant _ levels).applied (given.take taken ++ made :: given.drop (taken + 1))).Within _ _) id at_)) (.argument _ _ computes.1) ?_
    · rcases List.mem_append.mp among with among | among
      · exact all _ (List.mem_of_mem_take among)
      · rcases List.mem_cons.mp among with rfl | among
        · exact made_all
        · exact all _ (List.mem_of_mem_drop among)
    have := (Becomes.iota (hypotheses := typedBy types) (levels := levels) (others := others) (parameters := made.arguments.take (made.arguments.length - count)) known length case_at (few.symm ▸ count_at) rule_at).applied (given := given.drop (taken + 1))
    rw [split, ← made_is, ← Term.applied_append, List.append_assoc, ← Term.applied_append, List.take_take, show min facts.shared taken = facts.shared by omega] at this
    exact this
  · refine .applied (fun one at_one => ?_) (.given _ _ ((whole.rules id _ facts known rfl rule (List.mem_of_getElem? rule_at)).anywhere _))
    rcases List.mem_append.mp at_one with at_one | at_one
    · rcases List.mem_append.mp at_one with at_one | at_one
      · exact fits _ (List.mem_of_mem_take at_one)
      · exact parts.2 _ (List.mem_of_mem_drop at_one)
    · exact fits _ (List.mem_of_mem_drop at_one)
  · rcases List.mem_append.mp at_one with at_one | at_one
    · rcases List.mem_append.mp at_one with at_one | at_one
      · exact all _ (List.mem_of_mem_take at_one)
      · exact pieces _ (List.mem_of_mem_drop at_one)
    · exact all _ (List.mem_of_mem_drop at_one)
rests_on iota_computes
set_option hygiene false in
/-- From the case found on: its rule at the levels, applied to what the recursor shares, the case's fields and the arguments past the major premise. -/
macro "by_its_rule" : tactic => `(tactic| (
  have there2 := since12.sees there (by nofun)
  have part := part_is (hide_sees there2 (by nofun))
  straight [part, List.lookup]
  onward (rules_there.seen since12.sees).item _ (by omega) (State.mk _ _ _ _) (by exact hide_sees)
  rintro r _ ⟨rfl, rule, at_r, hr⟩
  have rule_at : facts.rules[index]? = some rule := (congrArg (facts.rules[·]?) (by omega)).trans at_r
  straight []
  refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
  onward (ends_as_before (by rfl)).mpr (at_levels_comes (state := State.mk _ _ _ _) (by exact since12.stands) (says.seen since12.sees) (hx.seen since12.sees) hr long)
  rintro lead _ ⟨types3, objects3, rfl, since3, hlead⟩
  have part := part_is (hide_sees (since3.sees there2 (by nofun)) (by nofun))
  straight [part, List.lookup]
  onward int_list_item _ (State.mk _ _ _ _) (by exact hide_sees (since3.sees (since12.sees counts_there (by nofun)) (by nofun)) (by nofun))
  rintro told _ ⟨rfl, -, count_said⟩
  have count_there : (facts.fields.map _)[index]? = some _ := (congrArg (_[·]?) (by omega)).trans (count_said (by omega))
  rw [List.getElem?_map] at count_there
  obtain ⟨count, count_at, rfl⟩ := Option.map_eq_some_iff.mp count_there
  straight []
  onward case_fields_comes (by exact since3.stands) (hy2.seen since3.sees)
  rintro major_fields _ ⟨types4, objects4, rfl, since4, enough4, hfields⟩
  straight []
  have since34 := since12.then (since3.then since4)
  onward taken_comes (count := facts.shared) (by exact since4.stands) (by omega) (hg.seen since34.sees)
  rintro first _ ⟨types5, objects5, rfl, since5, hfirst⟩
  straight []
  onward joined_comes (by exact since5.stands) hfirst (hfields.seen since5.sees)
  rintro joined _ ⟨types6, objects6, rfl, since6, hjoined⟩
  straight [↓(added _ _).calls]
  rw [show (taken : Int) + 1 = ((taken + 1 : Nat) : Int) by omega]
  have since56 := since34.then (since5.then since6)
  onward dropped_comes (by exact since6.stands) (by omega) (hg.seen since56.sees)
  rintro rest _ ⟨types7, objects7, rfl, since7, hrest⟩
  straight []
  onward joined_comes (by exact since7.stands) (hjoined.seen since7.sees) hrest
  rintro joined _ ⟨types8, objects8, rfl, since8, hall⟩
  straight []
  have since48 := (since4.then (since5.then since6)).then (since7.then since8)
  onward apply_comes (by exact since8.stands) (hlead.seen since48.sees) hall
  rintro result _ ⟨types9, objects9, rfl, since9, held⟩
  straight []
  have since39 := since3.then (since48.then since9)
  exact ⟨types9, since12.then since39, .inr ⟨held.address, _, held, iota_computes whole known taken_is (fun value is => since12.fits (fits value is)) at_ computes2 case_at is_case rule_at count_at enough4 |>.since since39⟩⟩))

theorem iota_comes (depth : Nat) (whole : world.Whole) (computed : ∀ less, less < depth → CaseComputed world less) (standing : ∀ less, less < depth → CaseStanding world less)
    {names : List String} {type : Term} {facts : Recursor} {id : Int} {levels : List Level} {given : List Term} {d x f l : Value} {state : State}
    (known : world.declared id = some ⟨names, type, .recursor facts⟩) (long : levels.length = names.length) (h : Stands world types s state.objects) (shares : state.globals = s.shared)
    (says : Declares (s.seen state.objects) ⟨names, type, .recursor facts⟩ d) (tells : Recurs (s.seen state.objects) f facts)
    (hx : Held (s.seen state.objects) (.constant id levels) x) (hg : AllHeld (s.seen state.objects) given l) (fits : ∀ value ∈ given, Fit world types 0 value) :
    Calls (checking depth) (key% "iota (Checker, RecursorFacts, (Term) -> Term, list<Term>) -> Term?") [.object s.checker, f, at_levels_value% d x, l] state (Comes world types s state (Perhaps (Result world ((Term.constant id levels).applied given)))) := by
  have record := tells
  obtain ⟨address, of_, cases, fields, rules, a, b, c, rfl, there, named, ⟨items, listed, all⟩, counts_there, rules_there, sum⟩ := tells
  have shared_is : ∀ state' : State, Sees (s.seen state.objects) state'.objects → Calls exported (key% "shared_by (RecursorFacts) -> int") [.object address] state' (Right fun value after => after = state' ∧ value = .int facts.shared) := fun state' sees => by
    have part := part_is (sees there (by nofun))
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part, List.lookup, ↓(added _ _).calls]
    omega
  have before_is : ∀ state' : State, Sees (s.seen state.objects) state'.objects → Calls exported (key% "before_major (RecursorFacts) -> int") [.object address] state' (Right fun value after => after = state' ∧ value = .int ((facts.shared + facts.indices : Nat) : Int)) := fun state' sees => by
    have part := part_is (sees there (by nofun))
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    onward shared_is (State.mk _ _ _ _) (by exact sees)
    rintro _ _ ⟨rfl, rfl⟩
    straight [part, List.lookup, ↓(added _ _).calls]
  obtain ⟨taken, taken_is⟩ : ∃ taken, facts.shared + facts.indices = taken := ⟨_, rfl⟩
  rw [taken_is] at before_is
  have counts := fun locals globals post => hg.counts (State.mk locals globals state.objects state.world) hide_sees post
  refine Calls.right (function := function% "iota (Checker, RecursorFacts, (Term) -> Term, list<Term>) -> Term?") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward shared_is (State.mk _ _ _ _) (by exact hide_sees)
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  onward before_is (State.mk _ _ _ _) (by exact hide_sees)
  rintro _ _ ⟨rfl, rfl⟩
  straight [↓counts, ↓(at_most _ _).calls]
  refine ⟨fun _ => ⟨types, .here h, .inl rfl⟩, fun enough => ?_⟩
  straight [↓(added _ _).calls]
  onward hg.item (taken + 1) (by omega) (State.mk _ _ _ _) (by exact hide_sees)
  rintro m _ ⟨rfl, value, at_, hm⟩
  rw [show ((taken : Int) + 1 - 1).toNat = taken by omega] at at_
  straight []
  onward computed depth (by omega) (by exact h) (by exact shares) hm (fits _ (List.mem_of_getElem? at_))
  rintro y _ ⟨types1, objects1, rfl, since1, made, hy, computes⟩
  straight []
  onward case_place_is (State.mk _ _ _ _) (by exact hide_sees) (Recurs.seen record since1.sees) hy
  rintro _ _ ⟨rfl, place, rfl, leads⟩
  straight [↓(same_ints _ _).calls]
  refine ⟨fun zero => ?_, fun placed => ?_⟩
  · onward standing depth (by omega) known (Recurs.seen record since1.sees) (by exact since1.stands) (by exact shares) hy computes.2
    rintro found _ ⟨types2, objects2, rfl, since2, rfl | ⟨⟨address, rfl⟩, made2, case, hy2, computes2, case_at, is_case⟩⟩
    · straight [↓term_absent.calls]
      exact ⟨types2, since1.then since2, .inl rfl⟩
    straight [↓(term_there _).calls]
    have since12 := since1.then since2
    obtain ⟨index, zero_is⟩ : ∃ index : Nat, index = 0 := ⟨0, rfl⟩
    rw [← zero_is] at case_at
    have computes2 := (computes.since since2).then_becoming computes2
    by_its_rule
  · obtain ⟨index, case, place_is, case_at, is_case⟩ := leads.resolve_left placed
    subst place_is
    have since2 : Since world types1 s objects1 types1 objects1 := .here since1.stands
    have since12 := since1
    have computes2 := computes.becoming
    have hy2 := hy
    by_its_rule
rests_on iota_comes
end Language.Kernel
