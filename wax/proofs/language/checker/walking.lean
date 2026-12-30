/- The judgements of a term's parts, bottom-up, and the rule of its form: what `type_of` gives. -/
import judging
import fielding
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types : List Term} {s : Site}

theorem Term.Known.parts {term : Term} (h : term.Known types) : term.head.Known types ∧ ∀ value ∈ term.arguments, value.Known types := by
  have apart : ∀ (given : List Term) (function : Term), (function.applied given).Known types → function.Known types ∧ ∀ value ∈ given, value.Known types := by
    intro given
    induction given with
    | nil => exact fun _ h => ⟨h, by simp⟩
    | cons value given ih =>
      intro function h
      obtain ⟨both, all⟩ := ih (.apply function value) h
      exact ⟨fun id at_ => both id (by simp [Term.frees, at_]), List.forall_mem_cons.mpr ⟨fun id at_ => both id (by simp [Term.frees, at_]), all⟩⟩
  exact apart _ _ (by rwa [term.taken_apart])

/-- The judgement with one argument more. -/
theorem applying_one_comes (depth : Nat) (less : Below world depth) (judges : ∀ less, less < depth → JudgesTerms world less) {function argument : Term} {f a : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared)
    (known : argument.Known types) (ha : Held (s.seen state.objects) argument a) (first : Judgement world s.names function types (s.seen state.objects) f) :
    Calls (checking depth) (key% "λ (fn λ<Checker>, Checked, Term) -> Checked" ∈ "rules_walked (Checker, Term) -> Checked") [f, a] state (Comes world types s state (Judgement world s.names (.apply function argument)))
      [(variable% "c" ∈ "rules_walked (Checker, Term) -> Checked", .object s.checker)] := by
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward judges depth (by omega) (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact ha) known
  rintro second _ ⟨types1, objects1, rfl, since1, judged⟩
  straight []
  ending apply_rule_comes depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact first.since since1) (by exact judged)
  rintro value _ ⟨types2, objects2, rfl, since2, judged2⟩
  exact ⟨types2, _, rfl, since1.then since2, judged2⟩
/-- An application's judgement, its function's and then each argument's. -/
macro "folded% " name:str : term => `(variable% $name ∈ "fold (list<Term>, Checked, (Checked, Term) -> Checked) -> Checked")
theorem applying_comes (depth : Nat) (less : Below world depth) (judges : ∀ less, less < depth → JudgesTerms world less) {function : Term} {given : List Term} {f list : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared)
    (known : ∀ term ∈ given, term.Known types) (all : AllHeld (s.seen state.objects) given list) (first : Judgement world s.names function types (s.seen state.objects) f) :
    Calls (checking depth) (key% "fold (list<Term>, Checked, (Checked, Term) -> Checked) -> Checked") [list, f, .function (key% "λ (fn λ<Checker>, Checked, Term) -> Checked" ∈ "rules_walked (Checker, Term) -> Checked") [(variable% "c" ∈ "rules_walked (Checker, Term) -> Checked", .object s.checker)]] state
      (Comes world types s state (Judgement world s.names (function.applied given))) := by
  have walks (value : Value) : Gives exported (key% "walked (list<Term>) -> list<Term>") [value] value := by word_does []
  obtain ⟨address, items, rfl, there, long, each⟩ := _root_.id all
  refine Calls.right (function := function% "fold (list<Term>, Checked, (Checked, Term) -> Checked) -> Checked") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [↓(walks _).calls]
  refine (term_list_count _ (by exact hide_sees there (by nofun)) _).mpr ?_
  refine ⟨_, rfl, Meets.times (fun done now => ∃ types' objects', ∃ value, Since world types s state.objects types' objects' ∧ now.objects = objects' ∧ now.globals = state.globals ∧ now.world = state.world ∧
      now.read (folded% "held·") = some (.object address) ∧ now.read (folded% "combined") = some (.function (key% "λ (fn λ<Checker>, Checked, Term) -> Checked" ∈ "rules_walked (Checker, Term) -> Checked") [(variable% "c" ∈ "rules_walked (Checker, Term) -> Checked", .object s.checker)]) ∧
      now.read (folded% "value") = some value ∧ Judgement world s.names (function.applied (given.take done)) types' (s.seen objects') value) _ rfl ?_
      ⟨types, _, f, .here h, rfl, rfl, rfl, by reads, by reads, by reads, first⟩ ?_⟩
  · rintro done ⟨locals, _, _, _⟩ within ⟨types1, objects1, value, since1, rfl, rfl, rfl, held_is, combined_is, value_is, judged⟩
    turning [held_is, combined_is, value_is]
    onward term_list_item _ _ (by exact hide_sees (since1.sees there (by nofun)) (by nofun))
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega] at item_at
    have few : done < given.length := by omega
    obtain ⟨other, at_, held⟩ := each done given[done] (List.getElem?_eq_getElem few)
    cases item_at.symm.trans at_
    turning [held_is, combined_is, value_is]
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    onward applying_one_comes depth (less.under (by omega)) (fun less low => judges less (by omega)) (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) ((known _ (List.getElem_mem few)).later since1) (by exact held.seen since1.sees) (by exact judged)
    rintro next _ ⟨types2, objects2, rfl, since2, judged2⟩
    turning []
    exact ⟨⟨types2, objects2, since1.then since2, rfl, by carried held_is, by carried combined_is, by rw [Term.applied_next few]; exact judged2⟩, by simp [State.read, State.write, lookup_replaced], by simp [State.read, State.write, lookup_replaced, limitOf]⟩
  · rintro ⟨locals, _, _, _⟩ ⟨types1, objects1, value, since1, rfl, rfl, rfl, held_is, combined_is, value_is, judged⟩
    turning [value_is]
    exact ⟨types1, since1, by rwa [long, List.take_length] at judged⟩

theorem rules_walked_comes (whole : world.Whole) (depth : Nat) (less : Below world depth) (judges : ∀ less, less < depth → JudgesTerms world less) : Walks world depth := by
  intro types s state term x h shares hx known
  obtain ⟨shape, shaped, reads⟩ := hx.sight hide_sees
  refine Calls.right (function := function% "rules_walked (Checker, Term) -> Checked") (by known) (by known) (by rfl) fun depth _ => ?_
  cases term <;> simp only [Shaped] at shaped
  case bound =>
    subst shaped
    straight [reads]
    exact ⟨refused_never (by rfl), by easily⟩
  case free id =>
    subst shaped
    straight [reads]
    ending free_rule_comes depth (state := State.mk _ _ _ _) (by exact h) (by exact hx) (known id (by simp [Term.frees]))
    rintro value _ ⟨types1, objects1, rfl, since1, judged⟩
    exact ⟨types1, _, rfl, since1, judged⟩
  case sort level =>
    subst shaped
    straight [reads]
    ending sort_rule_comes depth (level := level) (state := State.mk _ _ _ _) (by exact h)
    rintro value _ ⟨types1, objects1, rfl, since1, judged⟩
    exact ⟨types1, _, rfl, since1, judged⟩
  case constant id levels =>
    obtain ⟨name, list, rfl, -⟩ := shaped
    straight [reads]
    ending constant_rule_comes whole depth (state := State.mk _ _ _ _) (by exact h) (by exact hx)
    rintro value _ ⟨types1, objects1, rfl, since1, judged⟩
    exact ⟨types1, _, rfl, since1, judged⟩
  case numeral number =>
    subst shaped
    straight [reads]
    ending numeral_rule_comes whole depth (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hx) (.inl ⟨_, rfl⟩)
    rintro value _ ⟨types1, objects1, rfl, since1, judged⟩
    exact ⟨types1, _, rfl, since1, judged⟩
  case large limbs =>
    obtain ⟨number, list, rfl, -, -⟩ := shaped
    straight [reads]
    ending numeral_rule_comes whole depth (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hx) (.inr ⟨_, rfl⟩)
    rintro value _ ⟨types1, objects1, rfl, since1, judged⟩
    exact ⟨types1, _, rfl, since1, judged⟩
  case quoted written =>
    subst shaped
    straight [reads]
    ending quoted_rule_comes whole depth (state := State.mk _ _ _ _) (by exact h) (by exact hx)
    rintro value _ ⟨types1, objects1, rfl, since1, judged⟩
    exact ⟨types1, _, rfl, since1, judged⟩
  case projection owner field of =>
    obtain ⟨y, z, rfl, named, hz⟩ := shaped
    straight [reads]
    onward judges depth (by omega) (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hz) (show of.Known types from known)
    rintro made _ ⟨types1, objects1, rfl, since1, judged⟩
    straight []
    ending projection_rule_comes whole depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact named.seen since1.sees) (by exact judged)
    rintro value _ ⟨types2, objects2, rfl, since2, judged2⟩
    exact ⟨types2, _, rfl, since1.then since2, judged2⟩
  case lambda domain body =>
    obtain ⟨binder, d, b, rfl, hd, hb⟩ := shaped
    straight [reads]
    onward judges depth (by omega) (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hd) fun id at_ => known id (by simp [Term.frees, at_])
    rintro domain_judged _ ⟨types1, objects1, rfl, since1, first⟩
    obtain ⟨-, -, -, fits, -⟩ := _root_.id first
    straight []
    onward hypothesis_comes binder (state := State.mk _ _ _ _) (by exact since1.stands) (by exact hd.seen since1.sees) fits
    rintro variable_ _ ⟨types2, objects2, rfl, since2, id, hv, fits_free, given_type, new⟩
    have since := since1.then since2
    have body_known : body.Known types1 := (show body.Known types from fun id at_ => known id (by simp [Term.frees, at_])).later since1
    have fresh := new [body] (by simpa using body_known)
    straight []
    onward instantiated_comes (state := State.mk _ _ _ _) (by exact since2.stands) (value := .free id) rfl (by exact hb.seen since.sees) (by exact hv)
    rintro opened _ ⟨types3, objects3, rfl, since3, held3⟩
    straight []
    onward judges depth (by omega) (state := State.mk _ _ _ _) (by exact since3.stands) (by exact shares) (by exact held3) (((body_known.later since2).placed fits_free.known).later since3)
    rintro body_judged _ ⟨types4, objects4, rfl, since4, second⟩
    have onto := since3.then since4
    have all := since.then onto
    straight []
    ending lambda_rule_comes depth (less.under (by omega)) binder (state := State.mk _ _ _ _) (by exact since4.stands) (by exact shares) (by exact hx.seen all.sees) (by exact hv.seen onto.sees) (fresh.later onto.extends) (by exact onto.extends given_type) (by exact first.since (since2.then onto)) (by exact second)
    rintro value _ ⟨types5, objects5, rfl, since5, judged⟩
    exact ⟨types5, _, rfl, all.then since5, judged⟩
  case pi domain body =>
    obtain ⟨binder, d, b, rfl, hd, hb⟩ := shaped
    straight [reads]
    onward judges depth (by omega) (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hd) fun id at_ => known id (by simp [Term.frees, at_])
    rintro domain_judged _ ⟨types1, objects1, rfl, since1, first⟩
    obtain ⟨-, -, -, fits, -⟩ := _root_.id first
    straight []
    onward hypothesis_comes binder (state := State.mk _ _ _ _) (by exact since1.stands) (by exact hd.seen since1.sees) fits
    rintro variable_ _ ⟨types2, objects2, rfl, since2, id, hv, fits_free, given_type, new⟩
    have since := since1.then since2
    have body_known : body.Known types1 := (show body.Known types from fun id at_ => known id (by simp [Term.frees, at_])).later since1
    have fresh := new [body] (by simpa using body_known)
    straight []
    onward instantiated_comes (state := State.mk _ _ _ _) (by exact since2.stands) (value := .free id) rfl (by exact hb.seen since.sees) (by exact hv)
    rintro opened _ ⟨types3, objects3, rfl, since3, held3⟩
    straight []
    onward judges depth (by omega) (state := State.mk _ _ _ _) (by exact since3.stands) (by exact shares) (by exact held3) (((body_known.later since2).placed fits_free.known).later since3)
    rintro body_judged _ ⟨types4, objects4, rfl, since4, second⟩
    have onto := since3.then since4
    have all := since.then onto
    straight []
    ending pi_rule_comes depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact since4.stands) (by exact shares) (by exact hx.seen all.sees) (fresh.later onto.extends) (by exact onto.extends given_type) (by exact first.since (since2.then onto)) (by exact second)
    rintro value _ ⟨types5, objects5, rfl, since5, judged⟩
    exact ⟨types5, _, rfl, all.then since5, judged⟩
  case letIn type value body =>
    obtain ⟨binder, a, b, c, rfl, ha, hb, hc⟩ := shaped
    straight [reads]
    onward judges depth (by omega) (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact ha) fun id at_ => known id (by simp [Term.frees, at_])
    rintro type_judged _ ⟨types1, objects1, rfl, since1, first⟩
    straight []
    have value_known : value.Known types := fun id at_ => known id (by simp [Term.frees, at_])
    onward judges depth (by omega) (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact hb.seen since1.sees) (value_known.later since1)
    rintro value_judged _ ⟨types2, objects2, rfl, since2, second⟩
    have since := since1.then since2
    obtain ⟨-, -, -, fits, -⟩ := _root_.id second
    straight []
    onward instantiated_comes (state := State.mk _ _ _ _) (by exact since2.stands) fits.closed (by exact hc.seen since.sees) (by exact hb.seen since.sees)
    rintro opened _ ⟨types3, objects3, rfl, since3, held3⟩
    have body_known : body.Known types := fun id at_ => known id (by simp [Term.frees, at_])
    straight []
    onward judges depth (by omega) (state := State.mk _ _ _ _) (by exact since3.stands) (by exact shares) (by exact held3) ((body_known.placed value_known).later (since.then since3))
    rintro body_judged _ ⟨types4, objects4, rfl, since4, third⟩
    have onto := since3.then since4
    have all := since.then onto
    straight []
    ending let_rule_comes depth (less.under (by omega)) binder (state := State.mk _ _ _ _) (by exact since4.stands) (by exact shares) (by exact hx.seen all.sees) (by exact first.since (since2.then onto)) (by exact second.since onto) (by exact third)
    rintro value _ ⟨types5, objects5, rfl, since5, judged⟩
    exact ⟨types5, _, rfl, all.then since5, judged⟩
  case apply function argument =>
    obtain ⟨f, a, rfl, -, -⟩ := shaped
    straight [reads]
    onward arguments_comes (state := State.mk _ _ _ _) (by exact h) (by exact hx)
    rintro list _ ⟨types1, objects1, rfl, since1, all⟩
    straight []
    onward head_is _ _ (State.mk _ _ _ _) (by exact hide_sees) (hx.seen since1.sees)
    rintro lead _ ⟨rfl, hl⟩
    have parts_known := (Term.Known.parts known).imp (·.later since1) fun all term at_ => (all term at_).later since1
    straight []
    onward judges depth (by omega) (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact hl) parts_known.1
    rintro first _ ⟨types2, objects2, rfl, since2, judged⟩
    straight []
    ending applying_comes depth (less.under (by omega)) (fun less low => judges less (by omega)) (state := State.mk _ _ _ _) (by exact since2.stands) (by exact shares) (fun term at_ => (parts_known.2 term at_).later since2) (by exact all.seen since2.sees) (by exact judged)
    rintro value _ ⟨types3, objects3, rfl, since3, judged3⟩
    rw [Term.taken_apart] at judged3
    exact ⟨types3, _, rfl, since1.then (since2.then since3), judged3⟩
rests_on rules_walked_comes
end Language.Kernel
