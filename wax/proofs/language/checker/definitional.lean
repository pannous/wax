/- Whether two terms are equal by definition: by shape, by unfolding the later definition, by type and by eta. -/
import endings
import shapes
import opening
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types : List Term} {s : Site}

/-- One term is the other, as far as a yes says. -/
theorem same_comes {one other : Term} {x y : Value} {state : State} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) one x) (hy : Held (s.seen state.objects) other y) :
    Calls exported (key% "same (Term, Term) -> bool") [x, y] state (Comes world types s state fun _ _ value => ∃ yes, value = .truth yes ∧ (yes = true → one = other)) := by
  refine (same_apart state hx hy fun address own => h.checking.inside address (s.own_is.mp own)).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
  obtain ⟨yes, more, rfl, rfl, is⟩ := given
  exact ⟨types, _, rfl, h.beside more, yes, rfl, is⟩
/-- A pair found equal before. -/
theorem kept_pair_comes (depth : Nat) {one other : Term} {x y : Value} {state : State} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) one x) (hy : Held (s.seen state.objects) other y) :
    Calls (checking depth) (key% "kept_pair (Memory, Term, Term) -> bool") [.object s.equalitiesAt, x, y] state (Comes world types s state (Equals world one other)) := by
  refine (kept_pair_is depth state h.checking.equalities (fun address own => h.checking.inside address (s.own_is.mp own)) hx hy).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
  obtain ⟨yes, more, rfl, rfl, is⟩ := given
  exact ⟨types, _, rfl, h.beside more, yes, rfl, is⟩

/-! ### Two proofs of one proposition -/

theorem proofs_equal_comes (depth : Nat) (less : Below world depth) : Compares (key% "proofs_equal (Checker, Term, Term, Comparer?) -> bool") world depth := by
  intro types s state one other x y h shares hx hy fits fits'
  refine Calls.right (function := function% "proofs_equal (Checker, Term, Term, Comparer?) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward (less depth (by omega)).typed (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hx) fits
  rintro t _ ⟨types1, objects1, rfl, since1, type, held1, typed, fits1⟩
  straight []
  onward is_proposition_comes depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact held1) fits1
  rintro _ _ ⟨types2, objects2, rfl, since2, yes, sort, level, rfl, sorted, leveled, zero⟩
  straight []
  refine ⟨fun is => ?_, fun _ => (since1.then since2).no⟩
  have since := since1.then since2
  onward (less depth (by omega)).typed (state := State.mk _ _ _ _) (by exact since2.stands) (by exact shares) (by exact hy.seen since.sees) (since.fits fits')
  rintro t' _ ⟨types3, objects3, rfl, since3, type', held3, typed', fits3⟩
  straight []
  ending terms_equal_comes depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact since3.stands) (by exact shares) (by exact held1.seen (since2.then since3).sees) (by exact held3) ((since2.then since3).fits fits1) fits3
  rintro _ _ ⟨types4, objects4, rfl, since4, yes, rfl, means⟩
  have last := since3.then since4
  exact ⟨types4, _, rfl, since.then last, yes, rfl, fun is' => .proofs (.is (last.typed sorted) (last.onward leveled) (zero.mp is)) ((since2.then last).typed typed) (since4.typed typed') (means is')⟩

/-! ### Terms of unlike shapes -/

theorem is_literal_is {term : Term} {x : Value} {seen : List Object} (state : State) (sees : Sees seen state.objects) (hx : Held seen term x) :
    Calls exported (key% "is_literal (Term) -> bool") [x] state (Right fun value after => after = state ∧ ∃ yes, value = .truth yes) := by
  obtain ⟨shape, shaped, reads⟩ := hx.sight sees
  have counts (locals : List (String × Value)) : Calls exported (key% "is_count (Term) -> bool") [x] (State.mk locals state.globals state.objects state.world) (Right fun value after => after = State.mk locals state.globals state.objects state.world ∧ ∃ yes, value = .truth yes) := by
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    cases term <;> simp only [Shaped] at shaped
    all_goals
      first
        | subst shaped
        | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
        | obtain ⟨_, _, _, rfl, _⟩ := shaped
        | obtain ⟨_, _, rfl, _⟩ := shaped
      straight [reads]
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward counts _
  rintro _ _ ⟨rfl, yes, rfl⟩
  cases yes
  · cases term <;> simp only [Shaped] at shaped
    all_goals
      first
        | subst shaped
        | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
        | obtain ⟨_, _, _, rfl, _⟩ := shaped
        | obtain ⟨_, _, rfl, _⟩ := shaped
      straight [reads]
  · straight []
theorem literal_opened_comes (whole : world.Whole) (depth : Nat) (less : Below world depth) : Compares (key% "literal_opened (Checker, Term, Term, Comparer?) -> bool") world depth := by
  intro types s state one other x y h shares hx hy fits fits'
  have none : Since world types s state.objects types state.objects := .here h
  refine Calls.right (function := function% "literal_opened (Checker, Term, Term, Comparer?) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward is_literal_is (State.mk _ _ _ _) (by exact hide_sees) hx
  rintro _ _ ⟨rfl, literal, rfl⟩
  cases literal
  · straight [↓(inverted _).calls]
    exact none.no
  straight [↓(inverted _).calls]
  onward is_literal_is (State.mk _ _ _ _) (by exact hide_sees) hy
  rintro _ _ ⟨rfl, literal, rfl⟩
  cases literal
  case true =>
    straight []
    exact none.no
  straight []
  onward as_case_comes (state := State.mk _ _ _ _) (by exact h) (by exact shares) whole (by exact hx) fits
  rintro case _ ⟨types1, objects1, rfl, since1, opened, held1, computes⟩
  straight []
  onward same_comes (state := State.mk _ _ _ _) (by exact since1.stands) (by exact held1) (by exact hx.seen since1.sees)
  rintro _ _ ⟨types2, objects2, rfl, since2, yes, rfl, -⟩
  have since := since1.then since2
  straight [↓(inverted _).calls]
  refine ⟨fun _ => ?_, fun _ => since.no⟩
  ending terms_equal_comes depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact since2.stands) (by exact shares) (by exact held1.seen since2.sees) (by exact hy.seen since.sees) (since2.fits computes.2) (since.fits fits')
  rintro _ _ ⟨types3, objects3, rfl, since3, yes, rfl, means⟩
  exact ⟨types3, _, rfl, since.then since3, yes, rfl, fun is => (computes.since (since2.then since3)).equals (means is)⟩

/-- One term applied to another. -/
theorem applied_comes {function argument : Term} {x y : Value} {state : State} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) function x) (hy : Held (s.seen state.objects) argument y) :
    Calls exported (key% "apply (Term, Term) -> Term") [x, y] state (Comes world types s state fun _ => (Held · (.apply function argument))) :=
  h.makes (apply_made (state.hiding s.own) hx hy) fun sees held => held.seen sees
/-- What is new to a term applied to a binder's variable is new to the term. -/
theorem Fresh.opened {hypotheses : Hypotheses} {id : Int} {domain body other : Term} (h : Fresh hypotheses id domain [body, .apply other (.bound 0)]) : Fresh hypotheses id domain [body, other] := by
  have more {to : Int} (reached : Reached hypotheses other to) : Reached hypotheses (.apply other (.bound 0)) to := by
    induction reached with
    | named at_ => exact .named (by simpa [Term.frees] using at_)
    | typed _ there at_ earlier => exact .typed earlier there at_
  refine ⟨fun term among to reached => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl
  · exact h.apart _ (by simp) _ reached
  · exact h.apart _ (by simp) _ reached
  · exact h.apart _ (by simp) _ (more reached)
/-- A function is any other term that takes the same type and is equal to it where both are given one new variable. -/
theorem eta_comes (depth : Nat) (less : Below world depth) : Compares (key% "eta (Checker, Term, Term, Comparer?) -> bool") world depth := by
  intro types s state one other x y h shares hx hy fits fits'
  have none : Since world types s state.objects types state.objects := .here h
  obtain ⟨shape, shaped, reads⟩ := hx.sight hide_sees
  obtain ⟨shape', shaped', reads'⟩ := hy.sight hide_sees
  refine Calls.right (function := function% "eta (Checker, Term, Term, Comparer?) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  cases one <;> simp only [Shaped] at shaped
  case lambda domain body =>
    obtain ⟨binder, a, b, rfl, ha, hb⟩ := shaped
    straight [reads]
    cases other <;> simp only [Shaped] at shaped'
    all_goals
      first
        | subst shaped'
        | obtain ⟨_, _, _, _, rfl, _⟩ := shaped'
        | obtain ⟨_, _, _, rfl, _⟩ := shaped'
        | obtain ⟨_, _, rfl, _⟩ := shaped'
      straight [reads']
    case lambda => exact none.no
    all_goals
      onward (less depth (by omega)).typed (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hy) fits'
      rintro t _ ⟨types1, objects1, rfl, since1, type, held1, typed, fits1⟩
      straight []
      onward (less depth (by omega)).computed (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact held1) fits1
      rintro z _ ⟨types2, objects2, rfl, since2, result, held2, computes⟩
      have since := since1.then since2
      obtain ⟨shape, shaped, reads⟩ := held2.sight hide_sees
      cases result <;> simp only [Shaped] at shaped
      case pi taken result =>
        obtain ⟨_, d, _, rfl, hd, -⟩ := shaped
        straight [reads]
        onward since2.stands.makes (state := State.mk _ _ _ _) (bound_made 0 _) fun sees held => held.seen sees
        rintro first _ ⟨types3, objects3, rfl, since3, held3⟩
        straight []
        onward applied_comes (state := State.mk _ _ _ _) (by exact since3.stands) (by exact hy.seen (since.then since3).sees) (by exact held3)
        rintro given _ ⟨types4, objects4, rfl, since4, held4⟩
        have after := since3.then since4
        have all := since.then after
        straight []
        have opened_fits : Fit world types4 1 (.apply _ (.bound 0)) := ⟨(all.fits fits').deeper (Nat.zero_le _), by simp [Fit]⟩
        ending bodies_equal_comes depth (less.under (by omega)) binder (state := State.mk _ _ _ _) (by exact since4.stands) (by exact shares) (by exact ha.seen all.sees) (by exact hb.seen all.sees) (by exact hd.seen after.sees) (by exact held4)
          (all.fits fits.1) (all.fits fits.2) (after.fits computes.2.1) opened_fits
        rintro _ _ ⟨types5, objects5, rfl, since5, yes, rfl, means⟩
        have last := after.then since5
        refine ⟨types5, _, rfl, since.then last, yes, rfl, fun is => ?_⟩
        obtain ⟨domains, id, fresh, same⟩ := means is
        have opened : ((Term.apply _ (.bound 0)).read id) = .apply _ (.free id) := congrArg (Term.apply · (.free id)) (Term.placed_none (Nat.le_of_eq fits'.closed))
        exact .function ((since2.then last).typed typed) (last.onward computes.1) (computes.since last).3 domains fresh.opened (opened ▸ same)
      all_goals
        first
          | subst shaped
          | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
          | obtain ⟨_, _, _, rfl, _⟩ := shaped
          | obtain ⟨_, _, rfl, _⟩ := shaped
        straight [reads]
        exact since.no
  all_goals
    first
      | subst shaped
      | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, rfl, _⟩ := shaped
    straight [reads]
    exact none.no

/-- What the facts of a structure say of it. -/
theorem One.whole {id : Int} {objects : List Object} {value : Value} (whole : world.Whole) (is : One world id objects value) (plain : Plain world id) :
    ∃ single, world.single id = some single ∧ single.plain = true ∧ ∃ block, Blocks objects block value ∧ block.parameters = single.parameters ∧ ∃ family case, block.families = [family] ∧ family.cases = [case] ∧ case.fields = single.fields := by
  obtain ⟨_, block, case, family, place, known, blocks, at_, own, none, cases_are, first⟩ := is
  obtain ⟨single, single_is, plain⟩ := plain
  have := One.single (objects := []) (value := .nothing) known at_ own none cases_are first
  rw [single_is] at this
  obtain rfl := Option.some.inj this
  obtain ⟨family', case', families, -, -⟩ := whole.plain id block known plain
  have : place = 0 ∧ family = family' := by
    rw [families] at at_
    cases place with
    | zero => exact ⟨rfl, by simpa using at_.symm⟩
    | succ => simp at at_
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨_, single_is, plain, block, blocks, rfl, family, case, families, cases_are, rfl⟩

/-- Two terms of a structure without fields. -/
theorem fieldless_equal_comes (whole : world.Whole) (depth : Nat) (less : Below world depth) : Compares (key% "fieldless_equal (Checker, Term, Term, Comparer?) -> bool") world depth := by
  intro types s state one other x y h shares hx hy fits fits'
  refine Calls.right (function := function% "fieldless_equal (Checker, Term, Term, Comparer?) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward (less depth (by omega)).typed (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hx) fits
  rintro t _ ⟨types1, objects1, rfl, since1, type, held1, typed, fits1⟩
  have structured (locals : List (String × Value)) : Calls (checking depth) (key% "structure_of (Checker, Term) -> InductiveFacts?") [.object s.checker, t] (State.mk locals state.globals objects1 state.world)
      (Comes world types1 s (State.mk locals state.globals objects1 state.world) fun types objects value => value = .nothing ∨ (∃ address, value = .object address) ∧ ∃ simple : Term, Computes world types type simple ∧ simple.head.is simple.head.id ∧ One world simple.head.id objects value ∧ Plain world simple.head.id) := by
    refine Calls.right (function := function% "structure_of (Checker, Term) -> InductiveFacts?") (by known) (by known) (by rfl) fun depth _ => ?_
    obtain ⟨steps, budget, depth_, fields⟩ := since1.stands.reads
    straight [fields, Site.fields, List.lookup]
    onward (less depth (by omega)).computed (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact held1) fits1
    rintro c _ ⟨types2, objects2, rfl, since2, simple, held2, computes⟩
    straight []
    onward head_is simple c (State.mk _ _ _ _) (by exact hide_sees) held2
    rintro lead _ ⟨rfl, hl⟩
    straight []
    ending structure_facts_is depth whole (State.mk _ _ _ _) (by exact since2.stands.shows) since2.stands.tells (by exact hl)
    rintro value _ ⟨rfl, is⟩
    exact ⟨types2, _, rfl, since2, is.imp _root_.id fun ⟨there, leads, one_, plain⟩ => ⟨there, simple, computes, leads, one_, plain⟩⟩
  straight []
  onward structured _
  rintro facts _ ⟨types2, objects2, rfl, since2, rfl | ⟨⟨address, rfl⟩, simple, computes, leads, facts, plain⟩⟩
  · straight [↓facts_absent.calls]
    exact (since1.then since2).no
  obtain ⟨single, single_is, plain, block, blocks, -, family, case, families, cases_are, count⟩ := facts.whole whole plain
  obtain ⟨address', words, _, _, _, _, _, counts, _, is, there, -, -, -, -, -, -, -, -, counts_are, all, -⟩ := blocks
  obtain rfl : address = address' := by simpa using is
  have part := part_is (hide_sees there (by nofun))
  rw [families] at all
  obtain ⟨list, items, rfl, list_there, long, each⟩ := all
  obtain ⟨item, item_at, inner, inners, rfl, inner_there, inner_long, inner_each⟩ := each 0 family rfl
  rw [cases_are] at inner_each
  obtain ⟨number, number_at, rfl⟩ := inner_each 0 case rfl
  straight [↓(facts_there _).calls, part, counts_are]
  onward places_list_item 1 (State.mk _ _ _ _) (by exact hide_sees list_there (by nofun))
  rintro found _ ⟨rfl, -, at_⟩
  cases item_at.symm.trans (at_ (by omega))
  straight []
  onward int_list_item 1 (State.mk _ _ _ _) (by exact hide_sees inner_there (by nofun))
  rintro found _ ⟨rfl, -, at_⟩
  cases number_at.symm.trans (at_ (by omega))
  straight [↓(same_ints _ _).calls]
  have since := since1.then since2
  refine ⟨fun none => ?_, fun _ => since.no⟩
  onward (less depth (by omega)).typed (state := State.mk _ _ _ _) (by exact since2.stands) (by exact shares) (by exact hy.seen since.sees) (since.fits fits')
  rintro t' _ ⟨types3, objects3, rfl, since3, type', held3, typed', fits3⟩
  straight []
  ending terms_equal_comes depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact since3.stands) (by exact shares) (by exact held1.seen (since2.then since3).sees) (by exact held3) ((since2.then since3).fits fits1) fits3
  rintro _ _ ⟨types4, objects4, rfl, since4, yes, rfl, means⟩
  have last := since3.then since4
  obtain ⟨levels, whole_⟩ := leads.whole
  exact ⟨types4, _, rfl, since.then last, yes, rfl, fun is => .fieldless single_is plain (by omega) ((since2.then last).typed typed) (since4.typed typed') (means is) (whole_ ▸ last.onward computes.1) (whole_ ▸ (computes.since last).3)⟩

/-- A structure's case given all its fields is any term of its type whose fields these are. -/
theorem structure_eta_comes (whole : world.Whole) (depth : Nat) (less : Below world depth) : Compares (key% "structure_eta (Checker, Term, Term, Comparer?) -> bool") world depth := by
  intro types s state one other x y h shares hx hy fits fits'
  have none : Since world types s state.objects types state.objects := .here h
  obtain ⟨steps, budget, depth_, fields⟩ := h.reads
  refine Calls.right (function := function% "structure_eta (Checker, Term, Term, Comparer?) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [fields, Site.fields, List.lookup]
  onward head_is one x (State.mk _ _ _ _) (by exact hide_sees) hx
  rintro lead _ ⟨rfl, hl⟩
  straight []
  onward constant_id_of (State.mk _ _ _ _) (by exact hide_sees) hl
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  onward declared_at_is depth one.head.id (State.mk _ _ _ _) (by exact h.shows) h.tells
  rintro d _ ⟨rfl, rfl | ⟨declared, known, says⟩⟩
  · straight [↓declaration_absent.calls]
    exact none.no
  obtain ⟨address, name, levels_, type_, kind, rfl, there, -, -, kinded⟩ := says
  have part := part_is (hide_sees there (by nofun))
  have leads : one.head.is one.head.id := Term.is_id.mp ⟨fun zero => by rw [zero, whole.unnamed] at known; exact (nomatch known), rfl⟩
  generalize kind_is : declared.kind = what at kinded
  cases kinded
  case case of_ owner place count named =>
    straight [↓(declaration_there _).calls, part, fields, Site.fields, List.lookup]
    obtain ⟨levels, constant⟩ := Named.is.mp named
    onward structure_facts_is depth whole (State.mk _ _ _ _) (by exact h.shows) h.tells (by exact constant)
    rintro facts _ ⟨rfl, rfl | ⟨⟨address2, rfl⟩, -, facts, plain⟩⟩
    · straight [↓facts_absent.calls]
      exact none.no
    straight [↓(facts_there _).calls]
    obtain ⟨single, single_is, plain, block, blocks, parameters, -⟩ := facts.whole whole plain
    obtain ⟨single_case, single_fields⟩ := whole.made _ _ _ _ _ known kind_is single_is
    have since0 := none
    straight []
    onward arguments_comes (state := State.mk _ _ _ _) (by exact h) (by exact hx)
    rintro given _ ⟨types1, objects1, rfl, since1, all⟩
    have counted := fun locals post => all.counts (State.mk locals state.globals objects1 state.world) hide_sees post
    obtain ⟨address', words, written, _, _, _, _, _, _, is, facts_there_, written_is, written_there, -⟩ := blocks
    obtain rfl : address2 = address' := by simpa using is
    have part1 := part_is (hide_sees (since1.sees facts_there_ (by nofun)) (by nofun))
    have part2 := part_is (hide_sees (since1.sees written_there (by nofun)) (by nofun))
    straight [part1, written_is, part2, List.lookup, ↓counted, ↓(added _ _).calls, ↓(same_ints _ _).calls]
    refine ⟨fun long => ?_, fun _ => since1.no⟩
    onward (less depth (by omega)).typed (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact hx.seen since1.sees) (since1.fits fits)
    rintro t _ ⟨types2, objects2, rfl, since2, type, held2, typed, fits2⟩
    straight []
    onward (less depth (by omega)).typed (state := State.mk _ _ _ _) (by exact since2.stands) (by exact shares) (by exact hy.seen (since1.then since2).sees) ((since1.then since2).fits fits')
    rintro t' _ ⟨types3, objects3, rfl, since3, type', held3, typed', fits3⟩
    straight []
    onward terms_equal_comes depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact since3.stands) (by exact shares) (by exact held2.seen since3.sees) (by exact held3) (since3.fits fits2) fits3
    rintro _ _ ⟨types4, objects4, rfl, since4, yes, rfl, same⟩
    have since := ((since1.then since2).then since3).then since4
    straight [↓(added _ _).calls, ↓(subtracted _ _).calls]
    refine ⟨fun is => ?_, fun _ => since.no⟩
    have same := same is
    refine (ranged _ _ _ _).mpr ?_
    straight []
    have ranges := since.stands.beside [.record "Range" [("from", .int 1), ("last", .int count)]]
    onward ranges.stands.makes (state := State.mk _ _ _ _) (range_list 1 count count (by omega) (State.hiding s.own _) objects4.length (by exact since.stands.fresh _)) fun sees items => items.seen sees
    rintro _ _ ⟨types5, objects5, rfl, since5, list, rfl, listed⟩
    have since5 := ranges.then since5
    have since' := since.then since5
    straight []
    refine Calls.go (all_ints (state := State.mk _ _ _ _) (kept := fun done objects => ∃ types', Since world types5 s objects5 types' objects ∧ (s.seen objects)[list]? = some (.list (ints 1 count)) ∧
        ∀ place < done, ∀ field, one.arguments[single.parameters + place]? = some field → Equal world (typedBy types') field (.projection of_ (place + 1) other))
      (fun _ _ is => hide_sees is.choose_spec.2.1 (by nofun)) ?each ⟨types5, .here since'.stands, listed, by nofun⟩) ?easy ?rest
    case easy => easily
    case each =>
      rintro less_ under done item ⟨locals, _, _, _⟩ at_ ⟨types', next, seen, before⟩ rfl rfl
      obtain ⟨low, rfl⟩ : done < count ∧ item = .int (done + 1) := by
        obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at_
        simp only [ints, List.length_map, List.length_range, List.getElem_map, List.getElem_range] at inside is
        exact ⟨inside, by rw [← is, Int.add_comm]⟩
      have since := since'.then next
      obtain ⟨given_at, items, rfl, given_there, given_long, each⟩ := all.seen ((((since2.then since3).then since4).then since5).then next).sees
      have inside : single.parameters + done < one.arguments.length := by omega
      obtain ⟨u, u_at, hu⟩ := each (single.parameters + done) one.arguments[single.parameters + done] (by simp [inside])
      refine Calls.right (function := _) (by known) (by known) (by rfl) fun last _ => ?_
      straight [↓(added _ _).calls]
      onward term_list_item _ _ (by exact hide_sees given_there (by nofun))
      rintro _ _ ⟨rfl, -, is⟩
      have is := is (by omega)
      rw [show ((block.parameters : Int) + (done + 1) - 1).toNat = single.parameters + done by omega, u_at] at is
      obtain rfl := Option.some.inj is
      straight []
      onward Stands.makes (state := State.mk _ _ _ _) (holds := fun objects value => Held objects (.projection of_ (done + 1) other) value) (by exact next.stands) (projection_made (done + 1) (State.hiding s.own _) (by exact named.seen since.sees) (by exact hy.seen since.sees)) fun sees held => held.seen sees
      rintro projected _ ⟨types6, objects6, rfl, since6, held6⟩
      straight []
      refine Calls.ends_so (terms_equal_comes last (less.under (by omega)) (state := State.mk _ _ _ _) (by exact since6.stands) (by exact shares) (by exact hu.seen since6.sees) (by exact held6)
        (since6.fits (since.fits ((one.heads fits).2 _ (List.getElem_mem _)))) (show Fit world types6 0 (.projection of_ (done + 1) other) from ⟨by omega, since6.fits (since.fits fits')⟩)) ?_
      rintro _ _ ⟨types7, objects7, rfl, since7, yes, rfl, means⟩
      have more := since6.then since7
      refine ⟨yes, _, rfl, rfl, types7, next.then more, more.sees seen (by nofun), fun place less field at_field => ?_⟩
      cases yes with
      | false => exact more.later (before place (by simpa using less) field at_field)
      | true =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using less) with less | rfl
        · exact more.later (before place less field at_field)
        · obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp at_field; exact means rfl
    case rest =>
      rintro _ _ ⟨yes, done, objects6, rfl, rfl, ⟨types6, since6, _, fields_⟩, whole_⟩
      have last := since5.then since6
      straight []
      refine ⟨types6, since'.then since6, yes, rfl, fun is => ?_⟩
      have fields_ := fun place low => fields_ place (by rw [whole_ is]; simpa [ints] using low)
      obtain ⟨levels', one_is⟩ := leads.whole
      have cut : one = (Term.constant single.case levels').applied (one.arguments.take single.parameters ++ one.arguments.drop single.parameters) := by rw [List.take_append_drop, single_case]; exact one_is
      have typed := ((since3.then since4).then last).typed typed
      rw [cut] at typed ⊢
      refine .structure single_is plain (by simp; omega) (by simp; omega) typed ((since4.then last).typed typed') (last.later same) fun place field at_ => ?_
      rw [List.getElem?_drop] at at_
      exact fields_ place (by have := (List.getElem?_eq_some_iff.mp at_).1; omega) field at_
  all_goals
    straight [↓(declaration_there _).calls, part]
    exact none.no

/-! ### In both orders, and one rule after the other -/

theorem both_ways_comes (key : String) (depth : Nat) (rule : ∀ less, less < depth → Compares key world less) {one other : Term} {x y : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared)
    (hx : Held (s.seen state.objects) one x) (hy : Held (s.seen state.objects) other y) (fits : Fit world types 0 one) (fits' : Fit world types 0 other) :
    Calls (checking depth) (key% "both_ways (Checker, Term, Term, Comparer?, (Checker, Term, Term, Comparer?) -> bool) -> bool") [.object s.checker, x, y, .nothing, .function key []] state (Comes world types s state (Equals world one other)) := by
  refine Calls.right (function := function% "both_ways (Checker, Term, Term, Comparer?, (Checker, Term, Term, Comparer?) -> bool) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
  onward rule depth (by omega) (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hx) (by exact hy) fits fits'
  rintro _ _ ⟨types1, objects1, rfl, since1, yes, rfl, means⟩
  straight []
  refine ⟨fun is => ⟨types1, since1, yes, rfl, means⟩, fun _ => ?_⟩
  refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
  ending rule depth (by omega) (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact hy.seen since1.sees) (by exact hx.seen since1.sees) (since1.fits fits') (since1.fits fits)
  rintro _ _ ⟨types2, objects2, rfl, since2, yes, rfl, means⟩
  exact ⟨types2, _, rfl, since1.then since2, yes, rfl, fun is => .turned (means is)⟩
theorem unlike_equal_comes (whole : world.Whole) (depth : Nat) (less : Below world depth) : Compares (key% "unlike_equal (Checker, Term, Term, Comparer?) -> bool") world depth := by
  intro types s state one other x y h shares hx hy fits fits'
  refine Calls.right (function := function% "unlike_equal (Checker, Term, Term, Comparer?) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward both_ways_comes _ depth (fun less_ _ => literal_opened_comes whole less_ (less.under (by omega))) (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hx) (by exact hy) fits fits'
  rintro _ _ ⟨types1, objects1, rfl, since1, yes, rfl, means⟩
  cases yes
  case true =>
    straight []
    exact ⟨types1, since1, true, rfl, means⟩
  straight []
  onward both_ways_comes _ depth (fun less_ _ => eta_comes less_ (less.under (by omega))) (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact hx.seen since1.sees) (by exact hy.seen since1.sees) (since1.fits fits) (since1.fits fits')
  rintro _ _ ⟨types2, objects2, rfl, since2, yes, rfl, means⟩
  have since := since1.then since2
  cases yes
  case true =>
    straight []
    exact ⟨types2, since, true, rfl, means⟩
  straight []
  onward both_ways_comes _ depth (fun less_ _ => structure_eta_comes whole less_ (less.under (by omega))) (state := State.mk _ _ _ _) (by exact since2.stands) (by exact shares) (by exact hx.seen since.sees) (by exact hy.seen since.sees) (since.fits fits) (since.fits fits')
  rintro _ _ ⟨types3, objects3, rfl, since3, yes, rfl, means⟩
  have since := since.then since3
  cases yes
  case true =>
    straight []
    exact ⟨types3, since, true, rfl, means⟩
  straight []
  ending fieldless_equal_comes whole depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact since3.stands) (by exact shares) (by exact hx.seen since.sees) (by exact hy.seen since.sees) (since.fits fits) (since.fits fits')
  rintro _ _ ⟨types4, objects4, rfl, since4, is⟩
  exact ⟨types4, _, rfl, since.then since4, is⟩

/-! ### Definitions unfolded, the later first -/

/-- When a term's head was declared, if it unfolds. -/
theorem unfolding_place_is (whole : world.Whole) (depth : Nat) {term : Term} {x : Value} (state : State) (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) term x) :
    Calls (checking depth) (key% "unfolding_place (Checker, Term) -> int") [.object s.checker, x] state (Right fun value after => after = state ∧ ∃ place : Int, value = .int place) := by
  obtain ⟨steps, budget, depth_, fields⟩ := h.reads
  refine Calls.right (function := function% "unfolding_place (Checker, Term) -> int") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward head_is term x (State.mk _ _ _ _) (by exact hide_sees) hx
  rintro lead _ ⟨rfl, hl⟩
  generalize term.head = leading at hl
  obtain ⟨shape, shaped, reads⟩ := hl.sight hide_sees
  cases leading <;> simp only [Shaped] at shaped
  case constant id levels =>
    obtain ⟨name, list, rfl, -⟩ := shaped
    straight [reads, fields, Site.fields, List.lookup]
    onward declared_at_is depth id (State.mk _ _ _ _) (by exact h.shows) h.tells
    rintro d _ ⟨rfl, rfl | ⟨declared, known, says⟩⟩
    · straight [↓declaration_absent.calls]
    have says' := says
    obtain ⟨address, _, _, _, _, rfl, -⟩ := says'
    straight [↓(declaration_there _).calls]
    onward unfolding_is (State.mk _ _ _ _) (by exact hide_sees) says
    rintro value _ ⟨rfl, rfl | ⟨body, -, held⟩⟩
    · straight [↓(term_missing (.inl ⟨rfl, rfl⟩)).calls]
    · obtain ⟨address, rfl⟩ := held.address
      straight [↓(term_missing (.inr ⟨⟨address, rfl⟩, rfl⟩)).calls]
  all_goals
    first
      | subst shaped
      | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, rfl, _⟩ := shaped
    straight [reads]
end Language.Kernel
