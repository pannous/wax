/- The rule for a field of a value: its type is the one the case gives it, the parameters and the fields before it put in. -/
import concluding
import projecting
import judging
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types : List Term} {s : Site}

theorem Fit.under (count : Nat) : ∀ {term : Term} {depth}, Fit world types depth term → Fit world types (depth + count) (term.under count) := by
  induction count with
  | zero => intro term depth h; cases term <;> exact h
  | succ count ih =>
    intro term depth h
    cases term with
    | pi _ body => have := ih (term := body) h.2; rwa [Nat.add_right_comm] at this
    | _ => exact h.deeper (Nat.le_add_right _ _)

/-- The type left of a case's after its first fields, each a projection of the value `of`. -/
def FieldsPast (world : World) (hypotheses : Hypotheses) (owner : Int) (of : Term) (proof : Prop) (start : Term) : Nat → Term → Prop
  | 0, rest => rest = start
  | done + 1, rest => ∃ domain body, FieldsPast world hypotheses owner of proof start done (.pi domain body) ∧ (proof → 0 < body.loose → Proposition world hypotheses domain) ∧ rest = body.placed [.projection owner (done + 1) of] 0
theorem Since.kept {objects after : List Object} {types' : List Term} (h : Since world types s objects types' after) : Later (typedBy types) (typedBy types') := by
  obtain ⟨⟨more, rfl⟩, _⟩ := h; exact typedBy_later _ _
theorem FieldsPast.later {before after : Hypotheses} (more : Later before after) {owner : Int} {of start : Term} {proof : Prop} : ∀ {done : Nat} {rest : Term}, FieldsPast world before owner of proof start done rest → FieldsPast world after owner of proof start done rest
  | 0, _, is => is
  | _ + 1, _, ⟨domain, body, reached, sound, is⟩ => ⟨domain, body, reached.later more, fun proves loose => (sound proves loose).later more, is⟩
theorem FieldsPast.fielded {hypotheses : Hypotheses} {owner : Int} {of start result : Term} {proof : Prop} : ∀ {done left : Nat} {rest : Term}, FieldsPast world hypotheses owner of proof start done rest → Fielded world hypotheses owner of proof done left rest result →
    Fielded world hypotheses owner of proof 0 (done + left) start result
  | 0, left, _, is, fielded => by cases is; rwa [Nat.zero_add]
  | done + 1, left, _, ⟨_, _, reached, sound, is⟩, fielded => by
    subst is
    have := reached.fielded (.later sound fielded)
    rwa [show done + (left + 1) = done + 1 + left by omega] at this

theorem under_comes (count : Nat) {term : Term} {x : Value} {state : State} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) term x) :
    Calls exported (key% "body_under (Term, int) -> Term") [x, .int count] state (Comes world types s state fun _ => (Held · (term.under count))) :=
  h.makes (body_under_is count term x (state.hiding s.own) hx) fun sees held => held.seen sees
theorem all_instantiated_comes {body : Term} {values : List Term} {b list : Value} {state : State} (h : Stands world types s state.objects) (closed : ∀ value ∈ values, value.loose = 0) (hb : Held (s.seen state.objects) body b) (hv : AllHeld (s.seen state.objects) values list) :
    Calls exported (key% "instantiated_all (Term, list<Term>) -> Term") [b, list] state (Comes world types s state fun _ => (Held · (body.placed values 0))) :=
  h.makes (instantiated_all_is (state.hiding s.own) closed hb hv) fun sees held => held.seen sees
theorem projected_comes {owner : Int} {of : Term} {x y : Value} (field : Int) {state : State} (h : Stands world types s state.objects) (hx : Named (s.seen state.objects) owner x) (hy : Held (s.seen state.objects) of y) :
    Calls exported (key% "projection (Term, int, Term) -> Term") [x, .int field, y] state (Comes world types s state fun _ => (Held · (.projection owner field of))) :=
  h.makes (projection_made field (state.hiding s.own) hx hy) fun sees held => held.seen sees

macro "fielding% " name:str : term => `(variable% $name ∈ "projection_rule (Checker, Term, int, Checked) -> Checked")
/-- What the walk past the fields before the asked one keeps. -/
def Reaching (world : World) (types : List Term) (s : Site) (state : State) (owner : Int) (of : Term) (sound : Prop) (start : Term) (y x : Value) (field : Nat) (proof : Bool) (now : State) : Prop :=
  ∃ types' objects', ∃ done : Nat, ∃ v rest, Since world types s state.objects types' objects' ∧ now.objects = objects' ∧ now.globals = state.globals ∧ now.world = state.world ∧
    now.read (fielding% "c") = some (.object s.checker) ∧ now.read (fielding% "structure") = some y ∧ now.read (fielding% "field") = some (.int (field + 1)) ∧ now.read (fielding% "of") = some x ∧
    now.read (fielding% "proof") = some (.truth proof) ∧ now.read (fielding% "rest") = some v ∧ now.read (fielding% "at") = some (.int (done + 1)) ∧ done ≤ field ∧
    Held (s.seen objects') rest v ∧ Fit world types' 0 rest ∧ FieldsPast world (typedBy types') owner of sound start done rest
theorem projection_rule_comes (whole : world.Whole) (depth : Nat) (less : Below world depth) {owner field : Int} {of : Term} {y j : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared)
    (named : Named (s.seen state.objects) owner y) (judged : Judgement world s.names of types (s.seen state.objects) j) :
    Calls (checking depth) (key% "projection_rule (Checker, Term, int, Checked) -> Checked") [.object s.checker, y, .int field, j] state (Comes world types s state (Judgement world s.names (.projection owner field of))) := by
  obtain ⟨type, one, x1, y1, rfl, there, hx1, hy1, typed, fits, fits_type⟩ := judged.parts
  have differs (one other : Int) : Gives exported (key% "!= (int, int) -> bool") [.int one, .int other] (.truth (one ≠ other)) := by word_does []
  refine Calls.right (function := function% "projection_rule (Checker, Term, int, Checked) -> Checked") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  onward (less depth (by omega)).computed (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hy1) fits_type
  rintro z _ ⟨types1, objects1, rfl, since1, result, held1, computes⟩
  have named1 := named.seen since1.sees
  obtain ⟨old, constant⟩ := Named.is.mp named1
  obtain ⟨shape, ⟨name, list, rfl, -⟩, reads⟩ := constant.sight hide_sees
  have names : ∀ locals, Calls exported (key% "constant_name (Term) -> text") [y] ⟨locals, state.globals, objects1, state.world⟩ (Right fun value after => after = ⟨locals, state.globals, objects1, state.world⟩ ∧ value = .text name) := fun locals => by
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [reads]
  straight []
  onward names _
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  onward head_is _ _ (State.mk _ _ _ _) (by exact hide_sees) held1
  rintro lead _ ⟨rfl, hl⟩
  straight []
  onward is_constant_of (State.mk _ _ _ _) (by exact hide_sees) hl named1
  rintro _ _ ⟨rfl, rfl⟩
  straight [↓(inverted _).calls]
  refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun leads => ?_⟩
  have leads : result.head.is owner := by simpa using leads
  obtain ⟨levels, lead_is, real⟩ := leads
  straight []
  onward head_is _ _ (State.mk _ _ _ _) (by exact hide_sees) held1
  rintro lead2 _ ⟨rfl, hl2⟩
  rw [lead_is] at hl2
  straight []
  onward constant_levels_is (State.mk _ _ _ _) (by exact hide_sees) hl2
  rintro _ _ ⟨rfl, given, rfl, given_there⟩
  obtain ⟨steps1, budget1, depth1, fields1⟩ := since1.stands.reads
  straight [fields1, Site.fields, List.lookup]
  onward one_case_facts_is depth _ (by exact since1.stands.shows) since1.stands.tells named1
  rintro value _ ⟨rfl, rfl | ⟨⟨address, rfl⟩, -, block, case, family, place, known, says, at_, is, indices_none, cases_are, first⟩⟩
  · straight [↓facts_absent.calls]
    exact ⟨refused_never (by rfl), by easily⟩
  have single := One.single (objects := []) (value := .nothing) known at_ is indices_none cases_are first
  obtain ⟨declared, declared_is, long⟩ := (whole.structures _ _ single).2
  have fits_result := computes.2
  have applied_is : result = (Term.constant owner levels).applied result.arguments := by rw [← lead_is]; exact result.taken_apart.symm
  have parts_fit := Term.heads result fits_result
  have long : levels.length = block.levels.length := by
    have := parts_fit.1; rw [lead_is] at this
    exact (this _ declared_is).trans long
  obtain ⟨address', record, written, levels_, families, constants, indices, counts, ids, same, there', block_is, block_there, named_levels, families_there, types_is, constants_there, -, -, counts_is, counts_there, -⟩ := _root_.id says
  cases same
  straight [↓(facts_there _).calls]
  onward arguments_comes (state := State.mk _ _ _ _) (by exact since1.stands) held1
  rintro list1 _ ⟨types2, objects2, rfl, since2, all1⟩
  straight []
  refine (all1.counts _ (by exact hide_sees) _).mpr ?_
  have since := since1.then since2
  straight [part_is (hide_sees (since2.sees there' (by nofun)) (by nofun)), block_is, part_is (hide_sees (since2.sees block_there (by nofun)) (by nofun)), List.lookup, ↓(differs _ _).calls]
  refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun counted => ?_⟩
  have counted : result.arguments.length = block.parameters := Int.ofNat.inj (by simpa using counted)
  onward own_place_is (state := State.mk _ _ _ _) (by exact hide_sees) (says.seen since2.sees) at_ is first real (named.seen since.sees)
  rintro _ _ ⟨rfl, rfl⟩
  obtain ⟨list2, items, rfl, listed, -, each⟩ := counts_there.item
  straight [part_is (hide_sees (since2.sees there' (by nofun)) (by nofun)), counts_is]
  onward places_list_item (place + 1) (State.mk _ _ _ _) (by exact hide_sees (since2.sees listed (by nofun)) (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((place : Int) + 1 - 1).toNat = place by omega] at item_at
  have cases_there := each _ _ item_at _ at_
  obtain ⟨list3, items', rfl, listed', -, each'⟩ := cases_there.item
  straight []
  onward int_list_item 1 (State.mk _ _ _ _) (by exact hide_sees (since2.sees listed' (by nofun)) (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  obtain ⟨other, at', rfl⟩ := each' _ _ (item_at (by omega))
  rw [cases_are] at at'; cases at'
  straight [↓(below _ _).calls, ↓(above _ _).calls]
  refine ⟨fun low => ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun high => absurd low (by omega)⟩, fun high => ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun inside => ?_⟩⟩
  obtain ⟨field, rfl⟩ : ∃ place : Nat, field = place + 1 := ⟨(field - 1).toNat, by omega⟩
  onward is_proposition_comes depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact since2.stands) (by exact shares) (by exact held1.seen since2.sees) (since2.fits fits_result)
  rintro _ _ ⟨types3, objects3, rfl, since3, proof, sort, level, rfl, typed_sort, equal_sort, proves⟩
  have onto := since2.then since3
  obtain ⟨list4, items4, rfl, listed4, -, each4⟩ := families_there.item
  straight [part_is (hide_sees (onto.sees there' (by nofun)) (by nofun)), block_is, part_is (hide_sees (onto.sees block_there (by nofun)) (by nofun)), List.lookup]
  onward family_list_item (place + 1) (State.mk _ _ _ _) (by exact hide_sees (onto.sees listed4 (by nofun)) (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((place : Int) + 1 - 1).toNat = place by omega] at item_at
  obtain ⟨other, at', address5, name5, type5, cases5, rfl, there5, -, cases_there⟩ := each4 _ _ item_at
  cases at_.symm.trans at'
  obtain ⟨list6, items6, rfl, listed6, -, each6⟩ := cases_there.item
  straight [part_is (hide_sees (onto.sees there5 (by nofun)) (by nofun)), List.lookup]
  onward written_list_item 1 (State.mk _ _ _ _) (by exact hide_sees (onto.sees listed6 (by nofun)) (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  obtain ⟨other, at', address7, name7, type7, rfl, there7, case_type⟩ := each6 _ _ (item_at (by omega))
  rw [cases_are] at at'; cases at'
  straight [part_is (hide_sees (onto.sees there7 (by nofun)) (by nofun)), part_is (hide_sees (onto.sees there' (by nofun)) (by nofun)), block_is, part_is (hide_sees (onto.sees block_there (by nofun)) (by nofun)), List.lookup]
  onward levels_comes (names := block.levels) (levels := levels) (state := State.mk _ _ _ _) (by exact since3.stands) long (by exact case_type.seen onto.sees) (by exact named_levels.seen onto.sees) (by exact ⟨_, rfl, onto.sees given_there (by nofun)⟩)
  rintro leveled _ ⟨types4, objects4, rfl, since4, held4⟩
  have onto4 := onto.then since4
  straight [part_is (hide_sees (onto4.sees there' (by nofun)) (by nofun)), block_is, part_is (hide_sees (onto4.sees block_there (by nofun)) (by nofun)), List.lookup]
  onward under_comes block.parameters (state := State.mk _ _ _ _) (by exact since4.stands) (by exact held4)
  rintro opened _ ⟨types5, objects5, rfl, since5, held5⟩
  have onto5 := onto4.then since5
  straight []
  onward arguments_comes (state := State.mk _ _ _ _) (by exact since5.stands) (by exact held1.seen onto5.sees)
  rintro list7 _ ⟨types6, objects6, rfl, since6, all6⟩
  have onto6 := onto5.then since6
  straight []
  have fit_arguments : ∀ value ∈ result.arguments, Fit world types6 0 value := fun value at_ => onto6.fits (parts_fit.2 value at_)
  onward all_instantiated_comes (state := State.mk _ _ _ _) (by exact since6.stands) (Fit.all_closed fit_arguments) (by exact held5.seen since6.sees) (by exact all6)
  rintro start _ ⟨types7, objects7, rfl, since7, held7⟩
  have onto7 := onto6.then since7
  generalize begins : (((case.type.given block.levels levels).under block.parameters).placed result.arguments 0) = begin at held7
  have fit_begin : Fit world types7 0 begin := by
    rw [← begins]
    refine Fit.placed (fun value at_ => since7.fits (fit_arguments value at_)) ?_
    rw [counted]
    exact Fit.under _ ((((whole.structures _ _ single).1).anywhere types7).given _ _)
  straight []
  refine Meets.turns (Reaching world types7 s ⟨[], state.globals, objects7, state.world⟩ owner of (level.Same .zero) begin y x1 field proof) ?_ _
    ⟨types7, objects7, 0, start, begin, .here since7.stands, rfl, rfl, rfl, by reads, by reads, by reads, by reads, by reads, by reads, by reads, Nat.zero_le _, held7, fit_begin, rfl⟩
  rintro ⟨locals, _, _, _⟩ ⟨types8, objects8, done, v, rest, since8, rfl, rfl, rfl, c_is, structure_is, field_is, of_is, proof_is, rest_is, at_is, within, hv, fit_rest, reached⟩
  have onto8 := onto7.then since8
  have all8 := since1.then onto8
  obtain ⟨shape, shaped, reads⟩ := hv.sight hide_sees
  turning [at_is, field_is, rest_is, reads, ↓(below _ _).calls]
  refine ⟨fun low => ?_, fun over => ?_⟩
  · cases rest <;> simp only [Shaped] at shaped
    case pi domain body =>
      obtain ⟨binder, d, b, rfl, hd, hb⟩ := shaped
      obtain ⟨_, parts⟩ := (hb.seen hide_sees).parts
      cases proof
      case' false =>
        turning [at_is, field_is, rest_is, proof_is, reads]
        have since9 := Since.here since8.stands
        have sound : level.Same .zero → 0 < body.loose → Proposition world (typedBy types8) domain := fun same => by simpa using proves.mpr same
      case' true =>
        turning [at_is, field_is, rest_is, proof_is, reads]
        refine There.here (parts _ rfl).2.1 ?_
        turning [↓(above _ _).calls]
        refine ⟨fun loose => ?_, fun bound => ?_⟩
        case' refine_2 =>
          have since9 := Since.here since8.stands
          have sound : level.Same .zero → 0 < body.loose → Proposition world (typedBy types8) domain := fun _ loose => by omega
        case' refine_1 =>
          refine There.here c_is ?_
          onward is_proposition_comes depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact since8.stands) (by exact shares) (by exact hd) fit_rest.1
          rintro _ _ ⟨types9, objects9, rfl, since9, yes, sort', level', rfl, typed_domain, equal_domain, lies⟩
          turning [↓(inverted _).calls]
          refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun is => ?_⟩
          have sound : level.Same .zero → 0 < body.loose → Proposition world (typedBy types9) domain := fun _ _ => .is typed_domain equal_domain (lies.mp (by simpa using is))
          refine There.here (value := b) (by simp [State.read, State.write, lookup_replaced]) ?_
          refine There.here (by carried structure_is) ?_
          refine There.here (by carried at_is) ?_
          refine There.here (by carried of_is) ?_
        case' refine_2 =>
          turning []
          refine There.here structure_is ?_
          refine There.here at_is ?_
          refine There.here of_is ?_
      case' false =>
        refine There.here structure_is ?_
        refine There.here of_is ?_
      all_goals
        have all9 := all8.then since9
        onward projected_comes (done + 1) (state := State.mk _ _ _ _) (by exact since9.stands) (by exact named.seen all9.sees) (by exact hx1.seen all9.sees)
        rintro made _ ⟨types10, objects10, rfl, since10, held10⟩
        turning []
        onward instantiated_comes (value := .projection owner (done + 1) of) (state := State.mk _ _ _ _) (by exact since10.stands) (by exact fits.closed) (by exact hb.seen (since9.then since10).sees) (by exact held10)
        rintro next _ ⟨types11, objects11, rfl, since11, held11⟩
        have onto := since9.then (since10.then since11)
        turning []
        refine There.here (by carried at_is) ?_
        turning [↓(added _ _).calls]
        exact ⟨types11, objects11, done + 1, next, _, since8.then onto, rfl, rfl, rfl, by carried c_is, by carried structure_is, by carried field_is, by carried of_is, by carried proof_is, by simp [State.read, State.write, lookup_replaced],
          by simp [State.read, State.write, lookup_replaced], by omega, held11, onto.fits (fit_rest.2.placed (values := [.projection owner (done + 1) of]) (by simpa using ⟨by omega, all8.fits fits⟩)),
          domain, body, reached.later onto.kept, fun same loose => (sound same loose).later (since10.then since11).kept, rfl⟩
    all_goals
      first
        | subst shaped
        | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
        | obtain ⟨_, _, _, rfl, _⟩ := shaped
        | obtain ⟨_, _, rfl, _⟩ := shaped
      turning [at_is, field_is, rest_is, reads]
      exact ⟨refused_never (by rfl), by easily⟩
  · have : done = field := by omega
    subst this
    cases rest <;> simp only [Shaped] at shaped
    case pi domain body =>
      obtain ⟨binder, d, b, rfl, hd, hb⟩ := shaped
      cases proof
      case' false =>
        turning [at_is, field_is, rest_is, proof_is, reads]
        have since9 := Since.here since8.stands
        have sound : level.Same .zero → Proposition world (typedBy types8) domain := fun same => by simpa using proves.mpr same
      case' true =>
        turning [at_is, field_is, rest_is, proof_is, reads]
        refine There.here c_is ?_
        onward is_proposition_comes depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact since8.stands) (by exact shares) (by exact hd) fit_rest.1
        rintro _ _ ⟨types9, objects9, rfl, since9, yes, sort', level', rfl, typed_domain, equal_domain, lies⟩
        turning [↓(inverted _).calls]
        refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun is => ?_⟩
        have sound : level.Same .zero → Proposition world (typedBy types9) domain := fun _ => .is typed_domain equal_domain (lies.mp (by simpa using is))
      case' true =>
        refine There.here (by carried c_is) ?_
        refine There.here (by carried structure_is) ?_
        refine There.here (by carried field_is) ?_
        refine There.here (by carried of_is) ?_
      case' false =>
        refine There.here c_is ?_
        refine There.here structure_is ?_
        refine There.here of_is ?_
      all_goals
        have all9 := all8.then since9
        onward projected_comes (done + 1) (state := State.mk _ _ _ _) (by exact since9.stands) (by exact named.seen all9.sees) (by exact hx1.seen all9.sees)
        rintro made _ ⟨types10, objects10, rfl, since10, held10⟩
        turning []
        refine There.here (value := d) (by simp [State.read, State.write, lookup_replaced]) ?_
        have onto := since9.then since10
        have all10 := all8.then onto
        have typed_field : Typed world (typedBy types10) (.projection owner (done + 1) of) domain :=
          .field (all10.typed typed) ((onto7.then (since8.then onto)).onward (applied_is ▸ computes.1)) (applied_is ▸ (computes.since (onto7.then (since8.then onto))).3) single counted
            (((((since4.then since5).then since6).then since7).then (since8.then onto)).typed (applied_is ▸ typed_sort)) (((((since4.then since5).then since6).then since7).then (since8.then onto)).onward equal_sort)
            (by have := FieldsPast.fielded (reached.later onto.kept) (.here fun same => (sound same).later since10.kept); rw [← begins] at this; exact this)
        onward concluded_comes (state := State.mk _ _ _ _) (by exact since10.stands) (by exact held10) (by exact hd.seen onto.sees) typed_field ⟨by omega, all10.fits fits⟩ (onto.fits fit_rest.1) judged.owns
        rintro value _ ⟨types11, objects11, rfl, since11, judged11⟩
        turning []
        exact ⟨types11, all10.then since11, judged11⟩
    all_goals
      first
        | subst shaped
        | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
        | obtain ⟨_, _, _, rfl, _⟩ := shaped
        | obtain ⟨_, _, rfl, _⟩ := shaped
      turning [at_is, field_is, rest_is, reads]
      exact ⟨refused_never (by rfl), by easily⟩
rests_on projection_rule_comes
end Language.Kernel
