/- Every type a block has for a container, and each of its cases, turned back in a term: `contained` (wax/kernel/recursors.wax). -/
import container_turned
import key_places
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)} {m : Making}

/-! ### What is read all the while -/

/-- What `contained` reads of the record: the checker, the parameters and the map of containers, as they stand among these objects. -/
structure Backs (world : World) (s : Site) (m : Making) (types : List Term) (objects : List Object) (R T : Nat) (p : Nat × Nat × Nat) (fields : List (String × Value)) (keys : List Int) (values slots : List Value) : Prop where
  checker : fields.lookup "c" = some (.object s.checker)
  turned : fields.lookup "turned" = some (.object T)
  parameters : ∃ list, fields.lookup "parameters" = some list ∧ Each objects (Binding objects) m.parameters list
  map : ∀ {after : List Object}, (∀ one ∈ mapped "map<int, Turned>" T p keys values slots, after[one.1]? = some one.2) → MapOf "map<int, Turned>" after keys values T p
  says : Turnings objects m.containers keys values
  typed : ∀ key ∈ m.scope, ∃ type, typedBy types key = some type
  fits : ∀ one ∈ m.containers, Fit world [] 0 one.2.is
/-- A later state: the record and the map still stand, and what is read of them. -/
structure Backs.Now {world : World} {s : Site} {m : Making} {types0 : List Term} {objects0 : List Object} {R T : Nat} {p : Nat × Nat × Nat} {fields : List (String × Value)} {keys : List Int} {values slots : List Value} (_ : Backs world s m types0 objects0 R T p fields keys values slots)
    (types : List Term) (held : List (Nat × Object)) (objects : List Object) : Prop where
  beside : Beside world types s held objects
  within : ∀ one ∈ closing R T p fields keys values slots, one ∈ held
  sees : Sees objects0 ((s.by held).seen objects)
  later : Later (typedBy types0) (typedBy types)
section
variable {types0 : List Term} {objects0 objects : List Object} {R T : Nat} {p : Nat × Nat × Nat} {fields : List (String × Value)} {keys : List Int} {values slots : List Value} {backs : Backs world s m types0 objects0 R T p fields keys values slots}
theorem Backs.Now.goes (now : backs.Now types held objects) {objects' : List Object} (since : Since world types (s.by held) objects types' objects') (h : Beside world types' s held objects') : backs.Now types' held objects' :=
  ⟨h, now.within, Sees.then now.sees since.sees, fun is => since.extends (now.later is)⟩
theorem Backs.Now.map (now : backs.Now types held objects) : MapOf "map<int, Turned>" objects keys values T p :=
  backs.map fun one among => now.beside.is (now.within one (List.mem_cons_of_mem _ among))
theorem Backs.Now.record (now : backs.Now types held objects) : (R, .record "Making" fields) ∈ held := now.within _ List.mem_cons_self
theorem Backs.Now.outside (now : backs.Now types held objects) {id : Int} (new : typedBy types id = none) : id ∉ m.scope := fun among => by
  obtain ⟨type, is⟩ := backs.typed id among
  rw [now.later is] at new; cases new
end

/-- What a term is turned back into. -/
def TurnsTo (world : World) (m : Making) (term : Term) (types : List Term) (objects : List Object) (value : Value) : Prop := ∃ made, m.Turns world (typedBy types) term made ∧ Held objects made value ∧ Fit world types 0 made
/-- A function value that turns every term back. -/
def TurnsUnder (program : Program) (backs : Backs world s m types0 objects0 R T p fields keys values slots) (key : String) (caught : List (String × Value)) : Prop :=
  ∀ {types : List Term} {held : List (Nat × Object)} {term : Term} {x : Value} {state : State}, backs.Now types held state.objects → Held ((s.by held).seen state.objects) term x → Fit world types 0 term → Calls program key [x] state (ComesBeside world types s held state (TurnsTo world m term)) caught
/-- What a binder's body is turned back into, read with a variable of the domain. -/
def BodyTurned (world : World) (m : Making) (domain body : Term) (types : List Term) (objects : List Object) (value : Value) : Prop := ∃ key made, m.Turns world (typedBy types) (body.read key) made ∧ typedBy types key = some domain ∧ key ∉ body.frees ∧ key ∉ m.scope ∧
  Held objects (made.enclosed key false 0) value ∧ Fit world types 1 (made.enclosed key false 0)
section
variable {types0 : List Term} {objects0 : List Object} {R T : Nat} {p : Nat × Nat × Nat} {fields : List (String × Value)} {keys : List Int} {values slots : List Value} {backs : Backs world s m types0 objects0 R T p fields keys values slots}
/-- `body_read`. -/
theorem body_turned_goes (depth : Nat) {key : String} {caught : List (String × Value)} (reads : ∀ less < depth, TurnsUnder (checking less) backs key caught) {domain body : Term} {binder : String} {x y : Value} {state : State} (now : backs.Now types held state.objects)
    (hx : Held ((s.by held).seen state.objects) domain x) (hy : Held ((s.by held).seen state.objects) body y) (domain_fits : Fit world types 0 domain) (fits : Fit world types 1 body) :
    Calls (checking depth) (key% "body_read (Checker, text, Term, Term, (Term) -> Term) -> Term") [.object s.checker, .text binder, x, y, .function key caught] state (ComesBeside world types s held state (BodyTurned world m domain body)) := by
  refine Calls.right (function := function% "body_read (Checker, text, Term, Term, (Term) -> Term) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward Beside.supposes binder (state := State.mk _ _ _ _) (by exact now.beside) (by exact hx) domain_fits
  rintro bound _ ⟨types1, objects1, rfl, since1, h1, id, new, varies, known⟩
  have variable_fits : Fit world types1 0 (.free id) := ⟨_, known⟩
  straight []
  onward Beside.placed (value := .free id) (state := State.mk _ _ _ _) (by exact h1) rfl (by exact hy.seen since1.sees) (by exact varies.held)
  rintro opened _ ⟨types2, objects2, rfl, since2, h2, opened_⟩
  straight []
  given_function
  refine (reads depth (by omega) (state := State.mk _ _ _ _) (by exact (now.goes since1 h1).goes since2 h2) (by exact opened_) (Fit.placed (values := [.free id]) (by simpa using since2.fits variable_fits) (since2.fits (since1.fits fits)))).then ?_
  rintro (value_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
  obtain ⟨types3, objects3, rfl, since3, h3, made, turns, made_, made_fits⟩ := given
  have since := since2.then since3
  straight []
  onward variable_id_reads (State.mk _ _ _ _) (seen := (s.by held).seen objects3) (by exact hide_sees) (by exact varies.seen since.sees)
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  onward Beside.makes_term (state := State.mk _ _ _ _) (by exact h3) fun {seen} sees => abstracted_is id seen (made_.seen sees)
  rintro value _ ⟨types4, objects4, rfl, since4, h4, value_⟩
  refine ⟨types4, objects4, rfl, since1.then (since.then since4), h4, id, made, turns.later since4.extends, since4.extends (since.extends known), fun named => ?_, now.outside new, value_, (since4.fits made_fits).enclosed id false⟩
  obtain ⟨type, is⟩ := fits.known id named; rw [new] at is; cases is
rests_on body_turned_goes
/-- A function value that turns every binder's body back. -/
def BodiesUnder (program : Program) (backs : Backs world s m types0 objects0 R T p fields keys values slots) (key : String) (caught : List (String × Value)) : Prop :=
  ∀ {types : List Term} {held : List (Nat × Object)} {domain body : Term} {binder : String} {x y : Value} {state : State}, backs.Now types held state.objects → Held ((s.by held).seen state.objects) domain x → Held ((s.by held).seen state.objects) body y → Fit world types 0 domain → Fit world types 1 body →
    Calls program key [.text binder, x, y] state (ComesBeside world types s held state (BodyTurned world m domain body)) caught
theorem TurnsUnder.at_ {program : Program} {key : String} {caught : List (String × Value)} (turns : TurnsUnder program backs key caught) {term : Term} {x : Value} {state : State} (now : backs.Now types held state.objects) (hx : Held ((s.by held).seen state.objects) term x) (fits : Fit world types 0 term) :
    Calls program key [x] state (ComesBeside world types s held state (TurnsTo world m term)) caught := turns now hx fits
theorem BodiesUnder.at_ {program : Program} {key : String} {caught : List (String × Value)} (turns : BodiesUnder program backs key caught) {domain body : Term} {binder : String} {x y : Value} {state : State} (now : backs.Now types held state.objects) (hx : Held ((s.by held).seen state.objects) domain x)
    (hy : Held ((s.by held).seen state.objects) body y) (domain_fits : Fit world types 0 domain) (fits : Fit world types 1 body) : Calls program key [.text binder, x, y] state (ComesBeside world types s held state (BodyTurned world m domain body)) caught := turns now hx hy domain_fits fits
/-- `rebuilt`: every part turned back, a binder's body under a variable of its own. -/
theorem parts_turned_goes (depth : Nat) {key under : String} {caught caught' : List (String × Value)} (reads : ∀ less < depth, TurnsUnder (checking less) backs key caught) (bodies : ∀ less < depth, BodiesUnder (checking less) backs under caught')
    {term : Term} {x : Value} {state : State} (now : backs.Now types held state.objects) (hx : Held ((s.by held).seen state.objects) term x) (fits : Fit world types 0 term) (none_leads : ∀ key, term.head = .free key → key ∉ m.scope) :
    Calls (checking depth) rebuilds% [x, .function key caught, .function under caught'] state (ComesBeside world types s held state (TurnsTo world m term)) := by
  refine Calls.right (function := function% "rebuilt (Term, (Term) -> Term, (text, Term, Term) -> Term) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  have here := Since.here now.beside.stands
  cases term with
  | apply a b =>
    obtain ⟨_, ⟨f, g, rfl, hf, hg⟩, facts⟩ := hx.sight hide_sees
    straight [facts]
    given_function
    onward TurnsUnder.at_ (reads depth (by omega)) (state := State.mk _ _ _ _) (by exact now) hf fits.1
    rintro one _ ⟨types1, objects1, rfl, since1, h1, a', turns1, one_, fit1⟩
    straight []
    given_function
    onward TurnsUnder.at_ (reads depth (by omega)) (state := State.mk _ _ _ _) (by exact now.goes since1 h1) (by exact hg.seen since1.sees) (since1.fits fits.2)
    rintro other _ ⟨types2, objects2, rfl, since2, h2, b', turns2, other_, fit2⟩
    straight []
    ending Beside.makes_term (state := State.mk _ _ _ _) (by exact h2) fun {seen} sees => apply_made seen ((one_.seen since2.sees).seen sees) (other_.seen sees)
    rintro value _ ⟨types3, objects3, rfl, since3, h3, value_⟩
    exact ⟨types3, objects3, rfl, since1.then (since2.then since3), h3, _, Making.Turns.later (.apply none_leads (turns1.later since2.extends) turns2) since3.extends, value_, since3.fits ⟨since2.fits fit1, fit2⟩⟩
  | lambda a b =>
    obtain ⟨_, ⟨binder, f, g, rfl, hf, hg⟩, facts⟩ := hx.sight hide_sees
    straight [facts]
    given_function
    onward TurnsUnder.at_ (reads depth (by omega)) (state := State.mk _ _ _ _) (by exact now) hf fits.1
    rintro one _ ⟨types1, objects1, rfl, since1, h1, a', turns1, one_, fit1⟩
    straight []
    given_function
    onward BodiesUnder.at_ (bodies depth (by omega)) (state := State.mk _ _ _ _) (by exact now.goes since1 h1) (by exact one_) (by exact hg.seen since1.sees) fit1 (since1.fits fits.2)
    rintro other _ ⟨types2, objects2, rfl, since2, h2, key, b', turns2, known, apart, outside, other_, fit2⟩
    straight []
    ending Beside.makes_term (state := State.mk _ _ _ _) (by exact h2) fun {seen} sees => lambda_made binder seen ((one_.seen since2.sees).seen sees) (other_.seen sees)
    rintro value _ ⟨types3, objects3, rfl, since3, h3, value_⟩
    exact ⟨types3, objects3, rfl, since1.then (since2.then since3), h3, _, Making.Turns.later (.lambda key (turns1.later since2.extends) turns2 known apart outside) since3.extends, value_, since3.fits ⟨since2.fits fit1, fit2⟩⟩
  | pi a b =>
    obtain ⟨_, ⟨binder, f, g, rfl, hf, hg⟩, facts⟩ := hx.sight hide_sees
    straight [facts]
    given_function
    onward TurnsUnder.at_ (reads depth (by omega)) (state := State.mk _ _ _ _) (by exact now) hf fits.1
    rintro one _ ⟨types1, objects1, rfl, since1, h1, a', turns1, one_, fit1⟩
    straight []
    given_function
    onward BodiesUnder.at_ (bodies depth (by omega)) (state := State.mk _ _ _ _) (by exact now.goes since1 h1) (by exact one_) (by exact hg.seen since1.sees) fit1 (since1.fits fits.2)
    rintro other _ ⟨types2, objects2, rfl, since2, h2, key, b', turns2, known, apart, outside, other_, fit2⟩
    straight []
    ending Beside.makes_term (state := State.mk _ _ _ _) (by exact h2) fun {seen} sees => pi_made binder seen ((one_.seen since2.sees).seen sees) (other_.seen sees)
    rintro value _ ⟨types3, objects3, rfl, since3, h3, value_⟩
    exact ⟨types3, objects3, rfl, since1.then (since2.then since3), h3, _, Making.Turns.later (.pi key (turns1.later since2.extends) turns2 known apart outside) since3.extends, value_, since3.fits ⟨since2.fits fit1, fit2⟩⟩
  | letIn a b c =>
    obtain ⟨_, ⟨binder, f, g, i, rfl, hf, hg, hi⟩, facts⟩ := hx.sight hide_sees
    straight [facts]
    given_function
    onward TurnsUnder.at_ (reads depth (by omega)) (state := State.mk _ _ _ _) (by exact now) hf fits.1
    rintro one _ ⟨types1, objects1, rfl, since1, h1, a', turns1, one_, fit1⟩
    straight []
    given_function
    onward TurnsUnder.at_ (reads depth (by omega)) (state := State.mk _ _ _ _) (by exact now.goes since1 h1) (by exact hg.seen since1.sees) (since1.fits fits.2.1)
    rintro other _ ⟨types2, objects2, rfl, since2, h2, b', turns2, other_, fit2⟩
    straight []
    given_function
    onward BodiesUnder.at_ (bodies depth (by omega)) (state := State.mk _ _ _ _) (by exact (now.goes since1 h1).goes since2 h2) (by exact one_.seen since2.sees) (by exact (hi.seen since1.sees).seen since2.sees) (since2.fits fit1) (since2.fits (since1.fits fits.2.2))
    rintro last _ ⟨types3, objects3, rfl, since3, h3, key, c', turns3, known, apart, outside, last_, fit3⟩
    straight []
    ending Beside.makes_term (state := State.mk _ _ _ _) (by exact h3) fun {seen} sees => let_in_made binder seen (((one_.seen since2.sees).seen since3.sees).seen sees) ((other_.seen since3.sees).seen sees) (last_.seen sees)
    rintro value _ ⟨types4, objects4, rfl, since4, h4, value_⟩
    exact ⟨types4, objects4, rfl, since1.then (since2.then (since3.then since4)), h4, _, Making.Turns.later (.letIn key ((turns1.later since2.extends).later since3.extends) (turns2.later since3.extends) turns3 known apart outside) since4.extends, value_,
      since4.fits ⟨since3.fits (since2.fits fit1), since3.fits fit2, fit3⟩⟩
  | projection owner field of =>
    obtain ⟨_, ⟨f, g, rfl, hf, hg⟩, facts⟩ := hx.sight hide_sees
    straight [facts]
    given_function
    onward TurnsUnder.at_ (reads depth (by omega)) (state := State.mk _ _ _ _) (by exact now) hg fits.2
    rintro one _ ⟨types1, objects1, rfl, since1, h1, of', turns1, one_, fit1⟩
    straight []
    ending Beside.makes_term (state := State.mk _ _ _ _) (by exact h1) fun {seen} sees => projection_made field seen ((hf.seen since1.sees).seen sees) (one_.seen sees)
    rintro value _ ⟨types2, objects2, rfl, since2, h2, value_⟩
    exact ⟨types2, objects2, rfl, since1.then since2, h2, _, Making.Turns.later (.projection owner field turns1) since2.extends, value_, since2.fits ⟨fits.1, fit1⟩⟩
  | free id =>
    obtain ⟨_, rfl, facts⟩ := hx.sight hide_sees
    straight [facts]
    exact ⟨_, here, now.beside, _, .same _ (by simpa [Term.frees] using none_leads id rfl), hx, fits⟩
  | constant | large =>
    obtain ⟨_, ⟨name, list, rfl, items⟩, facts⟩ := hx.sight hide_sees
    straight [facts]
    exact ⟨_, here, now.beside, _, .same _ (by simp [Term.frees]), hx, fits⟩
  | _ =>
    obtain ⟨_, rfl, facts⟩ := hx.sight hide_sees
    straight [facts]
    exact ⟨_, here, now.beside, _, .same _ (by simp [Term.frees]), hx, fits⟩
rests_on parts_turned_goes
/-- `rebuilt` with a checker. -/
theorem rebuilt_turned_goes (depth : Nat) {key : String} {caught : List (String × Value)} (reads : ∀ less < depth, TurnsUnder (checking less) backs key caught) {term : Term} {x : Value} {state : State} (now : backs.Now types held state.objects)
    (hx : Held ((s.by held).seen state.objects) term x) (fits : Fit world types 0 term) (none_leads : ∀ key, term.head = .free key → key ∉ m.scope) :
    Calls (checking depth) (key% "rebuilt (Checker, Term, (Term) -> Term) -> Term") [.object s.checker, x, .function key caught] state (ComesBeside world types s held state (TurnsTo world m term)) := by
  refine Calls.right (function := function% "rebuilt (Checker, Term, (Term) -> Term) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  ending parts_turned_goes (backs := backs) depth (fun less low => reads less (by omega)) (fun less low {types held domain body binder x y state} now hx hy domain_fits fits => ?_) (state := State.mk _ _ _ _) (by exact now) hx fits none_leads
  · refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth' _ => ?_
    straight []
    ending body_turned_goes (backs := backs) depth' (fun less' low' => reads less' (by omega)) (state := State.mk _ _ _ _) (by exact now) hx hy domain_fits fits
    rintro value _ ⟨types', objects', rfl, is⟩; exact ⟨types', objects', rfl, is⟩
  · rintro value _ ⟨types', objects', rfl, is⟩; exact ⟨types', objects', rfl, is⟩
rests_on rebuilt_turned_goes

/-! ### The arguments of a container -/

/-- Each of these terms is turned back into the one beside it. -/
def RowTurned (world : World) (m : Making) (given : List Term) (results : List Value) (types : List Term) (objects : List Object) : Prop := ∃ turned : List Term, turned.length = results.length ∧
  ∀ (place : Nat) other, turned[place]? = some other → ∃ one item, given[place]? = some one ∧ results[place]? = some item ∧ m.Turns world (typedBy types) one other ∧ Held objects other item ∧ Fit world types 0 other
theorem RowTurned.lasts {given : List Term} : Lasting (RowTurned world m given) := fun later sees ⟨turned, long, each⟩ =>
  ⟨turned, long, fun place other at_ => let ⟨one, item, is, is', turns, held, fits⟩ := each place other at_; ⟨one, item, is, is', turns.later later, held.seen sees, fits.still later⟩⟩
theorem RowTurned.next {given : List Term} {results : List Value} {types types' : List Term} {objects objects' : List Object} {one : Term} {value : Value} (h : RowTurned world m given results types objects) (later : Later (typedBy types) (typedBy types')) (sees : Sees objects objects') (at_ : given[results.length]? = some one)
    (is : TurnsTo world m one types' objects' value) : RowTurned world m given (results ++ [value]) types' objects' := by
  obtain ⟨turned, long, each⟩ := RowTurned.lasts later sees h
  obtain ⟨made, turns, held, fits⟩ := is
  refine ⟨turned ++ [made], by simp [long], fun place other at_' => ?_⟩
  rcases Nat.lt_or_ge place turned.length with low | high
  · rw [List.getElem?_append_left low] at at_'
    rw [List.getElem?_append_left (by omega)]; exact each place other at_'
  · have := (List.getElem?_eq_some_iff.mp at_').1
    obtain rfl : place = turned.length := by simp at this; omega
    obtain rfl : made = other := by simpa using at_'
    exact ⟨one, value, by rw [long]; exact at_, by rw [long]; exact List.getElem?_concat_length, turns, held, fits⟩
theorem RowTurned.listed {given : List Term} {results : List Value} {types : List Term} {objects : List Object} {out : Nat} (h : RowTurned world m given results types objects) (long : results.length = given.length) (there : objects[out]? = some (.list results)) :
    ∃ turned : List Term, turned.length = given.length ∧ (∀ (place : Nat) one other, given[place]? = some one → turned[place]? = some other → m.Turns world (typedBy types) one other) ∧ AllHeld objects turned (.object out) ∧ ∀ value ∈ turned, Fit world types 0 value := by
  obtain ⟨turned, same, each⟩ := h
  refine ⟨turned, same.trans long, fun place one other is is' => ?_, ⟨out, results, rfl, there, same.symm, fun place other is => ?_⟩, fun value among => ?_⟩
  · obtain ⟨one', _, at_, _, turns, _⟩ := each place other is'; cases is.symm.trans at_; exact turns
  · obtain ⟨_, item, _, at_, _, held, _⟩ := each place other is; exact ⟨item, at_, held⟩
  · obtain ⟨place, is⟩ := List.getElem?_of_mem among; obtain ⟨_, _, _, _, _, _, fits⟩ := each place value is; exact fits

/-! ### What the map says of a variable -/
map_has turnings turned_list "int" "Turned"
missing_word turned "Turned"
/-- What the map has for a key, or that it has none. -/
theorem turned_sought (depth : Nat) {keys : List Int} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (key : Int) (state : State) (is : MapOf "map<int, Turned>" state.objects keys values map places) :
    Calls (checking depth) (key% "get (map<int, Turned>, int) -> Turned?") [.object map, .int key] state (Right fun value after => after = state ∧ (value = .nothing ∧ key ∉ keys ∨ Holds keys values key value)) := by
  have values_is := fun locals post => turnings_held_values (State.mk locals state.globals state.objects state.world) is post
  refine Calls.right (function := function% "get (map<int, Turned>, int) -> Turned?") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward turnings_place _ _ _ is
  rintro _ after ⟨rfl, at_, rfl, found, absent⟩
  straight [↓values_is, ↓(above _ _).calls]
  refine ⟨fun high => ?_, fun low => ?_⟩
  · obtain ⟨-, found⟩ := found (by omega)
    onward turned_list_item _ _ (by exact is.2.2.1)
    rintro value after ⟨rfl, -, there⟩
    straight []
    exact .inr ⟨_, found, there high⟩
  · exact .inl (absent (Classical.byContradiction fun some_ => by have := (found some_).1; omega))
rests_on turned_sought
/-- The id of a term that is a variable, of another 0. -/
def Term.variable : Term → Int
  | .free id => id
  | _ => 0
theorem variable_id_any {term : Term} {x : Value} {seen : List Object} (state : State) (sees : Sees seen state.objects) (hx : Held seen term x) :
    Calls exported (key% "variable_id (Term) -> int") [x] state (Right fun value after => after = state ∧ value = .int term.variable) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  cases term with
  | apply => obtain ⟨_, ⟨_, _, rfl, _, _⟩, reads⟩ := hx.sight sees; straight [reads, List.lookup]; first | rfl | exact ⟨rfl, rfl⟩
  | projection => obtain ⟨_, ⟨_, _, rfl, _, _⟩, reads⟩ := hx.sight sees; straight [reads, List.lookup]; first | rfl | exact ⟨rfl, rfl⟩
  | lambda | pi => obtain ⟨_, ⟨_, _, _, rfl, _, _⟩, reads⟩ := hx.sight sees; straight [reads, List.lookup]; first | rfl | exact ⟨rfl, rfl⟩
  | letIn => obtain ⟨_, ⟨_, _, _, _, rfl, _, _, _⟩, reads⟩ := hx.sight sees; straight [reads, List.lookup]; first | rfl | exact ⟨rfl, rfl⟩
  | constant | large => obtain ⟨_, ⟨_, _, rfl, _⟩, reads⟩ := hx.sight sees; straight [reads, List.lookup]; first | rfl | exact ⟨rfl, rfl⟩
  | _ => obtain ⟨_, rfl, reads⟩ := hx.sight sees; straight [reads, List.lookup]; first | rfl | exact ⟨rfl, rfl⟩
rests_on variable_id_any

/-! ### The walk -/
macro "contain% " name:str : term => `(variable% $name ∈ "contained (Making, Term) -> Term")
theorem Backs.Now.beyond {objects : List Object} (_ : backs.Now types held objects) {key : Int} (none_ : key ∉ keys) : key ∉ m.scope := fun among => by
  obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
  exact none_ (backs.says.2 one inside)
/-- `contained`. -/
theorem contained_goes (whole : world.Whole) (owned : world.Owned) : ∀ depth, ∀ {types : List Term} {held : List (Nat × Object)} {term : Term} {x : Value} {state : State}, backs.Now types held state.objects → Held ((s.by held).seen state.objects) term x → Fit world types 0 term →
    Calls (checking depth) (key% "contained (Making, Term) -> Term") [.object R, x] state (ComesBeside world types s held state (TurnsTo world m term)) := by
  intro depth
  induction depth using Nat.strongRecOn with | _ depth ih => ?_
  intro types held term x state now hx fits
  have turned_is {types : List Term} {objects : List Object} (now : backs.Now types held objects) (locals : List (String × Value)) : (State.mk locals state.globals objects state.world).part "turned" (.object R) = some (.object T) := (part_is (now.beside.is now.record) _ _ rfl).trans backs.turned
  have checker_is {types : List Term} {objects : List Object} (now : backs.Now types held objects) (locals : List (String × Value)) : (State.mk locals state.globals objects state.world).part "c" (.object R) = some (.object s.checker) := (part_is (now.beside.is now.record) _ _ rfl).trans backs.checker
  have unnamed : (0 : Int) ∉ m.scope := fun among => by obtain ⟨_, is⟩ := backs.typed 0 among; simp [typedBy] at is
  have same (none_ : ∀ key ∈ term.frees, key ∉ m.scope) {objects' : List Object} (since : Since world types (s.by held) state.objects types objects') : TurnsTo world m term types ((s.by held).seen objects') x := ⟨term, .same _ none_, hx.seen since.sees, since.fits fits⟩
  obtain ⟨shape, shaped, reads, frees⟩ := held_reads hx
  have frees := fun locals => frees (State.mk locals state.globals state.objects state.world) hide_sees
  refine Calls.right (function := function% "contained (Making, Term) -> Term") (by known) (by known) (by rfl) fun depth' _ => block_starts ?_
  refine statement_first ?_
  rcases free : term.holdsFree with _ | _
  · straight [frees, free, ↓(inverted _).calls]
    exact ⟨_, .here now.beside.stands, now.beside, same (by simp [frees_none free]) (.here now.beside.stands)⟩
  straight [frees, free, ↓(inverted _).calls]
  onward free_variables_is depth' (State.mk _ _ _ _) (by exact hx.seen hide_sees)
  rintro _ _ ⟨more, place, ids, rfl, rfl, there, names⟩
  obtain ⟨since1, h1⟩ := now.beside.makes more
  have now1 := now.goes since1 h1
  straight []
  have each : ∀ less, less < depth' → ∀ (done : Nat) item (at_ : State), (ids.map Value.int)[done]? = some item → (at_.objects = state.objects ++ more ∧ ∀ place < done, ∀ id, ids[place]? = some id → id ∉ m.scope) → at_.globals = state.globals → at_.world = state.world →
      Calls (checking less) (key% "λ (fn λ<Making>, int) -> bool" ∈ "contained (Making, Term) -> Term") [item] at_ (Right (Sought (fun done objects => objects = state.objects ++ more ∧ ∀ place < done, ∀ id, ids[place]? = some id → id ∉ m.scope) (fun _ objects => objects = state.objects ++ more) done at_)) [(contain% "m", .object R)] := by
    rintro less _ done item ⟨locals, _, _, _⟩ at_ ⟨rfl, before⟩ rfl rfl
    obtain ⟨id, given, rfl⟩ : ∃ id, ids[done]? = some id ∧ Value.int id = item := by simpa using at_
    refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
    straight [turned_is now1]
    ending turnings_has depth id (State.mk _ _ _ _) (by exact now1.map)
    rintro _ _ ⟨rfl, yes, rfl, iff⟩
    refine ⟨yes, _, rfl, rfl, ?_⟩
    cases yes with
    | true => rfl
    | false =>
      refine ⟨rfl, fun place low id' here => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp low with low | rfl
      · exact before place low id' here
      · rw [given] at here; cases here; exact now1.beyond fun among => by cases iff.mpr among
  onward int_list_find (state := State.mk _ _ _ _) (items := ids.map .int) _ _ (fun _ _ ⟨is, _⟩ => is ▸ there) (fun less low done item now at_ is globals_ world_ => each less low done item now at_ is globals_ world_) ⟨rfl, by omega⟩
  rintro _ _ ⟨yes, objects, rfl, rfl, is⟩
  cases yes with
  | false =>
    obtain ⟨rfl, none_⟩ := is
    straight [↓(inverted _).calls]
    refine ⟨_, since1, h1, same (fun key named => ?_) since1⟩
    obtain ⟨place, low, at_⟩ := List.mem_iff_getElem.mp (names key named)
    exact none_ place (by simpa using low) key (by rw [List.getElem?_eq_getElem low, at_])
  | true =>
    obtain ⟨_, _, rfl⟩ := is
    straight [↓(inverted _).calls]
    clear each names there
    generalize state.objects ++ more = objects1 at since1 h1 now1 ⊢
    have hx1 : Held ((s.by held).seen objects1) term x := hx.seen since1.sees
    straight [turned_is now1]
    onward head_is term x (State.mk _ _ _ _) hide_sees (by exact hx1)
    rintro leads _ ⟨rfl, leads_⟩
    straight []
    onward variable_id_any (State.mk _ _ _ _) hide_sees (by exact leads_)
    rintro _ _ ⟨rfl, rfl⟩
    straight []
    onward turned_sought depth' term.head.variable (State.mk _ _ _ _) (by exact now1.map)
    rintro entry _ ⟨rfl, ⟨rfl, none_⟩ | ⟨place, key_at, value_at⟩⟩
    · straight [↓(turned_missing (.inl ⟨rfl, rfl⟩)).calls, ↓(inverted _).calls, checker_is now1]
      have nested : ∀ less < depth', TurnsUnder (checking less) backs (key_at% 2 "λ (fn λ<Making>, Term) -> Term" ∈ "contained (Making, Term) -> Term") [(variable% "m" ∈ "contained (Making, Term) -> Term", .object R)] := by
        intro less low types held term x state now hx fits
        refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth'' _ => ?_
        straight []
        ending ih depth'' (by omega) (state := State.mk _ _ _ _) (by exact now) hx fits
        rintro value _ ⟨types', objects', rfl, is⟩; exact ⟨types', objects', rfl, is⟩
      ending rebuilt_turned_goes (backs := backs) depth' nested (state := State.mk _ _ _ _) (by exact now1) (by exact hx1) (since1.fits fits) (fun key is => by rw [is] at none_; exact now1.beyond none_)
      rintro value _ ⟨types2, objects2, rfl, since2, h2, is⟩
      exact ⟨types2, objects2, rfl, since1.then since2, h2, is⟩
    · obtain ⟨container, among, turned⟩ := backs.says.1 place _ _ key_at value_at
      have head_is : term.head = .free term.head.variable := by
        have : term.head.variable ≠ 0 := fun none_ => unnamed (none_ ▸ List.mem_map_of_mem among)
        generalize term.head = leading at this ⊢
        cases leading <;> first | rfl | exact absurd rfl this
      generalize term.head.variable = key at *
      obtain ⟨address, _, rfl, -⟩ := _root_.id turned
      have there_is (address : Nat) : Gives exported (key% "missing (Turned?) -> bool") [.object address] (.truth false) := by word_does []
      have whole_is (address : Nat) : Gives exported (key% "! (Turned?) -> Turned") [.object address] (.object address) := by word_does [↓(there_is _).calls]
      straight [↓(turned_missing (.inr ⟨⟨address, rfl⟩, rfl⟩)).calls, ↓(inverted _).calls, ↓(whole_is _).calls, optional_object]
      onward Beside.goes (state := State.mk _ _ _ _) (by exact h1) fun places stands sees => arguments_comes stands (hx1.seen sees)
      rintro given _ ⟨types2, objects2, rfl, since2, h2, given_⟩
      have now2 := now1.goes since2 h2
      obtain ⟨list, items, rfl, listed, long, each⟩ := _root_.id given_
      have argument_fits : ∀ value ∈ term.arguments, Fit world types2 0 value := fun value among => since2.fits (since1.fits ((Fit.parts (by rw [Term.taken_apart]; exact fits)).2 value among))
      straight []
      have asks : ∀ locals, ∀ less, less < depth' → Asks (checking less) world types2 s held (State.mk locals state.globals objects2 state.world) items (RowTurned world m term.arguments) (key_at% 1 "λ (fn λ<Making>, Term) -> Term" ∈ "contained (Making, Term) -> Term") [(variable% "m" ∈ "contained (Making, Term) -> Term", .object R)] := by
        intro locals less _ out results item types' now at_ h globals_ world_ more sees told
        obtain ⟨one, one_at⟩ : ∃ one, term.arguments[results.length]? = some one := ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp at_).1; omega)⟩
        obtain ⟨_, item_is, one_held⟩ := each _ _ one_at
        cases at_.symm.trans item_is
        obtain ⟨more, rfl⟩ := more
        have now' : backs.Now (types2 ++ more) ((out, .list results) :: held) now.objects := ⟨h, fun one among => List.mem_cons_of_mem _ (now2.within one among), Sees.then now2.sees sees, fun is => typedBy_later _ _ (now2.later is)⟩
        refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth'' _ => ?_
        straight []
        ending ih depth'' (by omega) (state := State.mk _ _ _ _) (by exact now') (by exact one_held.seen sees) ((argument_fits one (List.mem_of_getElem? one_at)).still (typedBy_later _ _))
        rintro value _ ⟨types', objects', rfl, since, h', is⟩
        exact ⟨types', objects', rfl, since, h', told.next since.extends since.sees one_at is⟩
      onward containers_closed (depth := depth') (RowTurned world m term.arguments) RowTurned.lasts (state := State.mk _ _ _ _) (by exact h2) (by exact listed) ⟨[], rfl, by simp⟩ (asks _)
      rintro all _ ⟨types3, objects3, rfl, since3, h3, out, results, rfl, out_there, count, told⟩
      obtain ⟨turned_, turned_long, turns, all_, all_fit⟩ := told.listed (count.trans long) out_there
      have now3 := now2.goes since3 h3
      obtain ⟨parameters, parameters_is, parameters_⟩ := backs.parameters
      straight []
      ending turned_back_goes whole owned depth' (state := State.mk _ _ _ _) (by exact h3) now3.record backs.checker parameters_is (parameters_.seen now3.sees fun _ _ is => is.seen now3.sees) (turned.seen now3.sees) (backs.fits _ among) (by exact all_) all_fit
      rintro value _ ⟨types4, objects4, rfl, since4, h4, made, gives, made_, made_fits⟩
      refine ⟨types4, objects4, rfl, since1.then (since2.then (since3.then since4)), h4, made, ?_, made_, made_fits⟩
      rw [← Term.taken_apart term, head_is]
      exact .container among turned_long (fun place one other is is' => (turns place one other is is').later since4.extends) gives
rests_on contained_goes
end
end Language.Kernel
