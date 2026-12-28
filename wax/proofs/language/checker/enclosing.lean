/- A term made a function, or a function type, of variables it names: `closed_over`, `closed_typed` and `abstracted_over`. -/
import given_types
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site}

/-- The term as a function of these variables, each of its type, or as such a function's type. -/
def Term.over (function : Bool) : List (Int × Term) → Term → Term
  | [], body => body
  | (id, domain) :: rest, body => (if function then Term.lambda else Term.pi) domain ((Term.over function rest body).enclosed id false 0)

/-- A variable beside its type, as the binder it is to become. -/
def Binding (objects : List Object) (one : Int × Term) (value : Value) : Prop := ∃ address binder x y, value = .object address ∧
  objects[address]? = some (.record "Local" [("binder", .text binder), ("domain", x), ("variable", y)]) ∧ Held objects one.2 x ∧ Varies objects one.1 y
theorem Binding.seen {objects others : List Object} {one : Int × Term} {value : Value} (sees : Sees objects others) (h : Binding objects one value) : Binding others one value :=
  let ⟨address, binder, x, y, is, there, hx, hy⟩ := h; ⟨address, binder, x, y, is, sees there (by nofun), hx.seen sees, hy.seen sees⟩
list_words local_list "Local"
list_maps locals_made term_list "Term" local_list "Local"
list_maps locals_picked int_list "int" local_list "Local"

/-- A variable's id, read of it. -/
theorem variable_id_reads {id : Int} {x : Value} {seen : List Object} (state : State) (sees : Sees seen state.objects) (hx : Varies seen id x) :
    Calls exported (key% "variable_id (Term) -> int") [x] state (Right fun value after => after = state ∧ value = .int id) := by
  obtain ⟨shape, rfl, reads⟩ := hx.held.sight sees
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [reads]

/-- The binders from the last to the first. -/
theorem locals_reversed {held : List (Nat × Object)} {items : List Value} {list : Nat} {state : State} (h : Beside world types s held state.objects) (there : ((s.by held).seen state.objects)[list]? = some (.list items)) :
    Calls exported (key% "reverse (list<Local>) -> list<Local>") [.object list] state (ComesBeside world types s held state fun _ objects value => ∃ out, value = .object out ∧ objects[out]? = some (.list items.reverse)) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  refine (local_list_count _ (by exact hide_sees there (by nofun)) _).mpr ?_
  straight []
  refine (range_makes _ _ _ _).mpr ?_
  straight []
  have made := h.makes [.record "Range" [("from", .int 1), ("last", .int items.length)]]
  have ranges := h.stands.sees_new (more := [.record "Range" [("from", .int 1), ("last", .int items.length)]]) (object := .record "Range" [("from", .int 1), ("last", .int items.length)]) (Nat.le_refl _) (by simp)
  onward Beside.goes (state := State.mk _ _ _ _) (by exact made.2) fun places stands sees => stands.makes (range_list 1 items.length items.length (by omega) (State.hiding _ (State.mk _ _ _ _)) state.objects.length (sees ranges (by nofun))) fun sees is => is.seen sees
  rintro _ _ ⟨types1, objects1, rfl, since1, h1, ints_at, rfl, ints_there⟩
  have since := made.1.then since1
  straight []
  refine (locals_picked (depth := 0) (items := ints 1 items.length) (Itemwise items.reverse fun item _ value => value = item) (Itemwise.lasts fun _ is => is) (state := State.mk _ _ _ _) (by exact h1) (by exact ints_there) (by intro place item at_; simp at at_) ?_).ends_so ?_
  · rintro out results item types2 ⟨locals, _, _, _⟩ at_ h2 rfl rfl grown sees told
    have few : results.length < items.length := by have := (List.getElem?_eq_some_iff.mp at_).1; simpa [ints] using this
    obtain rfl : item = .int (1 + results.length) := by
      obtain ⟨_, is⟩ := List.getElem?_eq_some_iff.mp at_; rw [← is]; simp [ints]
    have there2 : (hide _ _)[list]? = _ := sees (since.sees there (by nofun)) (by nofun)
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    refine (local_list_count _ (by exact hide_sees there2 (by nofun)) _).mpr ?_
    straight [↓(added _ _).calls, ↓(subtracted _ _).calls]
    refine (local_list_item _ _ (by exact hide_sees there2 (by nofun))).ends_so ?_
    rintro value _ ⟨rfl, -, is⟩
    refine ⟨types2, _, rfl, .here h2.stands, h2, told.next (fun _ is => is) (fun there _ => there) (one := value) ?_ rfl⟩
    rw [List.getElem?_reverse few]
    rw [← is (by omega)]; congr 1; omega
  · rintro value _ ⟨types2, objects2, rfl, since2, h2, out, results, rfl, there2, long, told⟩
    refine ⟨types2, objects2, rfl, since.then since2, h2, out, rfl, ?_⟩
    obtain rfl : results = items.reverse := by
      refine List.ext_getElem? fun place => ?_
      rcases at_ : results[place]? with _ | item
      · rw [List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp at_; simp [ints] at long; simp; omega)]
      · obtain ⟨one, is, rfl⟩ := told place item at_; exact is.symm
    exact there2
rests_on locals_reversed

macro "folded_over% " name:str : term => `(variable% $name ∈ "fold (list<Local>, Term, (Term, Local) -> Term) -> Term")
macro "enclosed% " : term => `(key% "λ (fn λ<bool>, Term, Local) -> Term" ∈ "abstracted_over (list<Local>, Term, bool) -> Term")
/-- One binder around what is made so far. -/
theorem local_encloses {function : Bool} {held : List (Nat × Object)} {one : Int × Term} {body : Term} {x v : Value} {state : State} (h : Beside world types s held state.objects) (hx : Held ((s.by held).seen state.objects) body x) (bound : Binding ((s.by held).seen state.objects) one v) :
    Calls exported enclosed% [x, v] state (ComesBeside world types s held state fun _ objects value => Held objects (Term.over function [one] body) value) [(variable% "function" ∈ "abstracted_over (list<Local>, Term, bool) -> Term", .truth function)] := by
  obtain ⟨address, binder, d, y, rfl, there, hd, hy⟩ := bound
  have typed {objects : List Object} (sees : Sees ((s.by held).seen state.objects) objects) := fun name locals => part_is (sees there (by nofun)) (State.mk locals state.globals objects state.world) name rfl
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [typed hide_sees, List.lookup]
  onward variable_id_reads (State.mk _ _ _ _) hide_sees hy
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  onward Beside.goes (state := State.mk _ _ _ _) (by exact h) fun places stands sees => stands.makes (abstracted_is one.1 _ (by exact hx.seen sees)) fun sees held => held.seen sees
  rintro closed _ ⟨types1, objects1, rfl, since1, h1, held1⟩
  have hd := hd.seen since1.sees
  cases function
  all_goals
    straight [typed (Sees.then since1.sees hide_sees), List.lookup]
    first
      | ending Beside.goes (state := State.mk _ _ _ _) (by exact h1) fun places stands sees => stands.makes (pi_made binder _ (by exact hd.seen sees) (by exact held1.seen sees)) fun sees held => held.seen sees
      | ending Beside.goes (state := State.mk _ _ _ _) (by exact h1) fun places stands sees => stands.makes (lambda_made binder _ (by exact hd.seen sees) (by exact held1.seen sees)) fun sees held => held.seen sees
    rintro value _ ⟨types2, objects2, rfl, since2, h2, held2⟩
    exact ⟨types2, objects2, rfl, since1.then since2, h2, held2⟩
rests_on local_encloses

/-- What stands while the binders are put around the term, from the last. -/
def Enclosing (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (function : Bool) (entered : List (Int × Term)) (body : Term) (state : State) (reads : State → Prop) (done : Nat) (now : State) : Prop :=
  ∃ types' objects' value, Since world types (s.by held) state.objects types' objects' ∧ now.objects = objects' ∧ now.globals = state.globals ∧ now.world = state.world ∧ reads now ∧ Beside world types' s held objects' ∧
    now.read (folded_over% "value") = some value ∧ Held ((s.by held).seen objects') (Term.over function (entered.drop (entered.length - done)) body) value

theorem abstracted_over_goes {function : Bool} {held : List (Nat × Object)} {entered : List (Int × Term)} {body : Term} {x l : Value} {state : State} (h : Beside world types s held state.objects) (hx : Held ((s.by held).seen state.objects) body x)
    (bounds : Each ((s.by held).seen state.objects) (Binding ((s.by held).seen state.objects)) entered l) :
    Calls exported (key% "abstracted_over (list<Local>, Term, bool) -> Term") [l, x, .truth function] state (ComesBeside world types s held state fun _ objects value => Held objects (Term.over function entered body) value) := by
  obtain ⟨list, items, rfl, there, long, each⟩ := bounds
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward locals_reversed (state := State.mk _ _ _ _) (by exact h) (by exact there)
  rintro _ _ ⟨types1, objects1, rfl, since1, h1, back, rfl, there1⟩
  straight []
  have walks (value : Value) : Gives exported (key% "walked (list<Local>) -> list<Local>") [value] value := by word_does []
  have folds : ∀ locals, Calls exported (key% "fold (list<Local>, Term, (Term, Local) -> Term) -> Term") [.object back, x, .function enclosed% [(variable% "function" ∈ "abstracted_over (list<Local>, Term, bool) -> Term", .truth function)]] (State.mk locals state.globals objects1 state.world)
      (ComesBeside world types1 s held (State.mk locals state.globals objects1 state.world) fun _ objects value => Held objects (Term.over function entered body) value) := by
    intro locals
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [↓(walks _).calls]
    refine (local_list_count _ (by exact hide_sees there1 (by nofun)) _).mpr ?_
    refine ⟨_, rfl, Meets.each (Enclosing world types1 s held function entered body (State.mk locals state.globals objects1 state.world) fun now => now.read (folded_over% "held·") = some (.object back) ∧
      now.read (folded_over% "combined") = some (.function enclosed% [(variable% "function" ∈ "abstracted_over (list<Local>, Term, bool) -> Term", .truth function)])) entered.length (by simp [long]) ?_
      ⟨types1, _, x, .here h1.stands, rfl, rfl, rfl, ⟨by reads, by reads⟩, h1, by reads, by simpa [Term.over] using hx.seen since1.sees⟩ ?_⟩
    · rintro done ⟨locals', _, _, _⟩ within ⟨types2, objects2, value, since2, rfl, rfl, rfl, ⟨held_is, f_is⟩, h2, value_is, made⟩
      generalize ends : Post.onValue _ _ = post
      turning [held_is, f_is, value_is]
      subst ends
      onward local_list_item _ _ (by exact hide_sees (since2.sees there1 (by nofun)) (by nofun))
      rintro item _ ⟨rfl, -, is⟩
      have is := is (by omega)
      rw [show ((done : Int) + 1 - 1).toNat = done by omega, List.getElem?_reverse (by omega)] at is
      obtain ⟨one, one_is⟩ : ∃ one, entered[entered.length - 1 - done]? = some one := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨other, at_other, bound⟩ := each _ one one_is
      rw [long] at is
      cases is.symm.trans at_other
      turning [held_is, f_is, value_is]
      refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
      onward local_encloses (function := function) (state := State.mk _ _ _ _) (by exact h2) (by exact made) (by exact bound.seen (Sees.then since1.sees since2.sees))
      rintro value' _ ⟨types3, objects3, rfl, since3, h3, made3⟩
      turning [read_made, write_made]
      refine ⟨⟨types3, objects3, value', since2.then since3, rfl, rfl, rfl, ⟨by carried held_is, by carried f_is⟩, h3, by simp [State.read, State.write, lookup_replaced], ?_⟩, rfl⟩
      have low := (List.getElem?_eq_some_iff.mp one_is)
      rw [show entered.length - (done + 1) = entered.length - 1 - done by omega, List.drop_eq_getElem_cons low.1, low.2, show entered.length - 1 - done + 1 = entered.length - done by omega]
      exact made3
    · rintro ⟨locals', _, _, _⟩ ⟨types2, objects2, value, since2, rfl, rfl, rfl, ⟨held_is, f_is⟩, h2, value_is, made⟩
      turning [value_is]
      exact ⟨types2, since2, h2, by simpa using made⟩
  ending folds _
  rintro value _ ⟨types2, objects2, rfl, since2, h2, made⟩
  exact ⟨types2, objects2, rfl, since1.then since2, h2, made⟩
rests_on abstracted_over_goes

/-- What a function has to answer to be asked for these variables' types. -/
def AnswersType (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (state : State) (entered : List (Int × Term)) (key : String) (caught : List (String × Value)) : Prop :=
  ∀ one ∈ entered, ∀ (v : Value) (types' : List Term) (places : List Nat) (now : State), Stands world types' (s.with places) now.objects → now.globals = state.globals → now.world = state.world → (∃ more, types' = types ++ more) →
    Sees ((s.by held).seen state.objects) ((s.with places).seen now.objects) → Varies ((s.with places).seen now.objects) one.1 v →
    Calls exported key [v] now (Comes world types' (s.with places) now fun _ objects value => Held objects one.2 value) caught

theorem closed_typed_goes {function : Bool} {held : List (Nat × Object)} {entered : List (Int × Term)} {body : Term} {x l : Value} {key : String} {caught : List (String × Value)} {state : State} (h : Beside world types s held state.objects)
    (hx : Held ((s.by held).seen state.objects) body x) (varies : Variables ((s.by held).seen state.objects) (entered.map (·.1)) l) (known : ∀ one ∈ entered, ∃ type, typedBy types one.1 = some type) (answers : AnswersType world types s held state entered key caught) :
    Calls exported (key% "closed_typed (Checker, Term, list<Term>, bool, (Term) -> Term) -> Term") [.object s.checker, x, l, .truth function, .function key caught] state (ComesBeside world types s held state fun _ objects value => Held objects (Term.over function entered body) value) := by
  obtain ⟨list, items, rfl, there, long, each⟩ := varies
  simp only [List.length_map] at long
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward locals_made (depth := 0) (Itemwise entered fun one objects value => Binding objects one value) (Itemwise.lasts fun sees is => is.seen sees) (state := State.mk _ _ _ _) (by exact h) (by exact there) (by intro place item at_; simp at at_) (by
    rintro out results item types1 ⟨locals, _, _, _⟩ at_ h1 rfl rfl grown sees told
    have few : results.length < entered.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
    have one_is := List.getElem?_eq_getElem few
    have among := List.getElem_mem few
    generalize entered[results.length] = one at one_is among
    obtain ⟨other, at_other, varies⟩ := each results.length one.1 (by simp [one_is])
    cases at_.symm.trans at_other
    have varies := varies.seen sees
    obtain ⟨type, known⟩ := known one among
    have known : typedBy types1 one.1 = some type := by obtain ⟨_, rfl⟩ := grown; exact typedBy_later _ _ known
    have made (a b c : Value) (state : State) (post : Post) : Calls exported (key% "Local (text, Term, Term) -> Local") [a, b, c] state post ↔
        post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Local" [("binder", a), ("domain", b), ("variable", c)]] } := by
      refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
      body_does
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    onward variable_id_reads (State.mk _ _ _ _) hide_sees varies
    rintro _ _ ⟨rfl, rfl⟩
    straight []
    onward hypothesis_of_is (s := s.by ((out, .list results) :: held)) one.1 (State.mk _ _ _ _) (by exact h1.stands.checking)
    rintro _ _ ⟨rfl, means⟩
    obtain ⟨_, address, binder, y, -, rfl, there1, -⟩ := means (typedBy_cut known).1
    straight [part_is (hide_sees there1 (by nofun)), List.lookup]
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    onward Beside.goes (state := State.mk _ _ _ _) (by exact h1) fun places stands sees' => answers one among item types1 places (State.mk _ _ _ _) (by exact stands) rfl rfl grown (by exact Sees.then sees sees') (by exact varies.seen sees')
    rintro d _ ⟨types1', objects1', rfl, since1', h1', hd⟩
    straight []
    refine (made _ _ _ _ _).mpr ?_
    straight []
    obtain ⟨since2, h2⟩ := h1'.makes [.record "Local" [("binder", .text binder), ("domain", d), ("variable", item)]]
    have onto := since1'.then since2
    exact ⟨types1', onto, h2, told.next (fun sees is => is.seen sees) onto.sees one_is ⟨_, binder, d, item, rfl, h1'.stands.sees_new (Nat.le_refl _) (by simp), hd.seen since2.sees, varies.seen onto.sees⟩⟩)
  rintro value _ ⟨types1, objects1, rfl, since1, h1, out, results, rfl, there1, long1, told⟩
  straight []
  ending abstracted_over_goes (function := function) (entered := entered) (state := State.mk _ _ _ _) (by exact h1) (by exact hx.seen since1.sees) (by
    simpa using told.each (g := id) (holds' := Binding ((s.by held).seen objects1)) there1 (by omega) fun _ _ is => is)
  rintro value _ ⟨types2, objects2, rfl, since2, h2, made⟩
  exact ⟨types2, objects2, rfl, since1.then since2, h2, made⟩
rests_on closed_typed_goes

/-- Closed over variables of the checker, each binder is of its variable's type. -/
theorem closed_over_goes {function : Bool} {held : List (Nat × Object)} {entered : List (Int × Term)} {body : Term} {x l : Value} {state : State} (h : Beside world types s held state.objects)
    (hx : Held ((s.by held).seen state.objects) body x) (varies : Variables ((s.by held).seen state.objects) (entered.map (·.1)) l) (known : ∀ one ∈ entered, typedBy types one.1 = some one.2) :
    Calls exported (key% "closed_over (Checker, Term, list<Term>, bool) -> Term") [.object s.checker, x, l, .truth function] state (ComesBeside world types s held state fun _ objects value => Held objects (Term.over function entered body) value) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  ending closed_typed_goes (function := function) (entered := entered) (state := State.mk _ _ _ _) (by exact h) (by exact hx) (by exact varies) (fun one among => ⟨_, known one among⟩) (by
    rintro one among v types1 places ⟨locals, _, _, _⟩ stands rfl rfl grown sees varies
    have known : typedBy types1 one.1 = some one.2 := by obtain ⟨_, rfl⟩ := grown; exact typedBy_later _ _ (known one among)
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    onward variable_id_reads (State.mk _ _ _ _) hide_sees varies
    rintro _ _ ⟨rfl, rfl⟩
    straight []
    onward hypothesis_of_is (s := s.with places) one.1 (State.mk _ _ _ _) (by exact stands.checking)
    rintro _ _ ⟨rfl, means⟩
    obtain ⟨_, address, binder, y, is, rfl, there1, hy⟩ := means (typedBy_cut known).1
    cases known.symm.trans is
    straight [part_is (hide_sees there1 (by nofun)), List.lookup]
    exact ⟨⟨_, .here stands⟩, hy⟩)
  rintro value _ ⟨types2, objects2, rfl, since2, h2, made⟩
  exact ⟨types2, objects2, rfl, since2, h2, made⟩
rests_on closed_over_goes
end Language.Kernel
