/- A term with the block's own types for its containers: `replaced` (wax/kernel/nested.wax). -/
import enlarged
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)} {objects : List Object} {nesting : Nesting} {block : WrittenBlock} {plain : List WrittenType} {done : Nat} {u : Nat} {w p : Value} {T C A : Nat}

/-- Every variable a container may name has a type. -/
theorem Nesting.Stood.typed (h : nesting.Stood world types block plain done) {key : Int} (among_ : key ∈ nesting.scope) : ∃ type, typedBy types key = some type := by
  simp only [Nesting.scope, Nesting.keys, List.mem_append, List.mem_map] at among_
  rcases among_ with ⟨one, among_, rfl⟩ | among_ | ⟨one, among_, rfl⟩
  · exact ⟨_, (h.parameters one among_).1⟩
  · obtain ⟨place, low, rfl⟩ := List.mem_iff_getElem.mp among_
    obtain ⟨type, -, known⟩ := h.headers place _ (List.getElem?_eq_getElem low)
    exact ⟨_, known⟩
  · obtain ⟨place, low, rfl⟩ := List.mem_iff_getElem.mp among_
    exact ⟨_, (h.copies place _ _ (List.getElem?_eq_getElem low) (List.getElem?_eq_getElem (by rw [h.count]; exact low))).1⟩
theorem Nesting.Stood.typed_added (h : nesting.Stood world types block plain done) {one : Int × Term} (among_ : one ∈ nesting.added) : ∃ type, typedBy types one.1 = some type :=
  h.typed (by simp only [Nesting.scope, Nesting.keys, List.mem_append]; exact .inr (.inr (List.mem_map_of_mem among_)))
/-- A variable that had no type before is none a container may name, however many types were added since. -/
theorem Nesting.Grows.outside {before after : Hypotheses} {nesting' : Nesting} {key : Int} {type : Term} (grows : nesting.Grows after nesting') (known : after key = some type) (new : before key = none) (typed : ∀ {key}, key ∈ nesting.scope → ∃ type, before key = some type) : key ∉ nesting'.scope := by
  obtain ⟨more, rfl, fresh⟩ := grows
  intro is
  have : key ∈ nesting.scope ∨ ∃ one ∈ more, one.1 = key := by
    simp only [Nesting.scope, Nesting.keys, List.map_append, List.mem_append, List.mem_map] at is ⊢
    rcases is with is | is | is | is
    · exact .inl (.inl is)
    · exact .inl (.inr (.inl is))
    · exact .inl (.inr (.inr is))
    · exact .inr is
  rcases this with is | ⟨one, among_, rfl⟩
  · obtain ⟨_, is⟩ := typed is; rw [new] at is; cases is
  · rw [fresh one among_] at known; cases known

/-- A function value is called by its key, with what it holds. -/
macro "given_function" : tactic => `(tactic| refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩)
/-- What `replaced` comes to: the term as `Unnests` says, among a nesting that may have more types. -/
def Replaced (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (state : State) (nesting : Nesting) (block : WrittenBlock) (done u : Nat) (w p : Value) (T C A : Nat) (term : Term) : Post := Right fun value after =>
  ∃ types' held' objects' nesting' plain' made, after = { state with objects := objects' } ∧ Progress world types s held state.objects nesting block done u w p T C A types' held' objects' nesting' plain' ∧
    Unnests nesting' (typedBy types') term made ∧ Held ((s.by held).seen objects') made value ∧ Solid world types' 0 made
/-- A function value that does so with every term. -/
def Replaces (program : Program) (world : World) (s : Site) (block : WrittenBlock) (done u : Nat) (w p : Value) (T C A : Nat) (key : String) (caught : List (String × Value)) : Prop :=
  ∀ {types : List Term} {held : List (Nat × Object)} {nesting : Nesting} {plain : List WrittenType} {term : Term} {x : Value} {state : State}, Beside world types s held state.objects → Undone world types s held ((s.by held).seen state.objects) nesting block plain done u w p T C A →
    Held ((s.by held).seen state.objects) term x → Solid world types 0 term → nesting.Raw term → Calls program key [x] state (Replaced world types s held state nesting block done u w p T C A term) caught
/-- A term made of terms that hold, beside objects that change. -/
theorem Beside.makes_term {key : String} {values : List Value} {state : State} {term : Term} (h : Beside world types s held state.objects) (makes : ∀ {seen : State}, Sees ((s.by held).seen state.objects) seen.objects → Makes key values seen term) :
    Calls exported key values state (ComesBeside world types s held state fun _ objects value => Held objects term value) :=
  h.goes fun places stands sees => stands.makes (makes (seen := state.hiding (s.with places).own) sees) fun sees held => held.seen sees
/-- A binder's body, read with a variable of the domain as it was read. -/
def BodyReplaced (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (state : State) (nesting : Nesting) (block : WrittenBlock) (done u : Nat) (w p : Value) (T C A : Nat) (domain body : Term) : Post := Right fun value after =>
  ∃ types' held' objects' nesting' plain' key made, after = { state with objects := objects' } ∧ Progress world types s held state.objects nesting block done u w p T C A types' held' objects' nesting' plain' ∧
    Unnests nesting' (typedBy types') (body.read key) made ∧ typedBy types' key = some domain ∧ key ∉ body.frees ∧ key ∉ nesting'.scope ∧ Held ((s.by held).seen objects') (made.enclosed key false 0) value ∧ Solid world types' 1 (made.enclosed key false 0)
/-- `body_read`. -/
theorem body_read_goes (depth : Nat) {key : String} {caught : List (String × Value)} (reads : ∀ less < depth, Replaces (checking less) world s block done u w p T C A key caught) {domain body : Term} {binder : String} {x y : Value} {state : State} (h : Beside world types s held state.objects)
    (undone : Undone world types s held ((s.by held).seen state.objects) nesting block plain done u w p T C A) (hx : Held ((s.by held).seen state.objects) domain x) (hy : Held ((s.by held).seen state.objects) body y) (domain_fits : Solid world types 0 domain) (fits : Solid world types 1 body) (raw : nesting.Raw body) :
    Calls (checking depth) (key% "body_read (Checker, text, Term, Term, (Term) -> Term) -> Term") [.object s.checker, .text binder, x, y, .function key caught] state (BodyReplaced world types s held state nesting block done u w p T C A domain body) := by
  refine Calls.right (function := function% "body_read (Checker, text, Term, Term, (Term) -> Term) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward Beside.supposes binder (state := State.mk _ _ _ _) (by exact h) (by exact hx) domain_fits.fit
  rintro bound _ ⟨types1, objects1, rfl, since1, h1, id, new, varies, known⟩
  have variable_fits : Solid world types1 0 (.free id) := ⟨_, known⟩
  straight []
  onward Beside.placed (value := .free id) (state := State.mk _ _ _ _) (by exact h1) rfl (by exact hy.seen since1.sees) (by exact varies.held)
  rintro opened _ ⟨types2, objects2, rfl, since2, h2, opened_⟩
  straight []
  have goes := (Progress.start h undone).goes_on (since1.then since2) h2
  given_function
  refine (reads depth (by omega) (state := State.mk _ _ _ _) (by exact h2) (by exact goes.undone) (by exact opened_) (Solid.placed (values := [.free id]) (by simpa using since2.solid variable_fits) (since2.solid (since1.solid fits))) (raw.read fun is => let ⟨_, known⟩ := undone.stood.typed is; by rw [new] at known; cases known)).then ?_
  rintro (replaced_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
  obtain ⟨types3, held3, objects3, nesting3, plain3, made, rfl, next, unnests, made_, made_fits⟩ := given
  have all := goes.then next
  have since := since2.then next.since
  straight []
  onward variable_id_reads (State.mk _ _ _ _) (seen := (s.by held).seen objects3) (by exact hide_sees) (by exact varies.seen since.sees)
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  have made_ : Held ((s.by held3).seen objects3) made replaced_ := by rw [next.only.by]; exact made_
  onward Beside.makes_term (state := State.mk _ _ _ _) (by exact next.beside) fun {seen} sees => abstracted_is id seen (made_.seen sees)
  rintro value _ ⟨types4, objects4, rfl, since4, h4, value_⟩
  have last := all.goes_on since4 h4
  have still : ∀ {key type}, typedBy types3 key = some type → typedBy types4 key = some type := since4.extends
  refine ⟨types4, held3, objects4, nesting3, plain3, id, made, rfl, last, unnests.later .here still, still (since.extends known), fun named => ?_, ?_, by rw [next.only.by] at value_; exact value_, (since4.solid made_fits).enclosed id false⟩
  · obtain ⟨type, is⟩ := fits.fit.known id named; rw [new] at is; cases is
  · exact next.grows.outside (before := typedBy types) (since2.extends known) new undone.stood.typed
rests_on body_read_goes

/-! ### One part after the other -/
section
variable {program : Program} {types₁ : List Term} {held₁ : List (Nat × Object)} {objects₁ : List Object} {nesting₁ : Nesting} {plain₁ : List WrittenType} {key : String} {caught : List (String × Value)} {term : Term} {state : State}

/-- The next part, read where others were read before. -/
theorem Replaces.next {x : Value} (reads : Replaces program world s block done u w p T C A key caught) (now : Progress world types s held objects nesting block done u w p T C A types₁ held₁ objects₁ nesting₁ plain₁) (is : state.objects = objects₁)
    (hx : Held ((s.by held).seen objects₁) term x) (fits : Solid world types₁ 0 term) (raw : nesting₁.Raw term) : Calls program key [x] state (Right fun value after => ∃ types' held' objects' nesting' plain' made, after = { state with objects := objects' } ∧
      Progress world types s held objects nesting block done u w p T C A types' held' objects' nesting' plain' ∧ nesting₁.Grows (typedBy types₁) nesting' ∧ Since world types₁ (s.by held) objects₁ types' objects' ∧
      Unnests nesting' (typedBy types') term made ∧ Held ((s.by held).seen objects') made value ∧ Solid world types' 0 made) caught := by
  subst is
  refine (reads now.beside (by rw [now.only.by]; exact now.undone) (by rw [now.only.by]; exact hx) fits raw).so fun value after given => ?_
  obtain ⟨types', held', objects', nesting', plain', made, rfl, next, unnests, made_, fits⟩ := given
  exact ⟨types', held', objects', nesting', plain', made, rfl, now.then next, next.grows, now.only.by ▸ next.since, unnests, by rw [now.only.by] at made_; exact made_, fits⟩
/-- A binder's body, read where others were read before: the function value given with the term. -/
def Bodies (program : Program) (world : World) (s : Site) (block : WrittenBlock) (done u : Nat) (w p : Value) (T C A : Nat) (key : String) (caught : List (String × Value)) : Prop :=
  ∀ {types : List Term} {held : List (Nat × Object)} {nesting : Nesting} {plain : List WrittenType} {domain body : Term} {binder : String} {x y : Value} {state : State}, Beside world types s held state.objects → Undone world types s held ((s.by held).seen state.objects) nesting block plain done u w p T C A →
    Held ((s.by held).seen state.objects) domain x → Held ((s.by held).seen state.objects) body y → Solid world types 0 domain → Solid world types 1 body → nesting.Raw body → Calls program key [.text binder, x, y] state (BodyReplaced world types s held state nesting block done u w p T C A domain body) caught
theorem Bodies.next {domain body : Term} {binder : String} {x y : Value} (reads : Bodies program world s block done u w p T C A key caught) (now : Progress world types s held objects nesting block done u w p T C A types₁ held₁ objects₁ nesting₁ plain₁) (is : state.objects = objects₁)
    (hx : Held ((s.by held).seen objects₁) domain x) (hy : Held ((s.by held).seen objects₁) body y) (domain_fits : Solid world types₁ 0 domain) (fits : Solid world types₁ 1 body) (raw : nesting₁.Raw body) :
    Calls program key [.text binder, x, y] state (Right fun value after => ∃ types' held' objects' nesting' plain' key made, after = { state with objects := objects' } ∧
      Progress world types s held objects nesting block done u w p T C A types' held' objects' nesting' plain' ∧ nesting₁.Grows (typedBy types₁) nesting' ∧ Since world types₁ (s.by held) objects₁ types' objects' ∧
      Unnests nesting' (typedBy types') (body.read key) made ∧ typedBy types' key = some domain ∧ key ∉ body.frees ∧ key ∉ nesting'.scope ∧ Held ((s.by held).seen objects') (made.enclosed key false 0) value ∧ Solid world types' 1 (made.enclosed key false 0)) caught := by
  subst is
  refine (reads now.beside (by rw [now.only.by]; exact now.undone) (by rw [now.only.by]; exact hx) (by rw [now.only.by]; exact hy) domain_fits fits raw).so fun value after given => ?_
  obtain ⟨types', held', objects', nesting', plain', key, made, rfl, next, unnests, known, apart, outside, made_, fits⟩ := given
  exact ⟨types', held', objects', nesting', plain', key, made, rfl, now.then next, next.grows, now.only.by ▸ next.since, unnests, known, apart, outside, by rw [now.only.by] at made_; exact made_, fits⟩
/-- The term made of the parts. -/
theorem Progress.makes {values : List Value} {of : Term} (now : Progress world types s held state.objects nesting block done u w p T C A types₁ held₁ objects₁ nesting₁ plain₁) {locals : List (String × Value)}
    (makes : ∀ {seen : State}, Sees ((s.by held).seen objects₁) seen.objects → Makes key values seen term) (unnests : Unnests nesting₁ (typedBy types₁) of term) (fits : Solid world types₁ 0 term) :
    Calls exported key values (State.mk locals state.globals objects₁ state.world) (Right fun value after => ∃ types' held' objects' nesting' plain' made, after = State.mk locals state.globals objects' state.world ∧ Progress world types s held state.objects nesting block done u w p T C A types' held' objects' nesting' plain' ∧
      Unnests nesting' (typedBy types') of made ∧ Held ((s.by held).seen objects') made value ∧ Solid world types' 0 made) := by
  refine (now.beside.makes_term (state := State.mk _ _ _ _) fun sees => makes (by rw [now.only.by] at sees; exact sees)).so fun value after given => ?_
  obtain ⟨types', objects', rfl, since, h, value_⟩ := given
  rw [now.only.by] at value_
  exact ⟨types', held₁, objects', nesting₁, plain₁, term, rfl, now.goes_on since h, unnests.later .here since.extends, value_, since.solid fits⟩
end
macro "rebuilds% " : term => `(key% "rebuilt (Term, (Term) -> Term, (text, Term, Term) -> Term) -> Term")
/-- `rebuilt`: every part read, a binder's body under a variable of its own. -/
theorem parts_replaced_goes (depth : Nat) {key under : String} {caught caught' : List (String × Value)} (reads : ∀ less < depth, Replaces (checking less) world s block done u w p T C A key caught) (bodies : ∀ less < depth, Bodies (checking less) world s block done u w p T C A under caught')
    {term : Term} {x : Value} {state : State} (h : Beside world types s held state.objects) (undone : Undone world types s held ((s.by held).seen state.objects) nesting block plain done u w p T C A) (hx : Held ((s.by held).seen state.objects) term x) (fits : Solid world types 0 term) (raw : nesting.Raw term) :
    Calls (checking depth) rebuilds% [x, .function key caught, .function under caught'] state (Replaced world types s held state nesting block done u w p T C A term) := by
  have start := Progress.start h undone
  refine Calls.right (function := function% "rebuilt (Term, (Term) -> Term, (text, Term, Term) -> Term) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  cases term with
  | apply a b =>
    obtain ⟨_, ⟨f, g, rfl, hf, hg⟩, facts⟩ := hx.sight hide_sees
    straight [facts]
    given_function
    onward Replaces.next (reads depth (by omega)) (state := State.mk _ _ _ _) start rfl hf fits.1 (raw.part fun _ at_ => by simp [Term.frees, at_])
    rintro one _ ⟨types1, held1, objects1, nesting1, plain1, a', rfl, now1, grows1, since1, un1, one_, fit1⟩
    straight []
    given_function
    onward Replaces.next (reads depth (by omega)) (state := State.mk _ _ _ _) now1 rfl (hg.seen since1.sees) (since1.solid fits.2) ((raw.part fun _ at_ => by simp [Term.frees, at_]).later fits.2.fit.known now1.grows)
    rintro other _ ⟨types2, held2, objects2, nesting2, plain2, b', rfl, now2, grows2, since2, un2, other_, fit2⟩
    straight []
    ending now2.makes (fun {seen} sees => apply_made seen ((one_.seen since2.sees).seen sees) (other_.seen sees)) (.apply (un1.later grows2 since2.extends) un2) ⟨since2.solid fit1, fit2⟩
    rintro value _ ⟨types', held', objects', nesting', plain', made, rfl, is⟩; exact ⟨types', held', objects', nesting', plain', made, rfl, is⟩
  | lambda a b =>
    obtain ⟨_, ⟨binder, f, g, rfl, hf, hg⟩, facts⟩ := hx.sight hide_sees
    straight [facts]
    given_function
    onward Replaces.next (reads depth (by omega)) (state := State.mk _ _ _ _) start rfl hf fits.1 (raw.part fun _ at_ => by simp [Term.frees, at_])
    rintro one _ ⟨types1, held1, objects1, nesting1, plain1, a', rfl, now1, grows1, since1, un1, one_, fit1⟩
    straight []
    given_function
    onward Bodies.next (bodies depth (by omega)) (state := State.mk _ _ _ _) now1 rfl one_ (hg.seen since1.sees) fit1 (since1.solid fits.2) ((raw.part fun _ at_ => by simp [Term.frees, at_]).later fits.2.fit.known now1.grows)
    rintro other _ ⟨types2, held2, objects2, nesting2, plain2, key, b', rfl, now2, grows2, since2, un2, known, apart, outside, other_, fit2⟩
    straight []
    ending now2.makes (fun {seen} sees => lambda_made binder seen ((one_.seen since2.sees).seen sees) (other_.seen sees)) (.lambda key (un1.later grows2 since2.extends) un2 known apart outside) ⟨since2.solid fit1, fit2⟩
    rintro value _ ⟨types', held', objects', nesting', plain', made, rfl, is⟩; exact ⟨types', held', objects', nesting', plain', made, rfl, is⟩
  | pi a b =>
    obtain ⟨_, ⟨binder, f, g, rfl, hf, hg⟩, facts⟩ := hx.sight hide_sees
    straight [facts]
    given_function
    onward Replaces.next (reads depth (by omega)) (state := State.mk _ _ _ _) start rfl hf fits.1 (raw.part fun _ at_ => by simp [Term.frees, at_])
    rintro one _ ⟨types1, held1, objects1, nesting1, plain1, a', rfl, now1, grows1, since1, un1, one_, fit1⟩
    straight []
    given_function
    onward Bodies.next (bodies depth (by omega)) (state := State.mk _ _ _ _) now1 rfl one_ (hg.seen since1.sees) fit1 (since1.solid fits.2) ((raw.part fun _ at_ => by simp [Term.frees, at_]).later fits.2.fit.known now1.grows)
    rintro other _ ⟨types2, held2, objects2, nesting2, plain2, key, b', rfl, now2, grows2, since2, un2, known, apart, outside, other_, fit2⟩
    straight []
    ending now2.makes (fun {seen} sees => pi_made binder seen ((one_.seen since2.sees).seen sees) (other_.seen sees)) (.pi key (un1.later grows2 since2.extends) un2 known apart outside) ⟨since2.solid fit1, fit2⟩
    rintro value _ ⟨types', held', objects', nesting', plain', made, rfl, is⟩; exact ⟨types', held', objects', nesting', plain', made, rfl, is⟩
  | letIn a b c =>
    obtain ⟨_, ⟨binder, f, g, i, rfl, hf, hg, hi⟩, facts⟩ := hx.sight hide_sees
    straight [facts]
    given_function
    onward Replaces.next (reads depth (by omega)) (state := State.mk _ _ _ _) start rfl hf fits.1 (raw.part fun _ at_ => by simp [Term.frees, at_])
    rintro one _ ⟨types1, held1, objects1, nesting1, plain1, a', rfl, now1, grows1, since1, un1, one_, fit1⟩
    straight []
    given_function
    onward Replaces.next (reads depth (by omega)) (state := State.mk _ _ _ _) now1 rfl (hg.seen since1.sees) (since1.solid fits.2.1) ((raw.part fun _ at_ => by simp [Term.frees, at_]).later fits.2.1.fit.known now1.grows)
    rintro other _ ⟨types2, held2, objects2, nesting2, plain2, b', rfl, now2, grows2, since2, un2, other_, fit2⟩
    straight []
    given_function
    onward Bodies.next (bodies depth (by omega)) (state := State.mk _ _ _ _) now2 rfl (one_.seen since2.sees) ((hi.seen since1.sees).seen since2.sees) (since2.solid fit1) (since2.solid (since1.solid fits.2.2)) ((raw.part fun _ at_ => by simp [Term.frees, at_]).later fits.2.2.fit.known now2.grows)
    rintro last _ ⟨types3, held3, objects3, nesting3, plain3, key, c', rfl, now3, grows3, since3, un3, known, apart, outside, last_, fit3⟩
    straight []
    ending now3.makes (fun {seen} sees => let_in_made binder seen (((one_.seen since2.sees).seen since3.sees).seen sees) ((other_.seen since3.sees).seen sees) (last_.seen sees))
      (.letIn key ((un1.later grows2 since2.extends).later grows3 since3.extends) (un2.later grows3 since3.extends) un3 known apart outside) ⟨since3.solid (since2.solid fit1), since3.solid fit2, fit3⟩
    rintro value _ ⟨types', held', objects', nesting', plain', made, rfl, is⟩; exact ⟨types', held', objects', nesting', plain', made, rfl, is⟩
  | projection owner field of =>
    obtain ⟨_, ⟨f, g, rfl, hf, hg⟩, facts⟩ := hx.sight hide_sees
    straight [facts]
    given_function
    onward Replaces.next (reads depth (by omega)) (state := State.mk _ _ _ _) start rfl hg fits.2 (raw.part fun _ at_ => by simp [Term.frees, at_])
    rintro one _ ⟨types1, held1, objects1, nesting1, plain1, of', rfl, now1, grows1, since1, un1, one_, fit1⟩
    straight []
    ending now1.makes (fun {seen} sees => projection_made field seen ((hf.seen since1.sees).seen sees) (one_.seen sees)) (.projection owner field un1) ⟨fits.1, fit1⟩
    rintro value _ ⟨types', held', objects', nesting', plain', made, rfl, is⟩; exact ⟨types', held', objects', nesting', plain', made, rfl, is⟩
  | constant | large =>
    obtain ⟨_, ⟨name, list, rfl, items⟩, facts⟩ := hx.sight hide_sees
    straight [facts]
    exact ⟨_, _, _, ⟨_, start⟩, _, .same _, hx, fits⟩
  | _ =>
    obtain ⟨_, rfl, facts⟩ := hx.sight hide_sees
    straight [facts]
    exact ⟨_, _, _, ⟨_, start⟩, _, .same _, hx, fits⟩
rests_on parts_replaced_goes

/-- `rebuilt` with a checker: a binder's body is read under a variable of the checker's. -/
theorem rebuilt_goes (depth : Nat) {key : String} {caught : List (String × Value)} (reads : ∀ less < depth, Replaces (checking less) world s block done u w p T C A key caught)
    {term : Term} {x : Value} {state : State} (h : Beside world types s held state.objects) (undone : Undone world types s held ((s.by held).seen state.objects) nesting block plain done u w p T C A) (hx : Held ((s.by held).seen state.objects) term x) (fits : Solid world types 0 term) (raw : nesting.Raw term) :
    Calls (checking depth) (key% "rebuilt (Checker, Term, (Term) -> Term) -> Term") [.object s.checker, x, .function key caught] state (Replaced world types s held state nesting block done u w p T C A term) := by
  refine Calls.right (function := function% "rebuilt (Checker, Term, (Term) -> Term) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  ending parts_replaced_goes depth (fun less low => reads less (by omega)) (fun less low {types held nesting plain domain body binder x y state} h undone hx hy domain_fits fits raw => ?_) (state := State.mk _ _ _ _) h undone hx fits raw
  · refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth' _ => ?_
    straight []
    ending body_read_goes depth' (fun less' low' => reads less' (by omega)) (state := State.mk _ _ _ _) h undone hx hy domain_fits fits raw
    rintro value _ ⟨types', held', objects', nesting', plain', key, made, rfl, is⟩; exact ⟨types', held', objects', nesting', plain', key, made, rfl, is⟩
  · rintro value _ ⟨types', held', objects', nesting', plain', made, rfl, is⟩; exact ⟨types', held', objects', nesting', plain', made, rfl, is⟩
rests_on rebuilt_goes

/-- `replaced`. -/
theorem replaced_goes (whole : world.Whole) (owned : world.Owned) : ∀ depth, Replaces (checking depth) world s block done u w p T C A (key% "λ (fn λ<Unnesting>, Term) -> Term" ∈ "replaced (Unnesting, Term) -> Term") [(variable% "u" ∈ "replaced (Unnesting, Term) -> Term", .object u)] ∧
    ∀ {types : List Term} {held : List (Nat × Object)} {nesting : Nesting} {plain : List WrittenType} {term : Term} {x : Value} {state : State}, Beside world types s held state.objects → Undone world types s held ((s.by held).seen state.objects) nesting block plain done u w p T C A →
      Held ((s.by held).seen state.objects) term x → Solid world types 0 term → nesting.Raw term → Calls (checking depth) (key% "replaced (Unnesting, Term) -> Term") [.object u, x] state (Replaced world types s held state nesting block done u w p T C A term) := by
  intro depth
  induction depth using Nat.strongRecOn with | _ depth ih => ?_
  have parts : Replaces (checking depth) world s block done u w p T C A (key% "λ (fn λ<Unnesting>, Term) -> Term" ∈ "replaced (Unnesting, Term) -> Term") [(variable% "u" ∈ "replaced (Unnesting, Term) -> Term", .object u)] := by
    intro types held nesting plain term x state h undone hx fits raw
    refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth' _ => ?_
    straight []
    ending (ih depth' (by omega)).2 (state := State.mk _ _ _ _) h undone hx fits raw
    rintro value _ ⟨types', held', objects', nesting', plain', made, rfl, is⟩; exact ⟨types', held', objects', nesting', plain', made, rfl, is⟩
  refine ⟨parts, fun {types held nesting plain term x state} h undone hx fits raw => ?_⟩
  have start := Progress.start h undone
  have reads {types : List Term} {objects : List Object} (h : Beside world types s held objects) := undone.undoing.reads h
  refine Calls.right (function := function% "replaced (Unnesting, Term) -> Term") (by known) (by known) (by rfl) fun depth' _ => ?_
  straight [reads h, List.lookup]
  onward holds_is _ (State.mk _ _ _ _) (by exact hx.seen hide_sees) (by exact undone.undoing.variables h)
  rintro _ _ ⟨yes, more, rfl, rfl, -⟩
  obtain ⟨since1, h1⟩ := h.makes more
  have now1 := start.goes_on since1 h1
  cases yes with
  | false => straight [↓(inverted _).calls]; exact ⟨_, _, _, ⟨_, now1⟩, _, .same _, hx.seen since1.sees, since1.solid fits⟩
  | true =>
  straight [↓(inverted _).calls]
  onward container_of_goes whole _ (state := State.mk _ _ _ _) (by exact h1) (by exact now1.undone.undoing) (by exact hx.seen since1.sees)
  rintro found _ ⟨types2, objects2, rfl, since2, h2, found_⟩
  have now2 := now1.goes_on since2 h2
  have since := since1.then since2
  have hx2 := hx.seen since.sees
  have fits2 := since.solid fits
  rcases found_ with rfl | ⟨container, rest, is, contains, container_⟩
  · straight [↓(term_missing (.inl ⟨rfl, rfl⟩)).calls, ↓(inverted _).calls, reads h2, List.lookup]
    ending rebuilt_goes _ (fun less low => (ih less (by omega)).1) (state := State.mk _ _ _ _) (by exact h2) (by exact now2.undone) (by exact hx2) fits2 raw
    rintro value _ ⟨types3, held3, objects3, nesting3, plain3, made, rfl, next, unnests, made_, made_fits⟩
    exact ⟨types3, held3, objects3, nesting3, plain3, made, rfl, now2.then next, unnests, made_, made_fits⟩
  · subst is
    obtain ⟨container_fits, rest_fits⟩ := Solid.parts fits2
    obtain ⟨id, levels, args, _, container_is, -, -, -⟩ := id contains
    have arguments_ : (container.applied rest).arguments = args ++ rest := by rw [container_is]; simp [Term.arguments_applied, Term.arguments]
    have arguments_' : container.arguments = args := by rw [container_is]; simp [Term.arguments_applied, Term.arguments]
    obtain ⟨address, _, _, rfl, -⟩ := Held.is.mp container_
    have there_is (address : Nat) : Gives exported (key% "missing (Term?) -> bool") [.object address] (.truth false) := by word_does []
    have whole_is (address : Nat) : Gives exported (key% "! (Term?) -> Term") [.object address] (.object address) := by word_does [↓(there_is _).calls]
    straight [↓(term_missing (.inr ⟨⟨address, rfl⟩, rfl⟩)).calls, ↓(inverted _).calls, ↓(whole_is _).calls, optional_object]
    onward added_for_goes whole owned _ (state := State.mk _ _ _ _) (by exact h2) (by exact now2.undone) (by exact container_) contains container_fits (raw.part fun _ at_ => frees_applied.mpr (.inl at_))
    rintro named _ ⟨types3, held3, objects3, nesting3, plain3, key, rfl, next, among_, varies⟩
    have now3 := now2.then next
    have since3 := next.since
    straight [now3.undone.undoing.reads now3.beside, List.lookup]
    onward Beside.goes (state := State.mk _ _ _ _) (by exact now3.beside) fun places stands sees => arguments_comes stands (by rw [now3.only.by] at sees; exact (hx2.seen since3.sees).seen sees)
    rintro given _ ⟨types4, objects4, rfl, since4, h4, given_⟩
    have now4 := now3.goes_on since4 h4
    straight [now3.undone.undoing.reads h4, optional_object, ↓(whole_is _).calls]
    onward Beside.goes (state := State.mk _ _ _ _) (by exact h4) fun places stands sees => arguments_comes stands (by rw [now3.only.by] at since4 sees; exact ((container_.seen since3.sees).seen since4.sees).seen sees)
    rintro first _ ⟨types5, objects5, rfl, since5, h5, first_⟩
    have now5 := now4.goes_on since5 h5
    rw [arguments_] at given_; rw [arguments_'] at first_
    straight [↓(first_.counts (State.mk _ _ _ _) hide_sees _)]
    onward Beside.goes (state := State.mk _ _ _ _) (by exact h5) fun places stands sees => dropped_comes stands (count := args.length) (by simp) ((given_.seen since5.sees).seen sees)
    rintro dropped _ ⟨types6, objects6, rfl, since6, h6, dropped_⟩
    have now6 := now5.goes_on since6 h6
    rw [List.drop_left] at dropped_
    straight []
    onward Beside.goes (state := State.mk _ _ _ _) (by exact h6) fun places stands sees => joined_comes stands (by rw [now6.only.by] at sees; exact now6.undone.undoing.parameters.held.seen sees) (dropped_.seen sees)
    rintro all _ ⟨types7, objects7, rfl, since7, h7, all_⟩
    have now7 := now6.goes_on since7 h7
    have later : Since world types3 (s.by held3) objects3 types7 objects7 := since4.then (since5.then (since6.then since7))
    have last : (Term.free key).applied (nesting3.parameters.map (fun one => .free one.1) ++ rest) = (Term.free key).applied ((nesting3.parameters.map (·.1)).map .free ++ rest) := by rw [List.map_map]; rfl
    straight []
    have made_fits : Solid world types7 0 ((Term.free key).applied (nesting3.parameters.map (fun one => .free one.1) ++ rest)) := by
      have names_fits : Solid world types7 0 (.free key) := let ⟨_, known⟩ := now7.undone.stood.typed_added among_; ⟨_, known⟩
      refine Solid.applied (fun value among => ?_) names_fits
      rcases List.mem_append.mp among with among | among
      · obtain ⟨one, one_among, rfl⟩ := List.mem_map.mp among; exact ⟨_, (now7.undone.stood.parameters one one_among).1⟩
      · exact later.solid (since3.solid (rest_fits value among))
    ending now7.makes (fun {seen} sees => by
      rw [now6.only.by] at all_
      rw [now3.only.by] at later
      exact last ▸ apply_all_is seen ((varies.seen later.sees).held.seen sees) (all_.seen sees)) (.container rest among_) made_fits
    rintro value _ ⟨types', held', objects', nesting', plain', made, rfl, is⟩; exact ⟨types', held', objects', nesting', plain', made, rfl, is⟩
rests_on replaced_goes
end Language.Kernel
