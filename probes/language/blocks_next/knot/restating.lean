/- A case and a type of the block as they become when its containers have types of their own: `case_unnested` and `type_unnested` (wax/kernel/nested.wax). -/
import replacing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)} {objects : List Object} {nesting : Nesting} {block : WrittenBlock} {plain : List WrittenType} {done : Nat} {u : Nat} {w p : Value} {T C A : Nat} {α : Type}

/-! ### What something written becomes -/

/-- How a written thing of one kind reads in the objects, when it fits, and what it may become. -/
structure WrittenKind (world : World) (α : Type) where
  writes : List Object → α → Value → Prop
  fits : List Term → α → Prop
  becomes : Nesting → Hypotheses → α → α → Prop
  raw : Nesting → α → Prop
  seen : ∀ {objects others one value}, Sees objects others → writes objects one value → writes others one value
  still : ∀ {types types' one}, Later (typedBy types) (typedBy types') → fits types one → fits types' one
  later : ∀ {nesting nesting' before after one made}, becomes nesting before one made → nesting.Grows before nesting' → Later before after → becomes nesting' after one made
  kept : ∀ {nesting nesting' types one}, raw nesting one → fits types one → nesting.Grows (typedBy types) nesting' → raw nesting' one
/-- It became what its kind says, among a nesting that may have more types. -/
def Remade (kind : WrittenKind world α) (types : List Term) (s : Site) (held : List (Nat × Object)) (state : State) (nesting : Nesting) (block : WrittenBlock) (done u : Nat) (w p : Value) (T C A : Nat) (one : α) : Post := Right fun value after =>
  ∃ types' held' objects' nesting' plain' made, after = { state with objects := objects' } ∧ Progress world types s held state.objects nesting block done u w p T C A types' held' objects' nesting' plain' ∧
    kind.becomes nesting' (typedBy types') one made ∧ kind.writes ((s.by held).seen objects') made value ∧ kind.fits types' made
/-- A function that does so with every one. -/
def RemakesAll (kind : WrittenKind world α) (program : Program) (s : Site) (block : WrittenBlock) (done u : Nat) (w p : Value) (T C A : Nat) (key : String) (caught : List (String × Value)) : Prop :=
  ∀ {types : List Term} {held : List (Nat × Object)} {nesting : Nesting} {plain : List WrittenType} {one : α} {x : Value} {state : State}, Beside world types s held state.objects → Undone world types s held ((s.by held).seen state.objects) nesting block plain done u w p T C A →
    kind.writes ((s.by held).seen state.objects) one x → kind.fits types one → kind.raw nesting one → Calls program key [x] state (Remade kind types s held state nesting block done u w p T C A one) caught

/-! ### Lasting -/

theorem Nesting.Stood.still (h : nesting.Stood world types block plain done) (more : Later (typedBy types) (typedBy types')) : nesting.Stood world types' block plain done where
  parameters := fun one among => (h.parameters one among).imp more (Solid.still more)
  long := h.long
  filled := h.filled
  headers := fun place key at_ => let ⟨type, is, known⟩ := h.headers place key at_; ⟨type, is, more known⟩
  count := h.count
  contains := fun one among => (h.contains one among).imp_left (Solid.still more)
  raw := h.raw
  copies := fun place one type at_ at_' => (h.copies place one type at_ at_').imp more (·.later .here more)
  fits := fun type among => (h.fits type among).imp (Solid.still more) fun cases case among => (cases case among).still more
  apart := h.apart
theorem Undone.still {held' : List (Nat × Object)} {sight others : List Object} (h : Undone world types s held sight nesting block plain done u w p T C A) (among_ : ∀ one ∈ held, one.1 ∈ [u, T, C, A] → one ∈ held') (sees : Sees sight others) (more : Later (typedBy types) (typedBy types')) :
    Undone world types' s held' others nesting block plain done u w p T C A where
  undoing := h.undoing.moved (fun _ place _ is => among_ _ is (by simp only [List.mem_cons, List.not_mem_nil, or_false] at place ⊢; rcases place with rfl | rfl <;> simp)) sees
  writes := h.writes.seen sees
  containers := let ⟨items, is, all⟩ := h.containers; ⟨items, among_ _ is (by simp), all.imp fun _ _ is => is.seen sees⟩
  added := let ⟨items, is, all⟩ := h.added; ⟨items, among_ _ is (by simp), all.imp fun _ _ is => is.seen sees⟩
  apart := h.apart
  stood := h.stood.still more
rests_on Undone.still

/-! ### Each of a list -/

/-- What stands of the nesting once so many are remade. -/
def Remaking (kind : WrittenKind world α) (types : List Term) (s : Site) (nesting : Nesting) (block : WrittenBlock) (done u : Nat) (w p : Value) (T C A : Nat) (all : List α) (results : List Value) (held' : List (Nat × Object)) (types' : List Term) (sight : List Object) : Prop :=
  ∃ nesting' plain' made, nesting.Grows (typedBy types) nesting' ∧ Later (typedBy types) (typedBy types') ∧ Undone world types' s held' sight nesting' block plain' done u w p T C A ∧ Matched (kind.writes sight) made results ∧
    ∀ (place : Nat) new, made[place]? = some new → ∃ one, all[place]? = some one ∧ kind.becomes nesting' (typedBy types') one new ∧ kind.fits types' new
theorem Remaking.steady (kind : WrittenKind world α) {all : List α} : Steady (Remaking kind types s nesting block done u w p T C A all) := by
  intro held results types1 types2 objects others more sees h
  obtain ⟨nesting', plain', made, grows, later, undone, matched, each⟩ := h
  exact ⟨nesting', plain', made, grows, fun is => more (later is), undone.still (fun _ is _ => is) sees more, matched.imp fun _ _ is => kind.seen sees is, fun place new at_ => let ⟨one, is, becomes, fits⟩ := each place new at_; ⟨one, is, kind.later becomes .here more, kind.still more fits⟩⟩
theorem Remaking.starts (kind : WrittenKind world α) {all : List α} {sight : List Object} (undone : Undone world types s held sight nesting block plain done u w p T C A) : Remaking kind types s nesting block done u w p T C A all [] held types sight :=
  ⟨nesting, plain, [], .here, fun is => is, undone, ⟨rfl, by simp⟩, by simp⟩
/-- What `map` asks of the function given, when that remakes each. -/
theorem RemakesAll.asks (kind : WrittenKind world α) {program : Program} {key : String} {caught : List (String × Value)} (remakes : RemakesAll kind program s block done u w p T C A key caught) {all : List α} {items : List Value} {state : State}
    (written : Matched (kind.writes ((s.by held).seen state.objects)) all items) (fits : ∀ one ∈ all, kind.fits types one) (raw : ∀ one ∈ all, kind.raw nesting one) : AsksAltering program world types s [u, T, C, A] held state items (Remaking kind types s nesting block done u w p T C A all) key caught := by
  intro out results item held' types' now at_ outside only h globals_ world_ more sees ⟨nesting', plain', made, grows, later, undone, matched, each⟩
  obtain ⟨one, one_is⟩ : ∃ one, all[results.length]? = some one := ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp at_).1; rw [written.1] at this; exact this)⟩
  obtain ⟨_, item_is, one_written⟩ := written.2 _ _ one_is
  cases at_.symm.trans item_is
  refine (remakes h (undone.still (fun _ is _ => List.mem_cons_of_mem _ is) (fun is _ => is) fun is => is) (kind.seen sees one_written) (kind.still later (fits one (List.mem_of_getElem? one_is))) (kind.kept (raw one (List.mem_of_getElem? one_is)) (fits one (List.mem_of_getElem? one_is)) grows)).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
  obtain ⟨types2, held2, objects2, nesting2, plain2, new, rfl, next, becomes, new_written, new_fits⟩ := given
  refine ⟨types2, objects2, held2, rfl, next.since, next.only, next.beside, fun rest is => ?_⟩
  subst is
  refine ⟨nesting2, plain2, made ++ [new], grows.then later next.grows, fun is => next.since.extends (later is), next.undone.still (fun one is place => ?_) (fun is _ => is) (fun is => is), (matched.imp fun _ _ is => kind.seen next.since.sees is).add new_written, fun place other at' => ?_⟩
  · rcases List.mem_cons.mp is with rfl | is
    · exact absurd place outside
    · exact is
  · rcases Nat.lt_or_ge place made.length with low | high
    · rw [List.getElem?_append_left low] at at'
      obtain ⟨one, is, becomes, fits⟩ := each place other at'
      exact ⟨one, is, kind.later becomes next.grows next.since.extends, kind.still next.since.extends fits⟩
    · have low := (List.getElem?_eq_some_iff.mp at').1
      obtain rfl : place = made.length := by simp at low; omega
      obtain rfl : new = other := by simpa using at'
      exact ⟨one, by rw [← matched.1]; exact one_is, becomes, new_fits⟩
rests_on RemakesAll.asks

/-! ### A case -/

/-- A case is its type. -/
def caseKind (world : World) : WrittenKind world Term where
  writes := WritesCase
  fits := fun types => Solid world types 0
  becomes := Restated
  seen := WritesCase.seen
  still := fun more fits => fits.still more
  later := Restated.later
  raw := Nesting.Raw
  kept := fun raw fits grows => raw.later fits.fit.known grows
/-- `case_unnested`. -/
theorem case_unnested_goes (whole : world.Whole) (owned : world.Owned) (depth : Nat) {case : Term} {x : Value} {state : State} (h : Beside world types s held state.objects) (undone : Undone world types s held ((s.by held).seen state.objects) nesting block plain done u w p T C A)
    (hx : WritesCase ((s.by held).seen state.objects) case x) (fits : Solid world types 0 case) (raw : nesting.Raw case) :
    Calls (checking depth) (key% "case_unnested (Unnesting, WrittenCase) -> WrittenCase") [.object u, x] state (Remade (caseKind world) types s held state nesting block done u w p T C A case) := by
  obtain ⟨address, name, type, rfl, there, type_⟩ := _root_.id hx
  have start := Progress.start h undone
  have reads {types : List Term} {objects : List Object} (h : Beside world types s held objects) := undone.undoing.reads h
  refine Calls.right (function := function% "case_unnested (Unnesting, WrittenCase) -> WrittenCase") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [reads h, part_is (hide_sees there (by nofun)), List.lookup]
  onward Beside.entered (state := State.mk _ _ _ _) (by exact h) (by exact type_) fits.fit
  rintro _ _ ⟨types1, objects1, rfl, since1, h1, entered, rest, binders, list, rest_, rfl, binders_there, -, -, opens, -, items, items_there, count_, -⟩
  have now1 := start.goes_on since1 h1
  have parameters_ := now1.undone.undoing.parameters.held
  have same : Restated nesting (typedBy types1) case case := .inl rfl
  straight [part_is (hide_sees binders_there (by nofun)), List.lookup]
  refine (entered_list_count _ (by exact hide_sees items_there (by nofun)) _).mpr ?_
  straight [reads h1, List.lookup]
  refine (count_is (parameters_.seen hide_sees) _ (by rfl) _).mpr ?_
  straight [↓(below _ _).calls]
  have unchanged {types' : List Term} {objects' : List Object} (now : Progress world types s held state.objects nesting block done u w p T C A types' held objects' nesting plain) :
      Progress world types s held state.objects nesting block done u w p T C A types' held objects' nesting plain ∧ (caseKind world).becomes nesting (typedBy types') case case ∧ (caseKind world).writes ((s.by held).seen objects') case (.object address) ∧ (caseKind world).fits types' case :=
    ⟨now, .inl rfl, hx.seen now.since.sees, now.since.solid fits⟩
  refine ⟨fun _ => ⟨_, _, _, ⟨_, now1⟩, _, (unchanged now1).2⟩, fun enough => ?_⟩
  have enough : nesting.parameters.length ≤ case.spans := by have := opens.spans; have long := count_; omega
  have there1 := now1.since.sees there (by nofun)
  have closed : ∀ value ∈ (nesting.parameters.map (·.1)).map Term.free, value.loose = 0 := fun value among => let ⟨_, _, is⟩ := List.mem_map.mp among; is ▸ rfl
  straight [part_is (hide_sees there1 (by nofun)), reads h1, List.lookup]
  onward Beside.goes (state := State.mk _ _ _ _) (by exact h1) fun places stands sees => stands.makes (after_arguments_is _ closed (by exact (type_.seen since1.sees).seen sees) (by exact parameters_.seen sees)) fun sees held => held.seen sees
  rintro inside _ ⟨types2, objects2, rfl, since2, h2, inside_⟩
  have now2 := now1.goes_on since2 h2
  straight []
  onward nests_goes whole _ (state := State.mk _ _ _ _) (by exact h2) (by exact now2.undone.undoing) (by exact inside_)
  rintro _ _ ⟨types3, objects3, rfl, since3, h3, yes, rfl⟩
  have now3 := now2.goes_on since3 h3
  cases yes with
  | false => straight [↓(inverted _).calls]; exact ⟨_, _, _, ⟨_, now3⟩, _, (unchanged now3).2⟩
  | true =>
  have there3 := now3.since.sees there (by nofun)
  straight [↓(inverted _).calls, part_is (hide_sees there3 (by nofun)), List.lookup]
  have inside_fits : Solid world types3 0 ((case.under ((nesting.parameters.map (·.1)).map Term.free).length).placed ((nesting.parameters.map (·.1)).map .free) 0) :=
    .placed (fun value among => by
      obtain ⟨key, keyed, rfl⟩ := List.mem_map.mp among
      obtain ⟨one, one_among, rfl⟩ := List.mem_map.mp keyed
      exact ⟨_, (now3.undone.stood.parameters one one_among).1⟩) (by simpa using (now3.since.solid fits).under _)
  onward (replaced_goes whole owned _).2 (state := State.mk _ _ _ _) (by exact h3) (by exact now3.undone) (by exact inside_.seen since3.sees) inside_fits (fun key at_ is => by
    rcases frees_placed_all at_ with at_ | ⟨value, among, at_⟩
    · exact raw key (frees_under at_) is
    · obtain ⟨key', keyed, rfl⟩ := List.mem_map.mp among
      obtain rfl := List.mem_singleton.mp at_
      exact keyed)
  rintro made _ ⟨types4, held4, objects4, nesting4, plain4, new, rfl, next, unnests, made_, made_fits⟩
  have now4 := now3.then next
  have made_ : Held ((s.by held4).seen objects4) new made := by rw [next.only.by]; exact made_
  straight []
  onward (over_parameters_goes (function := false) (state := State.mk _ _ _ _) (by exact now4.beside) (by rw [now4.only.by]; exact now4.undone.undoing) (fun one among => (now4.undone.stood.parameters one among).1) (by exact made_)).followed
  rintro closed_ _ ⟨types5, objects5, rfl, since5, h5, closed_is⟩
  have now5 := now4.goes_on since5 h5
  straight [↓case_made]
  obtain ⟨since6, h6⟩ := h5.makes [.record "WrittenCase" [("name", .text name), ("type", closed_)]]
  have now6 := now5.goes_on since6 h6
  have same_parameters : nesting4.parameters = nesting.parameters := let ⟨_, is, _⟩ := next.grows; is ▸ rfl
  refine ⟨types5, held4, nesting4, ⟨plain4, now6⟩, Term.over false nesting4.parameters new, .inr ⟨new, ?_, rfl, same_parameters ▸ enough⟩, ?_, ?_⟩
  · rw [same_parameters]; simpa [List.map_map, Function.comp_def] using unnests.later .here (since5.then since6).extends
  · rw [now4.only.by] at since6 closed_is
    exact ⟨objects5.length, name, closed_, rfl, now4.only.by ▸ h5.stands.sees_new (Nat.le_refl _) (by simp), closed_is.seen since6.sees⟩
  · exact .over (fun one among => (now6.undone.stood.parameters one among).2) ((since5.then since6).solid made_fits)
rests_on case_unnested_goes

/-! ### A type -/

list_maps cases_restated case_list "WrittenCase" case_list "WrittenCase" followed
list_words block_type_list "BlockType"
list_maps families_restated block_type_list "BlockType" block_type_list "BlockType" followed
/-- A type stays what it is, and each of its cases is restated. -/
def RestatedType (nesting : Nesting) (hypotheses : Hypotheses) (type type' : WrittenType) : Prop :=
  type'.type = type.type ∧ type'.cases.length = type.cases.length ∧ ∀ (place : Nat) case case', type.cases[place]? = some case → type'.cases[place]? = some case' → Restated nesting hypotheses case case'
def familyKind (world : World) : WrittenKind world WrittenType where
  writes := WritesType
  fits := fun types type => Solid world types 0 type.type ∧ ∀ case ∈ type.cases, Solid world types 0 case
  becomes := RestatedType
  seen := WritesType.seen
  still := fun more fits => ⟨fits.1.still more, fun case among => (fits.2 case among).still more⟩
  later := fun ⟨header, count, each⟩ grows more => ⟨header, count, fun place case case' at_ at_' => (each place case case' at_ at_').later grows more⟩
  raw := fun nesting type => ∀ case ∈ type.cases, nesting.Raw case
  kept := fun raw fits grows case among => (raw case among).later (fits.2 case among).fit.known grows
/-- The places that change are places of objects. -/
theorem Undone.within {sight : List Object} (undone : Undone world types s held sight nesting block plain done u w p T C A) (h : Beside world types s held objects) : ∀ place ∈ [u, T, C, A], place < objects.length := by
  have inside {place : Nat} {object : Object} (is : (place, object) ∈ held) : place < objects.length := (List.getElem?_eq_some_iff.mp (h.is is)).1
  obtain ⟨_, one, -⟩ := undone.undoing.record
  obtain ⟨_, two, -⟩ := undone.undoing.types
  obtain ⟨_, three, -⟩ := undone.containers
  obtain ⟨_, four, -⟩ := undone.added
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl) <;> exact inside ‹_›
/-- What a list is once each is remade, the list beside. -/
def RemadeAll (kind : WrittenKind world α) (types : List Term) (s : Site) (held : List (Nat × Object)) (state : State) (nesting : Nesting) (block : WrittenBlock) (done u : Nat) (w p : Value) (T C A : Nat) (all : List α) : Post := Right fun value after =>
  ∃ types' held' objects' nesting' plain' made, after = { state with objects := objects' } ∧ Progress world types s held state.objects nesting block done u w p T C A types' held' objects' nesting' plain' ∧
    made.length = all.length ∧ Each ((s.by held).seen objects') (kind.writes ((s.by held).seen objects')) made value ∧ ∀ (place : Nat) new, made[place]? = some new → ∃ one, all[place]? = some one ∧ kind.becomes nesting' (typedBy types') one new ∧ kind.fits types' new
theorem Undone.mapped (kind : WrittenKind world α) {program : Program} {key : String} {values : List Value} {caught : List (String × Value)} {all : List α} {count : Nat} {state : State} (counts : count = all.length)
    (mapped : Calls program key values state (KeptAltering world types s [u, T, C, A] held state (Remaking kind types s nesting block done u w p T C A all) count) caught) : Calls program key values state (RemadeAll kind types s held state nesting block done u w p T C A all) caught := by
  refine mapped.then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
  obtain ⟨types', objects', out, results, held', rfl, rfl, since, only, h, outside, long, nesting', plain', made, grows, later, undone, matched, each⟩ := given
  have less : Sees ((s.by ((out, .list results) :: held')).seen objects') ((s.by held).seen objects') := by
    rw [← only.by]; exact Site.with_sees (fun _ is => List.mem_cons_of_mem _ is)
  have shown : ((s.by held).seen objects')[out]? = some (.list results) := by rw [← only.by]; exact h.outside (news := [_]) List.mem_cons_self
  exact ⟨types', held', objects', nesting', plain', made, rfl, ⟨since, only, h.drops (news := [_]), grows, undone.still (fun _ is _ => is) less fun is => is⟩, by rw [← matched.1, long, counts], ⟨out, results, rfl, shown, matched.1, (matched.imp fun _ _ is => kind.seen less is).2⟩, each⟩
rests_on Undone.mapped
/-- `type_unnested`. -/
theorem type_unnested_goes (whole : world.Whole) (owned : world.Owned) (depth : Nat) {type : WrittenType} {x : Value} {state : State} (h : Beside world types s held state.objects) (undone : Undone world types s held ((s.by held).seen state.objects) nesting block plain done u w p T C A)
    (hx : WritesType ((s.by held).seen state.objects) type x) (fits : (familyKind world).fits types type) (raw : ∀ case ∈ type.cases, nesting.Raw case) :
    Calls (checking depth) (key% "type_unnested (Unnesting, BlockType) -> BlockType") [.object u, x] state (Remade (familyKind world) types s held state nesting block done u w p T C A type) := by
  obtain ⟨address, name, header, cases_, rfl, there, header_, list, items, rfl, listed, count, each⟩ := hx
  refine Calls.right (function := function% "type_unnested (Unnesting, BlockType) -> BlockType") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  have parts (less : Nat) : RemakesAll (caseKind world) (checking less) s block done u w p T C A (key% "λ (fn λ<Unnesting>, WrittenCase) -> WrittenCase" ∈ "type_unnested (Unnesting, BlockType) -> BlockType") [(variable% "u" ∈ "type_unnested (Unnesting, BlockType) -> BlockType", .object u)] := by
    intro types held nesting plain one x state h undone hx fits raw
    refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth' _ => ?_
    straight []
    ending case_unnested_goes whole owned depth' (state := State.mk _ _ _ _) (by exact h) (by exact undone) (by exact hx) (by exact fits) raw
    rintro value _ ⟨types', held', objects', nesting', plain', made, rfl, is⟩; exact ⟨types', held', objects', nesting', plain', made, rfl, is⟩
  have mapped := cases_restated_altering (depth := depth) (state := State.mk [(variable% "u" ∈ "type_unnested (Unnesting, BlockType) -> BlockType", .object u), (variable% "type" ∈ "type_unnested (Unnesting, BlockType) -> BlockType", .object address)] state.globals state.objects state.world) [u, T, C, A] (undone.within h) _ (Remaking.steady (caseKind world)) (by exact h) (by exact listed) (by exact Remaking.starts (caseKind world) undone)
    fun less _ => RemakesAll.asks (caseKind world) (parts less) ⟨count, each⟩ fits.2 raw
  onward Undone.mapped (caseKind world) count mapped
  rintro restated _ ⟨types1, held1, objects1, nesting1, plain1, cases, rfl, now1, long, restated_, became⟩
  straight [↓type_made]
  obtain ⟨since2, h2⟩ := now1.beside.makes [.record "BlockType" [("name", .text name), ("type", header), ("cases", restated)]]
  have now2 := now1.goes_on since2 h2
  rw [now1.only.by] at since2
  refine ⟨types1, held1, nesting1, ⟨plain1, now2⟩, ⟨type.type, cases⟩, ⟨rfl, long, fun place case case' at_ at_' => ?_⟩,
    ⟨objects1.length, name, header, restated, rfl, now1.only.by ▸ now1.beside.stands.sees_new (Nat.le_refl _) (by simp), header_.seen now2.since.sees, restated_.seen since2.sees fun _ _ => WritesCase.seen since2.sees⟩, now1.since.solid fits.1, fun case among => ?_⟩
  · obtain ⟨one, is, became, -⟩ := became place case' at_'
    cases at_.symm.trans is; exact became
  · obtain ⟨place, at_⟩ := List.getElem?_of_mem among
    exact (became place case at_).elim fun _ is => is.2.2
rests_on type_unnested_goes
end Language.Kernel
