p='statements_made.lean'; s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
r("import doors\n","import doors\nimport firing\n")
s=s.replace("numbers_there","numbers_here")
r("literals_there","literals_here",s.count("literals_there")); r("integers_there","integers_here",s.count("integers_there"))
r("/-- What is written with:","""/-- The object is a function bound to this shortcut. -/
def BoundTo (objects : List Object) (shortcut : Shortcut) (function item : Value) : Prop := ∃ bound statements, item = .object bound ∧ objects[bound]? = some (.record "BoundFunction" [("function", function), ("kind", .case shortcut.named []), ("statements", statements)])
/-- Whichever function the numbers have first for this shortcut is this one. -/
def State.Finds (s : State) (own : Nat → Bool) (n : Nat) (shortcut : Shortcut) (term : Term) : Prop := ∃ list items, s.part "shortcuts" (.object n) = some (.object list) ∧ s.objects[list]? = some (.list items) ∧
  (∀ item ∈ items, ∃ other function, BoundTo (hide own s.objects) other function item) ∧
  ∀ (place : Nat) item function, items[place]? = some item → BoundTo (hide own s.objects) shortcut function item → (∀ before < place, ∀ item function, items[before]? = some item → ¬ BoundTo (hide own s.objects) shortcut function item) → Held (hide own s.objects) term function
/-- What is written with:""")
r("structure Telling (x : Wording) (own","structure Telling (x : Wording) (known : Shortcut → Term) (own")
s=s.replace("Telling x own","Telling x known own")
r("  integers : kind = .difference →","  bound : ∀ one ∈ kind.needs, State.Finds s own n one (known one)\n  integers : kind = .difference →")
r("variable {x : Wording} {own","variable {x : Wording} {bound : Shortcut → Term} {own")
s=s.replace("(Telling x known own e n l i kind) where","(Telling x bound own e n l i kind) where").replace('=> Telling x known own e n l i kind','=> Telling x bound own e n l i kind')
r("h.split.imp fun _ is => is.later .., fun is =>","h.split.imp fun _ is => is.later .., fun one is => (h.bound one is).later .., fun is =>")
r("variable {x : Wording} {bound","""theorem BoundTo.seen {objects others : List Object} {shortcut : Shortcut} {function item : Value} (sees : Sees objects others) (h : BoundTo objects shortcut function item) : BoundTo others shortcut function item :=
  let ⟨bound, statements, is, there⟩ := h; ⟨bound, statements, is, sees there (by nofun)⟩
theorem Shortcut.named_once {one other : Shortcut} (h : one.named = other.named) : one = other := by revert h; cases one <;> cases other <;> decide
/-- An object known to be one keeps being it. -/
theorem BoundTo.back {objects others : List Object} {shortcut other : Shortcut} {function function' item : Value} (sees : Sees objects others) (is : BoundTo objects other function' item) (h : BoundTo others shortcut function item) : BoundTo objects shortcut function item := by
  obtain ⟨bound, statements, rfl, there⟩ := is
  obtain ⟨_, _, same, there'⟩ := h
  cases same
  have := (sees there (by nofun)).symm.trans there'
  simp only [Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, Value.case.injEq] at this
  obtain ⟨-, ⟨-, rfl⟩, ⟨-, named, -⟩, ⟨-, rfl⟩, -⟩ := this
  exact ⟨bound, _, rfl, by rw [there, named]⟩
theorem State.Finds.later {s : State} {own : Nat → Bool} {n : Nat} {shortcut : Shortcut} {term : Term} (more : List Object) (locals : List (String × Value)) (h : State.Finds s own n shortcut term) : State.Finds { s.plus more with locals } own n shortcut term := by
  obtain ⟨list, items, at_, there, each, first⟩ := h
  have sees : Sees (hide own s.objects) (hide own (s.plus more).objects) := hides_more more
  refine ⟨list, items, part_later more locals at_, kept more there, fun item among => let ⟨other, function, is⟩ := each item among; ⟨other, function, is.seen sees⟩, fun place item function item_at is before => ?_⟩
  obtain ⟨_, _, known⟩ := each item (List.mem_of_getElem? item_at)
  exact (first place item function item_at (known.back sees is) fun earlier less item function at_ is => before earlier less item function at_ (is.seen sees)).seen sees
variable {x : Wording} {bound""")
i=s.index("rests_on numbers_here")
s=s[:i]+'''/-! ### A function that must be bound before -/

theorem bound_first {items : List Value} {list : Nat} {key : String} {held : List (String × Value)} (fits : Nat → Prop) (state : State) (there : state.objects[list]? = some (.list items))
    (asks : ∀ (done : Nat) item (locals : List (String × Value)), items[done]? = some item → Calls exported key [item] (State.mk locals state.globals state.objects state.world) (Right fun value after => after = State.mk locals state.globals state.objects state.world ∧ ∃ yes, value = .truth yes ∧ (yes = true ↔ fits done)) held) :
    Calls exported (key% "find (list<BoundFunction>, (BoundFunction) -> bool) -> BoundFunction?") [.object list, .function key held] state (Right fun value after => after = state ∧ (value = .nothing ∨ ∃ place : Nat, items[place]? = some value ∧ fits place ∧ ∀ before < place, ¬ fits before)) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward bound_list_sought fits (State.mk _ _ _ _) (by exact there) (by exact asks)
  rintro _ _ ⟨rfl, ⟨rfl, none⟩ | ⟨place, rfl, inside, is, before⟩⟩
  · straight [↓(same_ints _ _).calls]
  · straight [↓(same_ints _ _).calls]
    refine fun _ => ?_
    ending bound_list_item (place + 1) (State.mk _ _ _ _) (by exact there)
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((place : Int) + 1 - 1).toNat = place by omega] at item_at
    exact ⟨rfl, .inr ⟨place, item_at, is, before⟩⟩
theorem bound_function_finds {s : State} {n : Nat} {shortcut : Shortcut} {term : Term} (finds : State.Finds s own n shortcut term) :
    Calls exported (key% "bound_function (Numbers, Shortcut) -> Term?") [.object n, .case shortcut.named []] s (Right fun value after => after = s ∧ (value = .nothing ∨ (∃ address, value = .object address) ∧ Held (hide own s.objects) term value)) := by
  obtain ⟨list, items, at_, there, each, first⟩ := finds
  have sees : Sees (hide own s.objects) s.objects := hide_sees
  have reads : ∀ locals, (State.mk locals s.globals s.objects s.world).part "shortcuts" (.object n) = some (.object list) := fun _ => at_
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [reads]
  onward bound_first (fun place => ∃ item function, items[place]? = some item ∧ BoundTo (hide own s.objects) shortcut function item) (State.mk _ _ _ _) (by exact there) (by
    intro done item locals item_at
    obtain ⟨other, function, bound, statements, rfl, record⟩ := each item (List.mem_of_getElem? item_at)
    have same : Gives exported (key% "== (Shortcut, Shortcut) -> bool") [.case other.named [], .case shortcut.named []] (.truth (other.named == shortcut.named)) := by
      have inner : Gives exported (key% "equals (Shortcut, Shortcut) -> bool") [.case other.named [], .case shortcut.named []] (.truth (other.named == shortcut.named)) := by word_does [State.operate]; rfl
      word_does [↓inner.calls]
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is (sees record (by nofun)), List.lookup, ↓same.calls]
    constructor
    · intro same; exact ⟨_, function, item_at, bound, statements, rfl, by rw [record, same]⟩
    · rintro ⟨_, _, at', _, _, is, record'⟩
      cases item_at.symm.trans at'
      cases is
      have := record.symm.trans record'
      simp only [Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, Value.case.injEq] at this
      exact this.2.2.1.2.1)
  rintro value _ ⟨rfl, rfl | ⟨place, item_at, ⟨item, function, at', is⟩, before⟩⟩
  · straight [↓bound_absent.calls]
  · cases item_at.symm.trans at'
    have held := first place _ function item_at is fun earlier less item function at_ is => before earlier less ⟨item, function, at_, is⟩
    obtain ⟨bound, statements, rfl, record⟩ := is
    straight [↓(bound_there _).calls, part_is (sees record (by nofun)), List.lookup]
    exact .inr ⟨held.address, held⟩
missing_word tells_term "Term"
theorem needed_replies {one : Shortcut} (needs : one ∈ kind.needs) : Replies own Known_ (key% "needed (Numbers, Shortcut, Shortcut) -> Term") [numbered, .same (.case one.named []), .same (.case kind.named [])] (.term (bound one)) := .still fun s of values fits => by
  match values, fits with
  | [_, _, _], ⟨rfl, rfl, rfl, _⟩ =>
    have word : Gives exported (key% "SHORTCUT () -> text") [] (.text "shortcut") := by word_does []
    have texted (shortcut : Shortcut) : ∃ name, Gives exported (key% "text (Shortcut) -> text") [.case shortcut.named []] (.text name) := by cases shortcut <;> exact ⟨_, by word_does [Shortcut.named]⟩
    obtain ⟨first, first_is⟩ := texted one
    obtain ⟨second, second_is⟩ := texted kind
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    onward bound_function_finds (own := own) (s := State.mk _ _ _ _) (by exact (of.bound one needs))
    rintro value _ ⟨rfl, rfl | ⟨⟨address, rfl⟩, held⟩⟩
    · straight [↓term_absent.calls, ↓word.calls, ↓first_is.calls, ↓second_is.calls, ↓(texts_joined _ _).calls]
      ending refused_right _ _ (State.mk _ _ _ _) (fun _ _ => False)
      exact fun _ _ no => no.elim
    · straight [↓(term_there _).calls]
      exact held
rests_on bound_function_finds
rests_on needed_replies
'''+s[i:]
s=s.replace("Yields own Known_ known","Yields own Known_ known")
open(p,'w').write(s)