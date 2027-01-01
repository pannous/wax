/- A checker beside the environment: begun, and supposing variables; and what is looked up of shortcuts and arguments. -/
import environment_doors
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

section
variable {signed : String → Signature → Prop} {kept_ : List (String × Ty)} {given_signed : signed given_key ⟨[], [.text, tTerm], .plain .truth⟩} {apart : ∀ key of, (key, of) ∈ kept_ → ∀ other ∈ ground_keys, other ≠ key}
local notation "G" => ground signed kept_ given_signed apart
variable {s two : Setting} {beside beside' : List (Nat × Object)} {globals : List (String × Value)} {objects : List Object} {values : List Value} {key : String}

/-- The environment with these beside it. -/
def Setting.with (s : Setting) (beside : List (Nat × Object)) : Setting := ⟨s.world, s.r.with beside, s.all, s.waits⟩
theorem Setting.own_moved (all : List.Perm (beside ++ s.r.beside) (beside' ++ two.r.beside)) (same : ∀ p, p ≠ .beside → s.r.places p = two.r.places p) : s.own beside = two.own beside' := by
  funext address
  rw [Setting.own_is, Setting.own_is, Bool.eq_iff_iff, Roll.with_own, Roll.with_own]
  refine or_congr (exists_congr fun p => and_congr_right fun other => by rw [same p other]) ?_
  simp only [List.mem_map]
  exact exists_congr fun one => and_congr_left fun _ => all.mem_iff
/-- What is beside may be the state's own from now on. -/
theorem Setting.Good.moved {after : List (Nat × Object)} (h : s.Good beside globals objects) (all : List.Perm (beside ++ s.r.beside) (beside' ++ after)) : (s.with after).Good beside' globals objects := by
  have lone : (s.with []).Good (beside ++ s.r.beside) globals objects := by
    have : (s.with []).r.with ((beside ++ s.r.beside) ++ (s.with []).r.beside) = s.r.with (beside ++ s.r.beside) := by simp [Setting.with, Roll.with]
    exact ⟨by rw [this]; exact h.toUpright, h.words⟩
  have turned := lone.perm all
  have : (s.with []).r.with ((beside' ++ after) ++ (s.with []).r.beside) = (s.with after).r.with (beside' ++ (s.with after).r.beside) := by simp [Setting.with, Roll.with]
  exact ⟨this ▸ turned.toUpright, turned.words⟩
theorem with_grows {after : List (Nat × Object)} (lists : ∀ place items, (place, .list items) ∈ s.r.beside → ∃ items', (place, .list items') ∈ after) : s.Grows (s.with after) :=
  ⟨⟨⟨s.r.counts, after, rfl⟩, lists, fun is => ⟨_, _, is⟩, fun _ is => is⟩, .same, rfl⟩
/-- A list of the state's own filled further. -/
theorem Setting.Good.refilled {place : Nat} {items : List Value} (items' : List Value) (h : s.Good beside globals objects) (among : (place, .list items) ∈ s.r.beside) : ∃ after, s.Grows (s.with after) ∧ (place, .list items') ∈ after ∧
    (s.with after).Good beside globals (objects.set place (.list items')) ∧ (s.with after).own beside = s.own beside := by
  obtain ⟨before, behind, split_⟩ := List.append_of_mem among
  have first : List.Perm (beside ++ s.r.beside) (((place, Object.list items) :: (beside ++ (before ++ behind))) ++ []) := by
    rw [split_, List.append_nil, ← List.append_assoc, ← List.append_assoc]; exact List.perm_middle
  have last : List.Perm (((place, Object.list items') :: (beside ++ (before ++ behind))) ++ (s.with []).r.beside) (beside ++ (before ++ (place, .list items') :: behind)) := by
    show List.Perm (_ ++ []) _
    rw [List.append_nil, ← List.append_assoc, ← List.append_assoc]; exact List.perm_middle.symm
  refine ⟨before ++ (place, .list items') :: behind, with_grows fun other others is => ?_, by simp, ((h.moved first).changed (.list items') (by nofun)).moved last, ?_⟩
  · rw [split_] at is
    simp only [List.mem_append, List.mem_cons] at is ⊢
    rcases is with is | is | is
    · exact ⟨others, .inl is⟩
    · cases is; exact ⟨items', .inr (.inl rfl)⟩
    · exact ⟨others, .inr (.inr is)⟩
  · funext address
    rw [Setting.own_is, Setting.own_is, Bool.eq_iff_iff, Roll.with_own, Roll.with_own]
    refine or_congr (exists_congr fun p => and_congr_right fun other => by rw [show (s.with _).r.places p = s.r.places p from Roll.with_places other _]) ?_
    show _ ∈ (beside ++ (before ++ (place, Object.list items') :: behind)).map (·.1) ↔ _
    rw [split_]; simp

/-! ### A checker begun -/

theorem checker_new {environment : Value} {list : Nat} {names : List Value} {state : State} (there : state.objects[list]? = some (.list names)) :
    Calls exported (key% "checker (Environment, list<text>) -> Checker") [environment, .object list] state (Right fun value after => ∃ more out, state.objects.length ≤ out ∧ (state.objects ++ more)[out]? = some (.list names) ∧
      after = { state with objects := state.objects ++ more ++ beginning environment (.object out) (state.objects ++ more).length } ∧ value = .object ((state.objects ++ more).length + 16)) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward text_list_copy _ (by exact there)
  rintro _ _ ⟨more, out, rfl, rfl, high, listed⟩
  refine (budget_is.calls _ _).mpr ?_
  straight []
  refine (memory_makes _ _ _).mpr ?_
  straight []
  refine (memory_makes _ _ _).mpr ?_
  straight []
  refine (checker_makes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ?_
  straight []
  exact ⟨more, out, high, listed, by simp only [beginning, List.append_assoc, List.cons_append, List.nil_append], by simp⟩
/-- A checker begun beside an environment: the list it supposes on stands beside, and the world is the same. -/
theorem checker_begun {list : Nat} {names : List String} {state : State} (fine : Fine G s beside state.globals state.objects) (there : state.objects[list]? = some (.list (names.map .text))) :
    Calls exported (key% "checker (Environment, list<text>) -> Checker") [.object s.r.record, .object list] state (Right fun value after => ∃ (n : Nat) (more : List Object), after = { state with objects := state.objects ++ more } ∧
      let next := s.with ((n, .list []) :: s.r.beside)
      s.Grows next ∧ Sees ((G).shown s beside state.objects) ((G).shown next beside after.objects) ∧ Fine G next beside after.globals after.objects ∧ (G).is next ((G).shown next beside after.objects) (.atom "Checker") value) := by
  obtain ⟨locals, globals, objects, world⟩ := state
  refine Calls.rightly (checker_new there) ?_
  rintro _ _ ⟨more, out, high, listed, rfl, rfl⟩
  dsimp only at high listed ⊢
  obtain ⟨n, long⟩ : ∃ n, n = (objects ++ more).length := ⟨_, rfl⟩
  rw [← long]
  obtain ⟨rest, begins⟩ : ∃ rest, beginning (.object s.r.record) (.object out) n = .list [] :: rest := ⟨_, rfl⟩
  have good : (s.with ((n, .list []) :: s.r.beside)).Good beside globals (objects ++ more ++ beginning (.object s.r.record) (.object out) n) := by
    rw [begins, show objects ++ more ++ Object.list [] :: rest = (objects ++ more ++ [.list []]) ++ rest by simp]
    have := ((Setting.Good.more more fine.good).opened (.list []) (by nofun)).more rest
    rw [← long] at this
    exact this.moved List.perm_middle.symm
  have grows : s.Grows (s.with ((n, .list []) :: s.r.beside)) := with_grows fun _ items is => ⟨items, .tail _ is⟩
  have owned (address : Nat) (own : (s.with ((n, .list []) :: s.r.beside)).own beside address = true) (other : address ≠ n) : s.own beside address = true := by
    rw [Setting.own_is, Roll.with_own] at own ⊢
    rcases own with ⟨p, apart, among⟩ | among
    · exact .inl ⟨p, apart, Roll.with_places apart _ ▸ among⟩
    · refine .inr ?_
      obtain ⟨one, one_in, rfl⟩ := List.mem_map.mp among
      refine List.mem_map_of_mem ?_
      rcases List.mem_append.mp one_in with is | is
      · exact List.mem_append_left _ is
      · rcases List.mem_cons.mp is with rfl | is
        · exact absurd rfl other
        · exact List.mem_append_right _ is
  have past (address : Nat) (own : (s.with ((n, .list []) :: s.r.beside)).own beside address = true) : address < objects.length ∨ address = n := by
    by_cases other : address = n
    · exact .inr other
    · exact .inl (Setting.Good.inside fine.good (owned address own other))
  have sees : Sees ((G).shown s beside objects) ((G).shown (s.with ((n, .list []) :: s.r.beside)) beside (objects ++ more ++ beginning (.object s.r.record) (.object out) n)) := by
    rw [List.append_assoc]
    refine hidden_sees (fun address own there => ?_) (Sees.more _)
    refine owned address own fun is => there ?_
    subst is; rw [long]; exact List.getElem?_eq_none (by simp)
  have shown {address : Nat} {object : Object} (at_ : (objects ++ more ++ beginning (.object s.r.record) (.object out) n)[address]? = some object) (new : objects.length ≤ address) (other : address ≠ n) :
      ((G).shown (s.with ((n, .list []) :: s.r.beside)) beside (objects ++ more ++ beginning (.object s.r.record) (.object out) n))[address]? = some object :=
    shown_at at_ (Bool.eq_false_iff.mpr fun own => (past address own).elim (fun low => by omega) other)
  have low : objects.length ≤ n := by rw [long]; simp
  have out_low : out < n := by rw [long]; exact (List.getElem?_eq_some_iff.mp listed).1
  refine ⟨n, more ++ beginning (.object s.r.record) (.object out) n, by rw [List.append_assoc], grows, sees, fine.later good grows sees, .atom ?_⟩
  refine .checker (list := n) (items := []) (names := names) (shown (by rw [List.getElem?_append_right (by omega), show n + 16 - (objects ++ more).length = 16 by omega]; rfl) (by omega) (by omega)) rfl rfl ⟨out, rfl, shown ((List.getElem?_append_left (by omega)).trans listed) high (by omega)⟩ rfl (.head _)
theorem checker_door : Door G (key% "checker (Environment, list<text>) -> Checker") [.atom "Environment", .list .text] (.plain (.atom "Checker")) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨n, _ | ⟨a, _ | _⟩⟩) runs
  obtain rfl := environment_of n
  obtain ⟨names, list, rfl, there⟩ := names_of a
  obtain ⟨n, more, rfl, grows, sees, fine, is⟩ := told (checker_begun (state := ⟨[], globals, objects, world⟩) fine (hide_sees there (by nofun))) runs
  exact ⟨_, grows, sees, fine, is⟩

/-! ### A variable supposed -/

/-- A supposition's record made, on the list it is added to. -/
abbrev supposed (objects : List Object) (list : Nat) (items : List Value) (binder : String) (type : Value) : List Object :=
  List.set (objects ++ [.record "Hypothesis" [("binder", .text binder), ("type", type)]]) list (.list (items ++ [.object objects.length]))
theorem hypothesis_new {list : Nat} {x : Value} {items : List Value} {fields : List (String × Value)} {address : Nat} {own : Nat → Bool} (binder : String) {state : State} (there : state.objects[address]? = some (.record "Checker" fields)) (is : fields.lookup "hypotheses" = some (.object list))
    (listed : state.objects[list]? = some (.list items)) (old : Old own state.objects) :
    Calls exported (key% "hypothesis (Checker, text, Term) -> Term") [.object address, .text binder, x] state (Right fun value after => ∃ more, after = { state with objects := supposed state.objects list items binder x ++ more } ∧ Varies (hide own after.objects) (items.length + 1) value) := by
  have low := (List.getElem?_eq_some_iff.mp listed).1
  have inside := (List.getElem?_eq_some_iff.mp there).1
  have apart : address ≠ list := fun same => by subst same; rw [listed] at there; cases there
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  have part := part_is there
  straight [part, is, ↓(binder_is _ _ _)]
  have added := fun locals => binder_list_add (.object state.objects.length) (State.mk locals state.globals (state.objects ++ [Object.record "Hypothesis" [("binder", .text binder), ("type", x)]]) state.world) (by rw [List.getElem?_append_left low]; exact listed)
  onward added _
  rintro _ _ rfl
  have there' : (supposed state.objects list items binder x)[address]? = some (.record "Checker" fields) := by
    rw [supposed, List.getElem?_set_ne (Ne.symm apart), List.getElem?_append_left inside]; exact there
  have part' := part_is there'
  have counts := fun locals post => binder_list_count (State.mk locals state.globals (supposed state.objects list items binder x) state.world) (List.getElem?_set_self (by simp; omega)) post
  straight [part', is, ↓counts, State.listed]
  have made := fun locals => Calls.among (places := own) (free_made (items.length + 1) ((State.mk locals state.globals (supposed state.objects list items binder x) state.world).hiding own)) (fun sees h => h.seen sees)
    (fun address own => by have := old address own; simp; omega)
  refine Calls.new (made _) fun value more is_ => ?_
  straight []
  exact is_
theorem entered_new {list : Nat} {x : Value} {items : List Value} {fields : List (String × Value)} {address : Nat} {own : Nat → Bool} (binder : String) {state : State} (there : state.objects[address]? = some (.record "Checker" fields)) (is : fields.lookup "hypotheses" = some (.object list))
    (listed : state.objects[list]? = some (.list items)) (old : Old own state.objects) :
    Calls exported (key% "entered (Checker, text, Term) -> Local") [.object address, .text binder, x] state (Right fun value after => ∃ more y, after = { state with objects := supposed state.objects list items binder x ++ more ++ [.record "Local" [("binder", .text binder), ("domain", x), ("variable", y)]] } ∧
      value = .object (supposed state.objects list items binder x ++ more).length ∧ Varies (hide own (supposed state.objects list items binder x ++ more)) (items.length + 1) y) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward hypothesis_new binder (state := State.mk _ _ _ _) (by exact there) is (by exact listed) old
  rintro y _ ⟨more, rfl, varies⟩
  straight [↓local_made]
  exact ⟨more, y, by simp, by simp, varies⟩
theorem entered_door : Door G (key% "entered (Checker, text, Term) -> Local") [.atom "Checker", .text, tTerm] (.plain (.atom "Local")) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨n, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩) runs
  rename_i c_ a_ x
  cases n with | atom n =>
  obtain ⟨address, list, fields, names, levels, items, rfl, there, environment, levels_at, named, hypotheses, among⟩ := n.checker_is
  obtain ⟨binder, rfl⟩ := text_of a
  obtain ⟨type, held⟩ := term_of b
  have good : s.Good beside globals objects := fine.good
  have there := hide_sees there (by nofun)
  have listed := (good.listing.2 _ (List.mem_append_right _ among)).1
  have low := (List.getElem?_eq_some_iff.mp listed).1
  obtain ⟨more, y, rfl, rfl, varies⟩ := told (entered_new (own := s.own beside) binder (state := ⟨[], globals, objects, world⟩) there hypotheses listed fun _ own => good.inside own) runs
  dsimp only at varies ⊢
  obtain ⟨after, grows, among', good', owned⟩ := (good.more [.record "Hypothesis" [("binder", .text binder), ("type", x)]]).refilled (items ++ [.object objects.length]) among
  have good2 := good'.more (more ++ [.record "Local" [("binder", .text binder), ("domain", x), ("variable", y)]])
  rw [← List.append_assoc] at good2
  have mine : s.own beside list = true := by rw [Setting.own_is, Roll.with_own]; exact .inr (List.mem_map.mpr ⟨_, List.mem_append_right _ among, rfl⟩)
  have still (others : List Object) (object : Object) : hide (s.own beside) (others.set list object) = hide (s.own beside) others := congrArg State.objects (State.hiding_set (state := State.mk [] [] others {}) (places := s.own beside) mine)
  have first : Sees (hide (s.own beside) objects) (hide (s.own beside) (supposed objects list items binder x ++ more)) := by
    refine Sees.then (two := hide (s.own beside) (supposed objects list items binder x)) ?_ (hidden_sees (fun _ own _ => own) (Sees.more _))
    rw [supposed, still]; exact hidden_sees (fun _ own _ => own) (Sees.more _)
  have second : Sees (hide (s.own beside) (supposed objects list items binder x ++ more)) (hide (s.own beside) (supposed objects list items binder x ++ more ++ [.record "Local" [("binder", .text binder), ("domain", x), ("variable", y)]])) := hidden_sees (fun _ own _ => own) (Sees.more _)
  have sees : Sees ((G).shown s beside objects) ((G).shown (s.with after) beside (supposed objects list items binder x ++ more ++ [.record "Local" [("binder", .text binder), ("domain", x), ("variable", y)]])) := by
    show Sees (hide (s.own beside) _) (hide ((s.with after).own beside) _)
    rw [owned]; exact first.then second
  refine ⟨_, grows, sees, fine.later good2 grows sees, .atom (.local_ (one := (items.length + 1, type)) ⟨_, binder, x, y, rfl, ?_, held.seen sees, ?_⟩)⟩
  · refine shown_at (List.getElem?_concat_length ..) ?_
    show (s.with after).own beside _ = false
    rw [owned]
    exact Bool.eq_false_iff.mpr fun own => by have := good.inside own; simp at this; omega
  · show Varies (hide ((s.with after).own beside) _) _ _
    rw [owned]; exact varies.seen second

/-! ### Looked up -/

theorem arguments_door : Door G (key% "arguments (Term) -> list<Term>") [tTerm] (.plain (.list tTerm)) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨a, _ | _⟩) runs
  obtain ⟨term, held⟩ := term_of a
  obtain ⟨items, ⟨more, address, rfl, rfl, high, there⟩, holding⟩ := told (arguments_is (seen := (G).shown s beside objects) term _ ⟨[], globals, objects, world⟩ hide_sees held) runs
  dsimp only at high there ⊢
  refine left_more more fine rfl rfl (.list (shown_at there (Bool.eq_false_iff.mpr fun own => ?_)) fun item among => ?_)
  · have := (G).low fine.good own; omega
  · obtain ⟨place, within, rfl⟩ := List.getElem_of_mem among
    obtain ⟨item, at_, held⟩ := holding.2 place _ (List.getElem?_eq_getElem (holding.1 ▸ within))
    rw [List.getElem?_eq_getElem within] at at_; cases at_
    exact .atom (.term (held.seen ((G).shown_more more)))
/-- Two shortcuts are one where their names are. -/
theorem shortcuts_same (one other : Shortcut) : Gives exported (key% "== (Shortcut, Shortcut) -> bool") [.case one.named [], .case other.named []] (.truth (one.named == other.named)) := by
  have inner : Gives exported (key% "equals (Shortcut, Shortcut) -> bool") [.case one.named [], .case other.named []] (.truth (one.named == other.named)) := by word_does [State.operate]; rfl
  word_does [↓inner.calls]
theorem bound_function_is {numbers list : Value} {roll : List (Nat × Object)} {seen : List Object} {world : World} (shortcut : Shortcut) (state : State) (shows : Shows roll seen state.objects) (reads : ∀ locals, (State.mk locals state.globals state.objects state.world).part "shortcuts" numbers = some list) (says : Bounds world roll seen list) :
    Calls exported (key% "bound_function (Numbers, Shortcut) -> Term?") [numbers, .case shortcut.named []] state (Right fun value after => after = state ∧ (value = .nothing ∨ ∃ term, Held seen term value)) := by
  obtain ⟨address, items, rfl, there, each⟩ := says
  have sees : Sees seen state.objects := shows.sees
  have here := there _ shows
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [reads]
  onward bound_found (fun place => ∃ bound function statements, ∃ other : Shortcut, items[place]? = some (.object bound) ∧ seen[bound]? = some (.record "BoundFunction" [("function", function), ("kind", .case other.named []), ("statements", statements)]) ∧ other.named = shortcut.named) (State.mk _ _ _ _) (by exact here) (by
    intro done item locals item_at
    obtain ⟨bound, function, statements, id, other, rfl, record, named, some_id, kept_, -⟩ := each item (List.mem_of_getElem? item_at)
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is (sees record (by nofun)), List.lookup, ↓(shortcuts_same _ _).calls]
    constructor
    · intro same; exact ⟨bound, item_at, function, statements, other, record, same⟩
    · rintro ⟨bound', at', function', statements', other', record', same'⟩
      cases item_at.symm.trans at'
      have := record.symm.trans record'
      simp only [Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, Value.case.injEq] at this
      rw [this.2.2.1.2.1]; exact same')
  rintro value _ ⟨rfl, rfl | ⟨place, item_at, bound, function, statements, other, at', record, -⟩⟩
  · straight [↓bound_absent.calls]
  · cases item_at.symm.trans at'
    straight [↓(bound_there _).calls, part_is (sees record (by nofun)), List.lookup]
    obtain ⟨_, _, _, id, _, is, record', named, -⟩ := each _ (List.mem_of_getElem? item_at)
    cases is
    have both := record.symm.trans record'
    simp only [Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq] at both
    obtain rfl := both.2.1.2
    obtain ⟨levels, held⟩ := Named.is.mp named
    exact .inr ⟨_, held⟩
theorem bound_function_door : Door G (key% "bound_function (Numbers, Shortcut) -> Term?") [.atom "Numbers", .atom "Shortcut"] (.plain (.optional tTerm)) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨a, _ | ⟨b, _ | _⟩⟩) runs
  cases a with | atom a =>
  obtain ⟨_, _, _, rfl, is⟩ := a.numbers_is
  obtain ⟨counting, says⟩ := fine.good.numbers is
  cases b with | atom b =>
  obtain ⟨shortcut, rfl⟩ := b.shortcut_is
  obtain ⟨address, fields, shortcuts, _, _, same, there, -, -, -, -, -, shortcuts_at, bounds, -⟩ := says
  cases same
  have shows : Shows s.r.counts ((G).shown s beside objects) objects := ⟨hide_sees, fun one among => (((good_upright (world := {}) fine.good).enrolled.facts .counts).2 one among).1⟩
  obtain ⟨rfl, is⟩ := told (bound_function_is shortcut ⟨[], globals, objects, world⟩ shows (fun locals => (part_is (there _ shows) _ _ rfl).trans shortcuts_at) bounds) runs
  refine left_same fine rfl rfl ?_
  rcases is with rfl | ⟨term, held⟩
  · exact .missing
  · exact .present (.atom (.term held))
end
rests_on checker_door
rests_on entered_door
rests_on bound_function_door
end Language.Kernel
