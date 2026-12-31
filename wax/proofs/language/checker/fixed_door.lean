/- Fixing a shortcut keeps the environment licensed: its equations are declared, each a law with its proof, and only then is each
   function bound to its shortcut. -/
import deep_doors
import equations_bound
import equation_names
import environment_doors
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- One setting went on to another, what was shown is still so. -/
structure Onward {L : Lexicon} (G : Ground L Setting) (s s' : Setting) (beside : List (Nat × Object)) (objects : List Object) (now : State) : Prop where
  grows : G.grows s s'
  within : s.world.Within s'.world
  sees : Sees (G.shown s beside objects) (G.shown s' beside now.objects)
  fine : Fine G s' beside now.globals now.objects

section
variable {signed : String → Signature → Prop} {kept_ : List (String × Ty)} {given_signed : signed given_key ⟨[], [.text, tTerm], .plain .truth⟩} {apart : ∀ key of, (key, of) ∈ kept_ → ∀ other ∈ ground_keys, other ≠ key}
local notation "G" => ground signed kept_ given_signed apart
variable {s s' : Setting} {beside : List (Nat × Object)} {globals : List (String × Value)} {objects : List Object} {world : Host.World}

theorem shown_whole : (G).shown s beside objects = (s.whole beside).seen objects := Setting.seen_is
theorem Onward.first {now : State} (fine : Fine G s beside now.globals now.objects) : Onward G s s beside now.objects now := ⟨.same, .here, fun there _ => there, fine⟩
theorem Onward.then {s'' : Setting} {now after : State} (one : Onward G s s' beside objects now) (two : Onward G s' s'' beside now.objects after) : Onward G s s'' beside objects after :=
  ⟨Setting.Grows.then one.grows two.grows, one.within.then two.within, Sees.then one.sees two.sees, two.fine⟩
theorem Onward.more {now after : State} (one : Onward G s s' beside objects now) (more : List Object) (globals : after.globals = now.globals) (is : after.objects = now.objects ++ more) : Onward G s s' beside objects after := by
  refine ⟨one.grows, one.within, ?_, ?_⟩
  · rw [is]; exact Sees.then one.sees ((G).shown_more more)
  · rw [is, globals]; exact one.fine.later ((G).more more one.fine.good) .same ((G).shown_more more)
theorem Onward.on {now : State} (one : Onward G s s' beside objects now) (locals : List (String × Value)) : Onward G s s' beside objects { now with locals } := ⟨one.grows, one.within, one.sees, one.fine⟩
theorem Onward.left {now : State} (one : Onward G s s' beside objects now) {of : Ty} {value : Value} (is : (G).is s' ((G).shown s' beside now.objects) of value) : Left G s beside objects now (.plain of) value :=
  ⟨s', one.grows, one.sees, one.fine, is⟩
theorem Onward.of_left {now : State} {of : Ty} {value : Value} (left : Left G s beside objects now (.plain of) value) : ∃ s', Onward G s s' beside objects now ∧ (G).is s' ((G).shown s' beside now.objects) of value :=
  let ⟨s', grows, sees, fine, is⟩ := left; ⟨s', ⟨grows, grows.became.within, sees, fine⟩, is⟩

/-- A law put to the environment is a statement of the world it goes on in. -/
theorem law_declared (depth : Nat) {statement proof : Term} {name : String} {d l : Nat} {type value : Value} {now : State} (fine : Fine G s beside now.globals now.objects)
    (there : ((G).shown s beside now.objects)[d]? = some (.record "Declaration" [("name", .text name), ("levels", .object l), ("type", type), ("kind", .case (case% "Theorem") [value])]))
    (bare : ((G).shown s beside now.objects)[l]? = some (.list [])) (held : Held ((G).shown s beside now.objects) statement type) (proven : Held ((G).shown s beside now.objects) proof value) :
    Calls (checking depth) (key% "declared (Environment, Declaration, bool) -> int") [.object s.r.record, .object d, .truth false] now (Right fun _ after => ∃ s', Onward G s s' beside now.objects after ∧ s'.world.States statement) := by
  rw [shown_whole] at there bare held proven
  have good := good_upright (world := now.world) fine.good
  have offers : Offers ((s.whole beside).seen now.objects) ⟨[], statement, .value proof⟩ true (some proof) (.object d) := ⟨d, name, _, _, _, rfl, there, ⟨l, rfl, bare⟩, held, .law proven⟩
  refine Calls.rightly (declared_comes (r := s.tells beside) good.settled depth false now good.enrolled ⟨good.equipped.rows, good.equipped.constants⟩ offers fun name _ => good.enrolled.unmet name) ?_
  rintro _ after ⟨id, rfl, let_in⟩
  have goes := let_in.rooted
  have became := let_in.became offers
  obtain ⟨free, licensed, settled, -⟩ := let_in
  have upright := good.after settled (good.counted.with free) (state := ⟨[], now.globals, now.objects, now.world⟩) ⟨goes.globals, goes.output, goes.sees, goes.enrolled⟩
  obtain ⟨grows, sees, fine⟩ := onward_good (state := ⟨[], now.globals, now.objects, now.world⟩) (after := after) fine became rfl upright ⟨goes.globals, goes.output, goes.sees, goes.enrolled⟩
  exact ⟨_, ⟨grows, (World.with_within (declared := ⟨[], statement, .value proof⟩) free : s.world.Within (s.world.with id ⟨[], statement, .value proof⟩)), sees, fine⟩, id, ⟨[], statement, .value proof⟩, by show (if id = id then _ else _) = _; simp, rfl, rfl⟩
rests_on law_declared

/-- A function bound to its shortcut leaves all good, in the world that computes it at once. -/
theorem bound_fine {address list bound : Nat} {held : List (String × Value)} {items : List Value} {id : Int} {kind : Shortcut} {function statements : Value} {terms : List Term} (fine : Fine G s beside globals objects)
    (is : s.r.counts = [(address, .record "Numbers" held), (list, .list items)]) (record : ((G).shown s beside objects)[bound]? = some (.record "BoundFunction" [("function", function), ("kind", .case kind.named []), ("statements", statements)]))
    (named : Named ((G).shown s beside objects) id function) (own : id ≠ 0) (written : AllHeld ((G).shown s beside objects) terms statements) (binds : s.world.Binds id kind) :
    ∃ s', Onward G s s' beside objects ⟨[], globals, (objects.set list (.list (items ++ [.object bound]))).set address (.record "Numbers" (replaced "shortcuts" (.object list) held)), world⟩ := by
  rw [shown_whole] at record named written
  obtain ⟨⟨settled, counted, enrolled, ⟨rows, constants⟩, kept⟩, words⟩ := fine.good
  obtain ⟨seen, enrolled'⟩ := Enrolled.bound (r := s.tells beside) enrolled is record named own written
  let s' : Setting := ⟨s.world.binding id kind, s.r.counting address list (replaced "shortcuts" (.object list) held) (items ++ [.object bound]), s.all, s.waits⟩
  have became : s.world.Became s.all s.waits s'.world s'.all s'.waits := .binds .same words own binds
  have grows : s.Grows s' := ⟨⟨⟨_, _, rfl⟩, fun _ items is => ⟨items, is⟩, fun at_ => by rw [is] at at_; cases at_; exact ⟨_, _, rfl⟩, fun _ is => is⟩, became, rfl⟩
  have sees : Sees ((G).shown s beside objects) ((G).shown s' beside ((objects.set list (.list (items ++ [.object bound]))).set address (.record "Numbers" (replaced "shortcuts" (.object list) held)))) := by
    rw [shown_whole, shown_whole]
    exact fun there shows => (congrArg (·[_]?) seen).trans there
  refine ⟨s', grows, World.binding_within id kind, sees, fine.later (world' := s') ?_ grows sees⟩
  exact ⟨⟨settled.binding id kind, fun other block is family among own => (counted other block is family among own).wider (World.binding_within id kind), enrolled'.known fun _ is => ⟨is.exact_, is.told, is.names, is.waits⟩, ⟨let ⟨rows', is, held⟩ := rows; ⟨rows', is, Eq.mpr (congrArg (TextRows · rows') seen) held⟩, Eq.mpr (congrArg (Constants · globals) seen) constants⟩, Eq.mpr (congrArg (ListsKept · globals) seen) kept⟩, fun other is => (words other is).within (World.binding_within id kind)⟩
rests_on bound_fine

/-- Making the record of a bound function. -/
theorem bound_function_makes (function kind statements : Value) (state : State) (post : Post) : Calls exported (key% "BoundFunction (Term, Shortcut, list<Term>) -> BoundFunction") [function, kind, statements] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "BoundFunction" [("function", function), ("kind", kind), ("statements", statements)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
macro "fixed% " name:str place:(num)? : term => match place with
  | some place => `(variable% $name $place ∈ "shortcut_fixed (Building, Shortcut, text, list<text>) -> ø")
  | none => `(variable% $name ∈ "shortcut_fixed (Building, Shortcut, text, list<text>) -> ø")
list_extended bound_list "BoundFunction"
list_reads shortcut_list "Shortcut"
abbrev tBuilding : Ty := .record "Building" [("e", .atom "Environment"), ("c", .atom "Checker")]
/-- What the environment holds of the counts. -/
theorem numbers_at (fine : Fine G s beside globals objects) : ∃ fields, objects[s.r.record]? = some (.record "Environment" fields) ∧ (fields.lookup "numbers" = some .nothing ∨ ∃ address held list items, fields.lookup "numbers" = some (.object address) ∧
    s.r.counts = [(address, .record "Numbers" held), (list, .list items)] ∧ held.lookup "shortcuts" = some (.object list) ∧ objects[address]? = some (.record "Numbers" held) ∧ objects[list]? = some (.list items) ∧ address ≠ list) := by
  obtain ⟨fields, there, says⟩ := fine.good.enrolled.facts .record
  refine ⟨fields, there, says.rolled.imp (·.1) ?_⟩
  rintro ⟨address, held, list, items, is, counts, at_⟩
  obtain ⟨distinct, stands⟩ := fine.good.enrolled.facts .counts
  have counts' : (s.whole beside).counts = _ := counts
  rw [show (s.r.with (beside ++ s.r.beside)).counts = _ from counts] at distinct stands
  exact ⟨address, held, list, items, is, counts, at_, (stands _ (.head _)).1, (stands _ (.tail _ (.head _))).1, by simpa using distinct⟩
/-- Fixing a shortcut: a statement and its proof for each equation, then the functions bound. -/
theorem shortcut_fixed_door (fixing_signed : signed (key% "fixing_proof (Building, text, Term) -> Term") ⟨[], [tBuilding, .text, tTerm], .plain tTerm⟩) :
    Door G (key% "shortcut_fixed (Building, Shortcut, text, list<text>) -> ø") [tBuilding, .atom "FixedShortcut", .text, .list .text] (.plain .any) := by
  refine door_deep (by known) (by rfl) fun depth shorter s beside globals objects world _ fine each => ?_
  obtain _ | ⟨b_is, _ | ⟨kind_is, _ | ⟨function_is, _ | ⟨beside_is, _ | _⟩⟩⟩⟩ := each
  have building := b_is
  obtain ⟨b, _, rfl, b_there, _ | ⟨e_is, _ | ⟨c_is, _ | _⟩⟩⟩ := parts_of (by decide) b_is
  obtain rfl := environment_of e_is
  obtain ⟨kind, own, rfl⟩ := show ∃ kind : Shortcut, kind ≠ .remainder ∧ _ = Value.case kind.named [] by cases kind_is with | atom is => exact is.fixed_is
  obtain ⟨name, rfl⟩ := text_of function_is
  obtain ⟨names, others, rfl, others_there⟩ := names_of beside_is
  have raw {s : Setting} {objects : List Object} {address : Nat} {object : Object} (is : ((G).shown s beside objects)[address]? = some object) (shows : object ≠ Object.hidden) : objects[address]? = some object := by rw [shown_whole] at is; exact hide_sees is shows
  have good := good_upright (world := world) fine.good
  have low {s : Setting} {globals objects} (fine : Fine G s beside globals objects) : Old (s.whole beside).own objects := fun address is => let ⟨p, among⟩ := Roll.own_is.mp is; fine.good.enrolled.inside p _ among
  have b_raw := raw b_there nofun
  have placed {s : Setting} {globals objects} (fine : Fine G s beside globals objects) (one : Object) : ((G).shown s beside (objects ++ [one]))[objects.length]? = some one := by
    rw [shown_whole]
    exact shown_at List.getElem?_concat_length (by cases is : (s.whole beside).own objects.length with | false => rfl | true => exact absurd (low fine _ is) (Nat.lt_irrefl _))
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth' same => ?_
  obtain rfl : depth = depth' := by omega
  generalize ends : Ending _ _ = post
  have easy : post.easy := ends ▸ Ending.easy _ _
  straight []
  -- the functions
  onward (text_list_joined (State.mk _ _ _ _) (a := objects.length) (items := [.text name]) (by simp) (by exact kept _ (raw others_there nofun)))
  rintro _ _ ⟨more1, list1, rfl, rfl, -, there1⟩
  straight []
  onward (names_meant depth (r := s.tells beside) (names := name :: names) (State.mk _ _ _ _) (by exact ((good.enrolled).beside _).beside _) (by exact there1) (by exact kept _ (kept _ b_raw)) (by rfl))
  rintro functions _ ⟨more2, rfl, ids, ids_long, functions_held⟩
  obtain ⟨f, others_ids, rfl⟩ : ∃ f others, ids = f :: others := by cases ids with | nil => simp at ids_long | cons f others => exact ⟨f, others, rfl⟩
  have one : Onward G s s beside objects (State.mk [] globals (objects ++ [.list [.text name]] ++ more1 ++ more2) world) := (Onward.first (now := State.mk [] globals objects world) fine).more ([.list [.text name]] ++ more1 ++ more2) rfl (by simp)
  have b1 := kept more2 (kept more1 (kept [.list [.text name]] b_raw))
  have functions_held : AllHeld ((G).shown s beside (objects ++ [.list [.text name]] ++ more1 ++ more2)) ((f :: others_ids).map (Term.constant · [])) functions := by rw [shown_whole]; exact functions_held
  generalize objects ++ [.list [.text name]] ++ more1 ++ more2 = objects1 at one functions_held b1 ⊢
  -- the statements
  have good1 := good_upright (world := world) one.fine.good
  straight [part_is b1, List.lookup]
  onward (shortcut_statements_told (world := s.world) (r := s.tells beside) (s := State.mk _ _ _ _) (by exact good1.enrolled) (by exact good1.equipped.constants) own (rest := (((f :: others_ids).map (Term.constant · []))[1]?).getD (.constant 0 [])) (by rw [shown_whole] at functions_held; exact functions_held) rfl (fun _ other is => by rw [is]; rfl))
  rintro statements _ ⟨more3, rfl, x, known, second, of, statements_held⟩
  generalize terms_is : x.fixing known _ _ kind = terms at statements_held
  have statements_held : AllHeld ((G).shown s beside (objects1 ++ more3)) terms statements := by rw [shown_whole]; exact statements_held
  obtain ⟨list3, items3, rfl, there3, long3, -⟩ := id statements_held
  straight []
  refine (term_list_count _ (by exact raw there3 nofun) _).mpr ?_
  straight [long3]
  refine (range_makes _ _ _ _).mpr ?_
  straight []
  onward places_counted terms.length (objects1.length + more3.length) (State.mk _ _ _ _) (by unfold Ranges; rw [← List.length_append]; exact List.getElem?_concat_length)
  rintro _ _ ⟨more4, list4, rfl, rfl, there4⟩
  straight []
  have base := one.more (after := State.mk [] globals (objects1 ++ more3 ++ [Object.record "Range" [("from", .int 1), ("last", .int terms.length)]] ++ more4) world) (more3 ++ [Object.record "Range" [("from", .int 1), ("last", .int terms.length)]] ++ more4) rfl (by simp)
  onward (equation_names name (count := terms.length) (State.mk _ _ _ _) (own := (s.whole beside).own) (by exact low base.fine) (by exact there4)).followed
  rintro _ _ ⟨more5, texts, rfl, texts_long, list5, rfl, there5⟩
  have base := base.more (after := State.mk [] globals (objects1 ++ more3 ++ [Object.record "Range" [("from", .int 1), ("last", .int terms.length)]] ++ more4 ++ more5) world) more5 rfl rfl
  have on : ∀ {address : Nat} {object : Object}, ((G).shown s beside (objects1 ++ more3))[address]? = some object → object ≠ Object.hidden → ((G).shown s beside (objects1 ++ more3 ++ [Object.record "Range" [("from", .int 1), ("last", .int terms.length)]] ++ more4 ++ more5))[address]? = some object := fun there shows => by
    simpa using (G).shown_more ([Object.record "Range" [("from", .int 1), ("last", .int terms.length)]] ++ more4 ++ more5) there shows
  have statements_held := statements_held.seen on
  have there3 := on there3 nofun
  have functions_held := (functions_held.seen ((G).shown_more more3)).seen on
  have there5 : ((G).shown s beside (objects1 ++ more3 ++ [Object.record "Range" [("from", .int 1), ("last", .int terms.length)]] ++ more4 ++ more5))[list5]? = some (.list (texts.map .text)) := by rw [shown_whole]; exact there5
  generalize objects1 ++ more3 ++ [Object.record "Range" [("from", .int 1), ("last", .int terms.length)]] ++ more4 ++ more5 = objects2 at base statements_held functions_held there3 there5 ⊢
  have b_then := base.sees b_there nofun
  clear on one b1 good1
  straight []
  refine (term_list_count _ (by exact raw there3 nofun) _).mpr ?_
  straight [long3, ↓(added _ _).calls, ↓(subtracted _ _).calls]
  refine Meets.times (fun done now => now.read (fixed% "b") = some (.object b) ∧ now.read (fixed% "kind") = some (.case kind.named []) ∧ now.read (fixed% "functions") = some functions ∧ now.read (fixed% "statements") = some (.object list3) ∧ now.read (fixed% "names") = some (.object list5) ∧
    now.read (fixed% "first·" 1) = some (.int 1) ∧ ∃ s', Onward G s s' beside objects2 now ∧ ∀ (place : Nat) statement, place < done → terms[place]? = some statement → s'.world.States statement) terms.length rfl ?_ ⟨by reads, by reads, by reads, by reads, by reads, by reads, s, ⟨.same, .here, fun there _ => there, base.fine⟩, fun _ _ none_ => absurd none_ (Nat.not_lt_zero _)⟩ ?_
  · rintro done ⟨locals, globals', objects', world'⟩ within ⟨b_at, kind_at, functions_at, statements_at, names_at, first_at, s', two, all⟩
    try simp only at b_at kind_at functions_at statements_at names_at first_at two ⊢
    have b_at : ∀ globals objects world, (State.mk locals globals objects world).read (fixed% "b") = _ := fun _ _ _ => b_at
    have kind_at : ∀ globals objects world, (State.mk locals globals objects world).read (fixed% "kind") = _ := fun _ _ _ => kind_at
    have functions_at : ∀ globals objects world, (State.mk locals globals objects world).read (fixed% "functions") = _ := fun _ _ _ => functions_at
    have statements_at : ∀ globals objects world, (State.mk locals globals objects world).read (fixed% "statements") = _ := fun _ _ _ => statements_at
    have names_at : ∀ globals objects world, (State.mk locals globals objects world).read (fixed% "names") = _ := fun _ _ _ => names_at
    have first_at : ∀ globals objects world, (State.mk locals globals objects world).read (fixed% "first·" 1) = _ := fun _ _ _ => first_at
    have b_now := raw (two.sees b_then nofun) nofun
    have names_now := raw (two.sees there5 nofun) nofun
    have statements_now := raw (two.sees there3 nofun) nofun
    generalize ends' : Post.onValue _ _ = post'
    turning [first_at, b_at, part_is b_now, List.lookup, names_at, statements_at, ↓(added _ _).calls, ↓(subtracted _ _).calls]
    subst ends'
    have text_at : ∀ (state : State) (at_ : Int), at_ = done + 1 → state.objects[list5]? = some (.list (texts.map .text)) → Calls exported (key% "# (list<text>, int) -> text") [.object list5, .int at_] state (Right fun value after => after = state ∧ ∃ law, value = .text law) := fun state at_ same there => by
      refine Calls.rightly (text_list_item at_ state there) ?_
      rintro item _ ⟨rfl, -, is⟩
      obtain ⟨law, -, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans (is (by omega)))
      exact ⟨rfl, law, rfl⟩
    onward text_at _ (1 + (done + 1) - 1) (by omega) (by exact names_now)
    rintro _ _ ⟨rfl, law, rfl⟩
    turning [first_at, b_at, part_is b_now, List.lookup, names_at, statements_at, read_made, write_made, ↓(added _ _).calls, ↓(subtracted _ _).calls]
    have three := two.more (after := State.mk [] globals' (objects' ++ [.list []]) world') [.list []] rfl rfl
    have statements_three := statements_held.seen three.sees
    onward statements_three.item (1 + (done + 1) - 1) (by omega) _ (fun there shows => by exact raw there shows)
    rintro value _ ⟨rfl, statement, statement_at, value_held⟩
    turning [first_at, b_at, part_is b_now, List.lookup, names_at, statements_at, read_made, write_made, ↓(added _ _).calls, ↓(subtracted _ _).calls]
    onward text_at _ (1 + (done + 1) - 1) (by omega) (by exact kept _ names_now)
    rintro _ _ ⟨rfl, law', rfl⟩
    turning [first_at, b_at, part_is b_now, List.lookup, names_at, statements_at, read_made, write_made, ↓(added _ _).calls, ↓(subtracted _ _).calls]
    onward statements_three.item (1 + (done + 1) - 1) (by omega) _ (fun there shows => by exact raw there shows)
    rintro value' _ ⟨rfl, statement', statement_at', value_held'⟩
    turning [read_made, write_made]
    onward keeps_call (function := function% "fixing_proof (Building, text, Term) -> Term") (by known) (by rfl) (fun less low => (shorter less (by omega)).2) fixing_signed (by rfl) (by exact three.fine) (.cons (by exact (G).is_later building three.grows (Sees.then base.sees three.sees)) (.cons (.text _) (.cons (.atom (.term value_held')) .nil)))
    rintro proof_value ⟨_, globals2, objects3, world3⟩ ⟨rfl, left⟩
    obtain ⟨s'', four, proven⟩ := Onward.of_left left
    obtain ⟨proof, proof_held⟩ := term_of proven
    turning [read_made, write_made]
    refine (declaration_makes _ _ _ _ _ _).mpr ?_
    turning [read_made, write_made]
    have five := (Onward.first four.fine).more (after := State.mk [] globals2 (objects3 ++ [Object.record "Declaration" [("name", .text law), ("levels", .object objects'.length), ("type", value), ("kind", .case (case% "Theorem") [proof_value])]]) world3) [_] rfl rfl
    have record_is : s''.r.record = s.r.record := by obtain ⟨_, _, one⟩ := two.grows.roll; obtain ⟨_, _, other⟩ := four.grows.roll; rw [other, one]
    have declares := fun locals => (law_declared (given_signed := given_signed) (apart := apart) (statement := statement) (proof := proof) (now := State.mk locals globals2 (objects3 ++ [Object.record "Declaration" [("name", .text law), ("levels", .object objects'.length), ("type", value), ("kind", .case (case% "Theorem") [proof_value])]]) world3) depth five.fine
      (placed four.fine _) (five.sees (four.sees (placed two.fine _) nofun) nofun) ((value_held.seen four.sees).seen five.sees) (proof_held.seen five.sees)).keeps
    rw [record_is] at declares
    onward declares _
    rintro _ ⟨_, globals4, objects4, world4⟩ ⟨⟨s3, six, states⟩, rfl⟩
    turning [read_made, write_made]
    have seven := ((three.then four).then five).then six
    refine ⟨⟨b_at _ _ _, kind_at _ _ _, functions_at _ _ _, statements_at _ _ _, names_at _ _ _, first_at _ _ _, s3, ⟨seven.grows, seven.within, seven.sees, seven.fine⟩, fun place one low at_ => ?_⟩, by rw [ite_eq_right (by decide), ite_eq_right (by decide)]; rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp low with low | rfl
    · exact (all place one low at_).within (four.within.then six.within)
    · rw [show ((1 : Int) + (place + 1) - 1 - 1).toNat = place by omega] at statement_at
      cases statement_at.symm.trans at_; exact states
  · rintro ⟨locals, globals', objects', world'⟩ ⟨b_at, kind_at, functions_at, statements_at, names_at, first_at, s', two, all⟩
    try simp only at b_at kind_at functions_at statements_at names_at first_at two ⊢
    have b_at : ∀ globals objects world, (State.mk locals globals objects world).read (fixed% "b") = _ := fun _ _ _ => b_at
    have kind_at : ∀ globals objects world, (State.mk locals globals objects world).read (fixed% "kind") = _ := fun _ _ _ => kind_at
    have functions_at : ∀ globals objects world, (State.mk locals globals objects world).read (fixed% "functions") = _ := fun _ _ _ => functions_at
    have statements_at : ∀ globals objects world, (State.mk locals globals objects world).read (fixed% "statements") = _ := fun _ _ _ => statements_at
    have names_at : ∀ globals objects world, (State.mk locals globals objects world).read (fixed% "names") = _ := fun _ _ _ => names_at
    have first_at : ∀ globals objects world, (State.mk locals globals objects world).read (fixed% "first·" 1) = _ := fun _ _ _ => first_at
    have named_rest : ∃ id, (((f :: others_ids).map (Term.constant · []))[1]?).getD (.constant 0 []) = .constant id [] := by
      cases others_ids with
      | nil => exact ⟨0, rfl⟩
      | cons other _ => exact ⟨other, rfl⟩
    have binds := bound_licensed (good_upright (world := world') two.fine.good).settled (of.within two.within) own (ids := f :: others_ids) (f := f) rfl second (fun statement among => by
      rw [terms_is] at among
      obtain ⟨place, at_⟩ := List.getElem?_of_mem among
      exact all place statement (List.getElem?_eq_some_iff.mp at_).1 at_) named_rest
    clear all
    turning [kind_at]
    onward bound_kinds_is kind _
    rintro _ _ ⟨rfl, rfl⟩
    turning [read_made, write_made]
    have three := two.more (after := State.mk [] globals' (objects' ++ [.list (kind.bound.map fun one => .case one.named [])]) world') [_] rfl rfl
    have kinds_there := placed two.fine (.list (kind.bound.map fun one => .case one.named []))
    generalize objects'.length = kinds at kinds_there ⊢
    generalize objects' ++ [.list (kind.bound.map fun one => .case one.named [])] = objects3 at three kinds_there ⊢
    refine (shortcut_list_count _ (by exact raw kinds_there nofun) _).mpr ?_
    turning [read_made, write_made, ↓(added _ _).calls, ↓(subtracted _ _).calls]
    have b_first := three.sees b_then nofun
    have functions_first := functions_held.seen three.sees
    have statements_first := (terms_is ▸ statements_held).seen three.sees
    refine Meets.times (fun done now => now.read (fixed% "b") = some (.object b) ∧ now.read (fixed% "functions") = some functions ∧ now.read (fixed% "statements") = some (.object list3) ∧ now.read (fixed% "kinds") = some (.object kinds) ∧
      now.read (fixed% "first·" 2) = some (.int 1) ∧ ∃ s'', Onward G s' s'' beside objects3 now ∧ ((G).shown s'' beside now.objects)[kinds]? = some (.list (kind.bound.map fun one => .case one.named []))) kind.bound.length rfl ?_ ⟨(by reads : State.read _ _ = (State.mk locals globals' objects3 world').read _).trans (b_at _ _ _), (by reads : State.read _ _ = (State.mk locals globals' objects3 world').read _).trans (functions_at _ _ _), (by reads : State.read _ _ = (State.mk locals globals' objects3 world').read _).trans (statements_at _ _ _), by reads, by reads, s', ⟨.same, .here, fun there _ => there, three.fine⟩, kinds_there⟩ ?_
    · rintro done ⟨locals, globals', objects', world'⟩ within ⟨b_at, functions_at, statements_at, kinds_at, first_at, s'', two, kinds_there⟩
      try simp only at b_at functions_at statements_at kinds_at first_at two kinds_there ⊢
      have b_at : ∀ globals objects world, (State.mk locals globals objects world).read (fixed% "b") = _ := fun _ _ _ => b_at
      have functions_at : ∀ globals objects world, (State.mk locals globals objects world).read (fixed% "functions") = _ := fun _ _ _ => functions_at
      have statements_at : ∀ globals objects world, (State.mk locals globals objects world).read (fixed% "statements") = _ := fun _ _ _ => statements_at
      have kinds_at : ∀ globals objects world, (State.mk locals globals objects world).read (fixed% "kinds") = _ := fun _ _ _ => kinds_at
      have first_at : ∀ globals objects world, (State.mk locals globals objects world).read (fixed% "first·" 2) = _ := fun _ _ _ => first_at
      have b_now := raw (two.sees b_first nofun) nofun
      have record_is : s''.r.record = s.r.record := by obtain ⟨_, _, one⟩ := three.grows.roll; obtain ⟨_, _, other⟩ := two.grows.roll; rw [other, one]
      obtain ⟨fields, record_there, numbers⟩ := numbers_at two.fine
      rw [record_is] at record_there
      generalize ends' : Post.onValue _ _ = post'
      turning [first_at, b_at, part_is b_now, List.lookup, part_is record_there, ↓(added _ _).calls, ↓(subtracted _ _).calls]
      subst ends'
      rcases numbers with none_ | ⟨address, held, list, items, numbers_is, counts, shortcuts_is, held_there, list_there, distinct⟩
      · turning [none_]
        onward counts_forced (.inl rfl) _
        rintro _ _ ⟨rfl, rfl, _, no⟩
        cases no
      turning [numbers_is]
      onward counts_forced (.inr ⟨_, rfl⟩) _
      rintro _ _ ⟨rfl, rfl, -⟩
      turning [b_at, part_is b_now, List.lookup, part_is record_there, numbers_is, ↓(counts_in_place _).calls, read_made, write_made]
      onward counts_forced (.inr ⟨_, rfl⟩) _
      rintro _ _ ⟨rfl, rfl, -⟩
      turning [functions_at, part_is held_there, shortcuts_is, ↓(counts_in_place _).calls, read_made, write_made, first_at, ↓(added _ _).calls, ↓(subtracted _ _).calls]
      onward (functions_first.seen two.sees).item (1 + (done + 1) - 1) (by omega) _ (fun there shows => by exact raw there shows)
      rintro function _ ⟨rfl, term, term_at, function_held⟩
      turning [kinds_at, first_at, read_made, write_made, ↓(added _ _).calls, ↓(subtracted _ _).calls]
      onward shortcut_list_item (1 + (done + 1) - 1) _ (by exact raw kinds_there nofun)
      rintro kind' _ ⟨rfl, -, kind_at⟩
      have kind_at := kind_at (by omega)
      rw [show ((1 : Int) + (done + 1) - 1 - 1).toNat = done by omega] at kind_at term_at
      obtain ⟨one, one_at, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans kind_at)
      obtain ⟨id, id_at, id_own, binds_one⟩ := binds done one one_at
      obtain rfl : Term.constant id [] = term := by rw [List.getElem?_map, id_at] at term_at; exact Option.some.inj term_at
      turning [statements_at, read_made, write_made]
      refine (bound_function_makes _ _ _ _ _).mpr ?_
      turning [read_made, write_made]
      have record_in := placed two.fine (.record "BoundFunction" [("function", function), ("kind", .case one.named []), ("statements", .object list3)])
      have five := two.more (after := State.mk [] globals' (objects' ++ [.record "BoundFunction" [("function", function), ("kind", .case one.named []), ("statements", .object list3)]] ++ [.list [.object objects'.length]]) world') _ rfl (by rw [List.append_assoc])
      have list_low : list < objects'.length := (List.getElem?_eq_some_iff.mp list_there).1
      have held_five := kept [.list [.object objects'.length]] (kept [.record "BoundFunction" [("function", function), ("kind", .case one.named []), ("statements", .object list3)]] held_there)
      onward bound_list_extended _ (a := list) (b := objects'.length + 1) (others := [.object objects'.length]) (by omega) (by exact kept _ (kept _ list_there)) (by simp)
      rintro _ _ ⟨rfl, rfl⟩
      obtain ⟨s3, six⟩ := bound_fine (given_signed := given_signed) (apart := apart) (world := world') (bound := objects'.length) (id := id) (kind := one) (function := function) (statements := .object list3) five.fine counts
        ((G).shown_more [.list [.object objects'.length]] record_in nofun) (Named.is.mpr ⟨[], function_held.seen (Sees.then ((G).shown_more _) ((G).shown_more _))⟩) id_own (((statements_first.seen two.sees).seen ((G).shown_more _)).seen ((G).shown_more _)) (binds_one.within five.within)
      have still := (List.getElem?_set_ne (a := Object.list (items ++ [.object objects'.length])) distinct.symm).trans held_five
      turning [State.listed, changed_is still (State.mk _ _ _ _) _ _ rfl]
      have seven := five.then six
      have made : ∀ (key : String) (value : Value) globals objects world, key ≠ fixed% "at·" 2 → key ≠ fixed% "at" 2 → (State.mk locals globals objects world).read key = some value →
          (State.mk (replaced (fixed% "at" 2) (.int (1 + (done + 1) - 1)) (replaced (fixed% "at·" 2) (.int (done + 1)) locals)) globals objects world).read key = some value := fun key value globals objects world one two is => by
        rw [read_made, read_made, ite_eq_right two, ite_eq_right one]; exact is
      exact ⟨⟨made _ _ _ _ _ (by decide) (by decide) (b_at _ _ _), made _ _ _ _ _ (by decide) (by decide) (functions_at _ _ _), made _ _ _ _ _ (by decide) (by decide) (statements_at _ _ _), made _ _ _ _ _ (by decide) (by decide) (kinds_at _ _ _), made _ _ _ _ _ (by decide) (by decide) (first_at _ _ _),
        s3, ⟨seven.grows, seven.within, seven.sees, seven.fine⟩, six.sees ((G).shown_more _ ((G).shown_more _ kinds_there nofun) nofun) nofun⟩, by rw [read_made, read_made]; rfl, by rw [read_made, read_made]; rfl⟩
    · rintro ⟨locals, globals', objects', world'⟩ ⟨b_at, functions_at, statements_at, kinds_at, first_at, s'', two, kinds_there⟩
      try simp only at two ⊢
      turning []
      subst ends
      exact ((base.then three).then two).left (.any _)
rests_on shortcut_fixed_door
end
end Language.Kernel
