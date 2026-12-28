/- Lists made of what the checker answers for each item of another, while objects beside it change: the library's `map`. -/
import parametered
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site}

/-- What is told of a list's items while more is made is as true later. -/
def Lasting (told : List Value → List Term → List Object → Prop) : Prop :=
  ∀ {results types types' objects objects'}, Later (typedBy types) (typedBy types') → Sees objects objects' → told results types objects → told results types' objects'
/-- A list of so many items, of which this is told. -/
def Told (told : List Value → List Term → List Object → Prop) (count : Nat) (types : List Term) (objects : List Object) (value : Value) : Prop :=
  ∃ out results, value = .object out ∧ objects[out]? = some (.list results) ∧ results.length = count ∧ told results types objects
/-- What a function asked of each item may take as given, and has to keep: the list made so far changes beside it. -/
def Asks (program : Program) (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (state : State) (items : List Value) (told : List Value → List Term → List Object → Prop) (key : String) (caught : List (String × Value)) : Prop :=
  ∀ (out : Nat) (results : List Value) (item : Value) (types' : List Term) (now : State), items[results.length]? = some item → Beside world types' s ((out, .list results) :: held) now.objects → now.globals = state.globals → now.world = state.world →
    (∃ more, types' = types ++ more) → Sees ((s.by held).seen state.objects) ((s.by ((out, .list results) :: held)).seen now.objects) → told results types' ((s.by ((out, .list results) :: held)).seen now.objects) →
    Calls program key [item] now (ComesBeside world types' s ((out, .list results) :: held) now fun types'' objects value => told (results ++ [value]) types'' objects) caught

/-! ### Changes at some places -/

/-- The same objects beside, but at these places. -/
def Only (places : List Nat) (held held' : List (Nat × Object)) : Prop := ∃ new : Nat × Object → Object, (∀ one, one.1 ∉ places → new one = one.2) ∧ held' = held.map fun one => (one.1, new one)
section
variable {places : List Nat} {held held' held'' : List (Nat × Object)}
theorem Only.here : Only places held held := ⟨(·.2), fun _ _ => rfl, by simp⟩
theorem Only.same (h : Only places held held') : held'.map Prod.fst = held.map Prod.fst := by obtain ⟨_, _, rfl⟩ := h; simp
theorem Only.then (h : Only places held held') (g : Only places held' held'') : Only places held held'' := by
  obtain ⟨f, keeps, rfl⟩ := h
  obtain ⟨g, keeps', rfl⟩ := g
  exact ⟨fun one => g (one.1, f one), fun one no => (keeps' (one.1, f one) no).trans (keeps one no), by simp⟩
theorem Only.nothing (h : Only [] held held') : held' = held := by
  obtain ⟨f, keeps, rfl⟩ := h
  have : (fun one : Nat × Object => (one.1, f one)) = id := funext fun one => Prod.ext rfl (keeps one (by simp))
  rw [this, List.map_id]
theorem Only.stays (h : Only places held held') {one : Nat × Object} (among : one ∈ held) (no : one.1 ∉ places) : one ∈ held' := by
  obtain ⟨f, keeps, rfl⟩ := h
  exact List.mem_map.mpr ⟨one, among, Prod.ext rfl (keeps one no)⟩
theorem Only.past {one : Nat × Object} (no : one.1 ∉ places) (h : Only places (one :: held) held') : ∃ held'', held' = one :: held'' ∧ Only places held held'' := by
  obtain ⟨f, keeps, rfl⟩ := h
  exact ⟨_, by rw [List.map_cons, keeps one no], f, keeps, rfl⟩
end
/-- What a function comes to that changes the objects at these places and keeps the others. -/
def Alters (world : World) (types : List Term) (s : Site) (places : List Nat) (held : List (Nat × Object)) (state : State) (gives : List (Nat × Object) → List Term → List Object → Value → Prop) : Post := Right fun value after =>
  ∃ types' objects' held', after = { state with objects := objects' } ∧ Since world types (s.by held) state.objects types' objects' ∧ Only places held held' ∧ Beside world types' s held' objects' ∧ gives held' types' ((s.by held).seen objects') value
/-- What is told of a list's items, and of what changes beside, is as true later. -/
def Steady (told : List Value → List (Nat × Object) → List Term → List Object → Prop) : Prop := ∀ held, Lasting fun results => told results held
/-- What a function asked of each item may take as given and has to keep, where it changes the objects at these places. -/
def AsksAltering (program : Program) (world : World) (types : List Term) (s : Site) (places : List Nat) (held : List (Nat × Object)) (state : State) (items : List Value) (told : List Value → List (Nat × Object) → List Term → List Object → Prop) (key : String) (caught : List (String × Value)) : Prop :=
  ∀ (out : Nat) (results : List Value) (item : Value) (held' : List (Nat × Object)) (types' : List Term) (now : State), items[results.length]? = some item → out ∉ places → Only places held held' → Beside world types' s ((out, .list results) :: held') now.objects → now.globals = state.globals → now.world = state.world →
    (∃ more, types' = types ++ more) → Sees ((s.by held).seen state.objects) ((s.by ((out, .list results) :: held')).seen now.objects) → told results held' types' ((s.by ((out, .list results) :: held')).seen now.objects) →
    Calls program key [item] now (Alters world types' s places ((out, .list results) :: held') now fun held'' types'' objects value => ∀ rest, held'' = (out, .list results) :: rest → told (results ++ [value]) rest types'' objects) caught

/-- What stands in the loop. -/
def Mapping (world : World) (types : List Term) (s : Site) (places : List Nat) (held : List (Nat × Object)) (told : List Value → List (Nat × Object) → List Term → List Object → Prop) (out : Nat) (state : State) (objects : List Object) (reads : State → Prop) (done : Nat) (now : State) : Prop :=
  ∃ types' objects' results held', Since world types (s.with (out :: held.map Prod.fst)) objects types' objects' ∧ now.objects = objects' ∧ now.globals = state.globals ∧ now.world = state.world ∧ reads now ∧ Only places held held' ∧
    Beside world types' s ((out, .list results) :: held') objects' ∧ results.length = done ∧ told results held' types' ((s.with (out :: held.map Prod.fst)).seen objects')

/-- What `map` comes to with the list it made among what changes. -/
def Kept (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (state : State) (told : List Value → List Term → List Object → Prop) (count : Nat) : Post := Right fun value after =>
  ∃ types' objects' out results, value = .object out ∧ after = { state with objects := objects' } ∧ Since world types (s.by held) state.objects types' objects' ∧ Beside world types' s ((out, .list results) :: held) objects' ∧
    results.length = count ∧ told results types' ((s.by ((out, .list results) :: held)).seen objects')
/-- The same where the function asked changes the objects at some places. -/
def KeptAltering (world : World) (types : List Term) (s : Site) (places : List Nat) (held : List (Nat × Object)) (state : State) (told : List Value → List (Nat × Object) → List Term → List Object → Prop) (count : Nat) : Post := Right fun value after =>
  ∃ types' objects' out results held', value = .object out ∧ after = { state with objects := objects' } ∧ Since world types (s.by held) state.objects types' objects' ∧ Only places held held' ∧ Beside world types' s ((out, .list results) :: held') objects' ∧
    out ∉ places ∧ results.length = count ∧ told results held' types' ((s.by ((out, .list results) :: held')).seen objects')
/-- What changes no other object changes these. -/
theorem Asks.altering {program : Program} {held : List (Nat × Object)} {state : State} {items : List Value} {told : List Value → List Term → List Object → Prop} {key : String} {caught : List (String × Value)} (each : Asks program world types s held state items told key caught) :
    AsksAltering program world types s [] held state items (fun results held' types objects => held' = held ∧ told results types objects) key caught := by
  rintro out results item _ types' now at_ - only h globals_ world_ more sees ⟨rfl, tells⟩
  refine (each out results item types' now at_ h globals_ world_ more sees tells).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
  obtain ⟨types'', objects'', rfl, since, h2, tells⟩ := given
  exact ⟨types'', objects'', _, rfl, since, .here, h2, fun rest is => ⟨(List.cons.inj is).2.symm, tells⟩⟩
/-- That list changes no more. -/
theorem _root_.Language.Forms.Calls.let_go {program : Program} {key : String} {values : List Value} {held : List (Nat × Object)} {state : State} {told : List Value → List Term → List Object → Prop} {count : Nat} {caught : List (String × Value)} (lasts : Lasting told)
    (h : Calls program key values state (Kept world types s held state told count) caught) : Calls program key values state (ComesBeside world types s held state (Told told count)) caught :=
  h.then (by
    rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
    obtain ⟨types', objects', out, results, rfl, rfl, since, h2, count, tells⟩ := given
    exact ⟨types', objects', rfl, since, h2.drops (news := [_]), out, results, rfl, h2.outside (news := [_]) List.mem_cons_self, count, lasts (fun is => is) (Site.with_sees (fun _ is => List.mem_cons_of_mem _ is)) tells⟩)

/-- `map` beside changing objects, in this program: followed so deep, or as it is. -/
syntax "list_maps " ident ident str ident str (&"followed")? : command
set_option hygiene false in  -- rintro takes `rfl` for the equality only by its bare name
open Lean in
macro_rules
  | `(list_maps $name $from_ $item $to_ $result $[followed%$followed]?) => do
    let a := item.getString
    let signature := Syntax.mkStrLit s!"map (list<{a}>, ({a}) -> {result.getString}) -> list<{result.getString}>"
    let walked := Syntax.mkStrLit s!"walked (list<{a}>) -> list<{a}>"
    let part (of : TSyntax `ident) (part : String) := Lean.mkIdentFrom of (of.getId.appendAfter part)
    let program ← if followed.isSome then `(checking depth) else `(exported)
    let asked ← if followed.isSome then `(∀ less, less < depth → Asks (checking less) world types s held state items told key caught) else `(Asks exported world types s held state items told key caught)
    let altering ← if followed.isSome then `(∀ less, less < depth → AsksAltering (checking less) world types s places held state items told key caught) else `(AsksAltering exported world types s places held state items told key caught)
    let so ← if followed.isSome then `(fun less low => (each less low).altering) else `(each.altering)
    let start ← if followed.isSome then `(tactic| refine Calls.right (function := function% $signature) (by known) (by known) (by rfl) fun depth _ => ?_) else `(tactic| refine Calls.plainly (function := _) (by known) (by rfl) ?_)
    let asking ← if followed.isSome then `(each depth (by omega)) else `(each)
    let rounds ← if followed.isSome then `(Meets.times) else `(Meets.each)
    `(theorem $(part name "_altering") {depth : Nat} {items : List Value} {list : Nat} {state : State} {held : List (Nat × Object)} {key : String} {caught : List (String × Value)} (places : List Nat) (within : ∀ place ∈ places, place < state.objects.length) (told : List Value → List (Nat × Object) → List Term → List Object → Prop) (lasts : Steady told)
          (h : Beside world types s held state.objects) (there : ((s.by held).seen state.objects)[list]? = some (.list items)) (begins : told [] held types ((s.by held).seen state.objects)) (each : $altering) :
          Calls $program (key% $signature) [.object list, .function key caught] state (KeptAltering world types s places held state told items.length) := by
        have walks (value : Value) : Gives exported (key% $walked) [value] value := by word_does []
        $start:tactic
        straight [↓(walks _).calls]
        have h1 := h.more [.list []] (place := state.objects.length) (object := .list []) (Nat.le_refl _) (by simp) (by nofun)
        have sees1 : Sees ((s.by held).seen state.objects) ((s.with ([state.objects.length] ++ held.map Prod.fst)).seen (state.objects ++ [.list []])) := Site.with_more (by simp) _
        have beyond {types' : List Term} {objects : List Object} (next : Since world types (s.with ([state.objects.length] ++ held.map Prod.fst)) (state.objects ++ [.list []]) types' objects) : Since world types (s.by held) state.objects types' objects :=
          (Since.here h.stands).beyond (news := [state.objects.length]) (more := [.list []]) (by simp) next
        have outside : state.objects.length ∉ places := fun is => Nat.lt_irrefl _ (within _ is)
        generalize state.objects.length = out at h1 sees1 beyond outside ⊢
        generalize state.objects ++ [Object.list []] = objects1 at h1 sees1 beyond ⊢
        refine ($(part from_ "_count") _ (by exact hide_sees (sees1 there (by nofun)) (by nofun)) _).mpr ?_
        refine ⟨_, rfl, $rounds (Mapping world types s places held told out state objects1 fun now => now.read (variable% "held·" ∈ $signature) = some (.object list) ∧ now.read (variable% "f" ∈ $signature) = some (.function key caught) ∧ now.read (variable% "out" ∈ $signature) = some (.object out)) items.length rfl ?_
          ⟨types, _, [], held, .here h1.stands, rfl, rfl, rfl, ⟨by reads, by reads, by reads⟩, .here, h1, rfl, lasts _ (fun is => is) sees1 begins⟩ ?_⟩
        · rintro done ⟨locals, _, _, _⟩ within ⟨types2, objects2, results, held2, since2, rfl, rfl, rfl, ⟨held_is, f_is, out_is⟩, only2, h2, rfl, tells⟩
          have sees2 : Sees _ _ := Sees.then sees1 since2.sees
          have as2 : s.by ((out, .list results) :: held2) = s.with (out :: held.map Prod.fst) := congrArg (fun rest => s.with (out :: rest)) only2.same
          generalize ends : Post.onValue _ _ = post
          turning [held_is, f_is, out_is]
          subst ends
          onward $(part from_ "_item") _ _ (by exact hide_sees (sees2 there (by nofun)) (by nofun))
          rintro item _ ⟨rfl, -, is⟩
          have is := is (by omega)
          rw [show ((results.length : Int) + 1 - 1).toNat = results.length by omega] at is
          turning [held_is, f_is, out_is]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          onward $asking out results item held2 types2 _ is outside only2 h2 rfl rfl (beyond since2).1 (by rw [as2]; exact sees2) (by rw [as2]; exact tells)
          rintro value _ ⟨types3, objects3, _, rfl, since3, only3, h3, tells3⟩
          obtain ⟨held3, rfl, only_⟩ := only3.past outside
          have tells3 := tells3 _ rfl
          rw [as2] at since3 tells3
          turning [held_is, f_is, out_is]
          onward $(part to_ "_add") _ _ (h3.is List.mem_cons_self)
          rintro _ _ rfl
          obtain ⟨since4, h4⟩ := h3.changes_at [] (.list (results ++ [value])) (by nofun)
          have as4 : s.with (([] : List (Nat × Object)).map Prod.fst ++ out :: held3.map Prod.fst) = s.with (out :: held.map Prod.fst) := congrArg (fun rest => s.with (out :: rest)) (only_.same.trans only2.same)
          rw [as4] at since4
          turning [read_made, write_made, State.listed]
          exact ⟨⟨types3, _, results ++ [value], held3, since2.then (since3.then since4), rfl, rfl, rfl, ⟨by carried held_is, by carried f_is, by carried out_is⟩, only2.then only_, h4, by simp, lasts _ since4.extends since4.sees tells3⟩, rfl⟩
        · rintro ⟨locals, _, _, _⟩ ⟨types2, objects2, results, held2, since2, rfl, rfl, rfl, ⟨held_is, f_is, out_is⟩, only2, h2, count, tells⟩
          have as2 : s.by ((out, .list results) :: held2) = s.with (out :: held.map Prod.fst) := congrArg (fun rest => s.with (out :: rest)) only2.same
          turning [out_is]
          exact ⟨types2, beyond since2, results, held2, only2, h2, outside, count, by rw [as2]; exact tells⟩
      theorem $(part name "_kept") {depth : Nat} {items : List Value} {list : Nat} {state : State} {held : List (Nat × Object)} {key : String} {caught : List (String × Value)} (told : List Value → List Term → List Object → Prop) (lasts : Lasting told)
          (h : Beside world types s held state.objects) (there : ((s.by held).seen state.objects)[list]? = some (.list items)) (begins : told [] types ((s.by held).seen state.objects)) (each : $asked) :
          Calls $program (key% $signature) [.object list, .function key caught] state (Kept world types s held state told items.length) :=
        ($(part name "_altering") (depth := depth) [] (by simp) (fun results held' types objects => held' = held ∧ told results types objects) (fun _ _ _ _ _ _ more sees is => ⟨is.1, lasts more sees is.2⟩) h there ⟨rfl, begins⟩ $so).then (by
          rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
          obtain ⟨types', objects', out, results, _, rfl, rfl, since, -, h2, -, count, rfl, tells⟩ := given
          exact ⟨types', objects', out, results, rfl, rfl, since, h2, count, tells⟩)
      theorem $name {depth : Nat} {items : List Value} {list : Nat} {state : State} {held : List (Nat × Object)} {key : String} {caught : List (String × Value)} (told : List Value → List Term → List Object → Prop) (lasts : Lasting told)
          (h : Beside world types s held state.objects) (there : ((s.by held).seen state.objects)[list]? = some (.list items)) (begins : told [] types ((s.by held).seen state.objects)) (each : $asked) :
          Calls $program (key% $signature) [.object list, .function key caught] state (ComesBeside world types s held state (Told told items.length)) :=
        $(part name "_kept") (depth := depth) told lasts h there begins each |>.let_go lasts)

list_words case_list "WrittenCase"
list_words facts_list "CaseFacts"
list_words cases_list "list<CaseFacts>"
list_maps cases_checked case_list "WrittenCase" facts_list "CaseFacts" followed
list_maps families_checked int_list "int" cases_list "list<CaseFacts>" followed
list_maps families_entered family_list "BlockType" term_list "Term"
rests_on cases_checked
rests_on families_checked
rests_on families_entered
end Language.Kernel
