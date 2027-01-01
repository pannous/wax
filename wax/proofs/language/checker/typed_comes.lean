/- What is typed keeps its promise, by induction on the depth of its run. -/
import typed_runs
namespace Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {L : Lexicon} {World : Type} {G : Ground L World} {world world' : World} {beside : List (Nat × Object)} {globals : List (String × Value)} {objects others : List Object} {variables : List (String × Kind)} {gives : Kind} {lists lists' : List Filled} {state state' after : State} {program : Program}

/-! ### Steps joined -/

theorem Done.since {kind : Kind} {value : Value} (more : Later G world beside lists state.objects world' beside lists' state'.objects) (h : Done G variables world' beside lists' state' after kind value) : Done G variables world beside lists state after kind value := by
  cases kind with
  | plain => obtain ⟨w, l, later, inside, is⟩ := h; exact ⟨w, l, more.then later, inside, is⟩
  | filling => obtain ⟨w, l, a, i, same, later, inside, is⟩ := h; exact ⟨w, l, a, i, same, more.then later, inside, is⟩
theorem Comes.since {kind : Kind} {result : State × Outcome} (more : Later G world beside lists state.objects world' beside lists' state'.objects) (h : Comes G variables gives world' beside lists' state' kind result) : Comes G variables gives world beside lists state kind result := by
  obtain ⟨after, _ | _ | _ | _ | _ | _ | _ | _⟩ := result
  case value => exact Done.since more h
  case given => exact Done.since more h
  case left | next => obtain ⟨w, l, later, inside⟩ := h; exact ⟨w, l, more.then later, inside⟩
  all_goals trivial
/-- One that gives no value ends so for whoever asked. -/
theorem Comes.passes {kind kind' : Kind} {ending : Outcome} (h : Comes G variables gives world beside lists state kind (after, ending)) (none : ∀ value, ending ≠ .value value) : Comes G variables gives world beside lists state kind' (after, ending) := by
  cases ending <;> first | exact absurd rfl (none _) | exact h
theorem Inside.here (h : Inside G variables world beside lists state) {of : Ty} {value : Value} (is : G.is world (G.shown world (opened lists ++ beside) state.objects) of value) : Done G variables world beside lists state state (.plain of) value :=
  ⟨world, lists, .same, h, is⟩
/-- New objects beside the old. -/
theorem Inside.makes (h : Inside G variables world beside lists state) (more : List Object) : Later G world beside lists state.objects world beside lists (state.objects ++ more) ∧ Inside G variables world beside lists { state with objects := state.objects ++ more } := by
  have later : Later G world beside lists state.objects world beside lists (state.objects ++ more) := ⟨G.still _, Ground.shown_more more, fun _ _ items is => ⟨items, is⟩⟩
  exact ⟨later, h.fine.later (G.more more h.fine.good) later.grows later.sees, fun one among item is => Ground.is_later (h.filled one among item is) later.grows later.sees, fun name kind among value is => (h.locals name kind among value is).later later⟩
/-- A list made may be filled. -/
theorem Inside.opens (h : Inside G variables world beside lists state) (items : List Value) : Later G world beside lists state.objects world ((state.objects.length, .list items) :: beside) lists (state.objects ++ [.list items]) ∧
    Inside G variables world ((state.objects.length, .list items) :: beside) lists { state with objects := state.objects ++ [.list items] } := by
  have later : Later G world beside lists state.objects world ((state.objects.length, .list items) :: beside) lists (state.objects ++ [.list items]) := ⟨G.still _, Ground.shown_new items, fun _ _ items is => ⟨items, is⟩⟩
  exact ⟨later, h.fine.later (G.opens items h.fine.good) later.grows later.sees, fun one among item is => Ground.is_later (h.filled one among item is) later.grows later.sees, fun name kind among value is => (h.locals name kind among value is).later later⟩
/-- A list made and not to be filled stands from here on. -/
theorem Done.closes {of : Ty} {value : Value} (h : Done G variables world beside lists state after (.filling of) value) : Done G variables world beside lists state after (.plain (.list of)) value := by
  obtain ⟨w, l, address, items, rfl, later, inside, each⟩ := h
  have less : Later G w ((address, .list items) :: beside) l after.objects w beside l after.objects := ⟨G.still _, Ground.shown_fewer (by simp only [List.mem_append, List.mem_cons]; exact fun one is => is.imp id .inr), fun _ _ items is => ⟨items, is⟩⟩
  have good : G.good w (opened l ++ beside) after.globals after.objects := G.fewer (between := [(address, .list items)]) inside.fine.good
  refine ⟨w, l, later.then less, ⟨inside.fine.later good less.grows less.sees, fun one among item is => Ground.is_later (inside.filled one among item is) less.grows less.sees, fun name kind among value is => (inside.locals name kind among value is).later less⟩, ?_⟩
  have apart := G.apart inside.fine.good
  exact .list (Ground.shown_there (G.there inside.fine.good (one := (address, .list items)) (by simp)) apart.1 apart.2) fun item among => Ground.is_later (each item among) less.grows less.sees
/-- A variable takes the list made. -/
theorem Done.takes {key : String} {kind : Kind} {value : Value} (single : (variables.map (·.1)).Nodup) (among : (key, kind) ∈ variables) (h : Done G variables world beside lists state after kind value) : Done G variables world beside lists state (after.write key value) (.plain .any) value := by
  cases kind with
  | plain of => obtain ⟨w, l, later, inside, is⟩ := h; exact ⟨w, l, later, inside.write single among is, .any _⟩
  | filling of =>
    obtain ⟨w, l, address, items, rfl, later, inside, each⟩ := h
    have same : opened (l ++ [(address, of, items)]) ++ beside = opened l ++ (address, .list items) :: beside := by simp [opened]
    have next : Later G w ((address, .list items) :: beside) l after.objects w beside (l ++ [(address, of, items)]) after.objects := ⟨G.still _, by rw [same]; exact fun there _ => there, fun _ _ items is => ⟨items, List.mem_append_left _ is⟩⟩
    refine ⟨w, l ++ [(address, of, items)], later.then next, Inside.write (state := after) ⟨by rw [same]; exact inside.fine, ?_, fun name kind among value is => (inside.locals name kind among value is).later next⟩ single among ⟨address, items, rfl, by simp⟩, .any _⟩
    rw [same]
    intro one among' item is
    rcases List.mem_append.mp among' with among' | among'
    · exact inside.filled one among' item is
    · obtain rfl : one = (address, of, items) := by simpa using among'
      exact each item is

/-! ### Fields and lists of values -/

theorem zip_lookup {is : Ty → Value → Prop} {given : List Ty} {values : List Value} (each : Each is given values) : ∀ {names : List String} {name : String} {value : Value}, (names.zip values).lookup name = some value → ∃ of, (name, of) ∈ names.zip given ∧ is of value := by
  induction each with
  | nil => intro names name value h; simp at h
  | @cons of given value values one _ ih =>
    intro names name wanted h
    cases names with
    | nil => simp at h
    | cons first names =>
      simp only [List.zip_cons_cons, List.lookup_cons] at h ⊢
      split at h
      · next same => cases h; exact ⟨of, by simp [show name = first by simpa using same], one⟩
      · obtain ⟨of', among, is'⟩ := ih h; exact ⟨of', List.mem_cons_of_mem _ among, is'⟩
theorem zip_read {is : Ty → Value → Prop} {given : List Ty} {values : List Value} (each : Each is given values) : ∀ {names : List String}, names.Nodup → ∀ name of, (name, of) ∈ names.zip given → ∃ value, (names.zip values).lookup name = some value ∧ is of value := by
  induction each with
  | nil => intro names _ name of h; simp at h
  | @cons of given value values one _ ih =>
    intro names single name of' h
    cases names with
    | nil => simp at h
    | cons first names =>
      simp only [List.zip_cons_cons, List.lookup_cons, List.mem_cons] at h ⊢
      obtain ⟨apart, single⟩ := List.nodup_cons.mp single
      rcases h with h | h
      · cases h; exact ⟨value, by simp, one⟩
      · have : (name == first) = false := by simpa using fun (same : name = first) => apart (same ▸ (List.of_mem_zip h).1)
        simp only [this]; exact ih single name of' h
theorem zip_names {α β : Type} {as : List α} {bs : List β} : ∀ {names : List String}, as.length = bs.length → (names.zip as).map (·.1) = (names.zip bs).map (·.1) := by
  induction as generalizing bs with
  | nil => intro names same; cases bs with | nil => simp | cons => cases same
  | cons a as ih => intro names same; cases bs with
    | nil => cases same
    | cons b bs => cases names with
      | nil => rfl
      | cons name names => simp only [List.zip_cons_cons, List.map_cons]; rw [ih (Nat.succ.inj same)]
theorem Is.made {atom : String → Value → Prop} {word : String} {names : List String} {given : List Ty} {values : List Value} {address : Nat} (single : names.Nodup) (each : Each (Is L atom objects) given values) (there : objects[address]? = some (.record word (names.zip values))) :
    Is L atom objects (.record word (names.zip given)) (.object address) := by
  have reads := zip_read each single
  refine .record (fun field => ((names.zip values).lookup field).getD .nothing) there (zip_names each.length.symm) (fun field of among => ?_) fun field of among => ?_
  · obtain ⟨value, is, _⟩ := reads field of among; simp [is]
  · obtain ⟨value, is, fits⟩ := reads field of among; simpa [is] using fits
theorem last_is {is : Ty → Value → Prop} {types : List Ty} {values : List Value} (each : Each is types values) (none : is .any .nothing) : is (types.getLastD .any) (last values) := by
  unfold last
  induction each with
  | nil => exact none
  | @cons of types value values one rest ih => cases rest with
    | nil => exact one
    | cons two rest => simpa [List.getLastD] using ih

/-! ### Operations -/

theorem operate_whole (room : program.room = .endless) (state : State) (name : String) (values : List Value) : program.operate state name values = state.operate name values := by
  simp [Program.operate, Program.outgrown, room]
theorem tags_tested (state : State) (a b : Value) : (∃ t, state.operate "tag_equal" [a, b] = (state, .value (.truth t))) ∨ (∃ why, state.operate "tag_equal" [a, b] = (state, .stuck why)) := by
  cases a with
  | case word parts => cases parts with
    | nil => cases b with
      | case other parts => cases parts with
        | nil => exact .inl ⟨_, rfl⟩
        | cons => exact .inr ⟨_, rfl⟩
      | _ => exact .inr ⟨_, rfl⟩
    | cons => exact .inr ⟨_, rfl⟩
  | _ => exact .inr ⟨_, rfl⟩
theorem objects_tested (state : State) (a b : Value) : (∃ t, state.operate "same_object" [a, b] = (state, .value (.truth t))) ∨ (∃ why, state.operate "same_object" [a, b] = (state, .stuck why)) := by
  cases a with
  | object | nothing => cases b with
    | object | nothing => exact .inl ⟨_, rfl⟩
    | _ => exact .inr ⟨_, rfl⟩
  | _ => cases b <;> exact .inr ⟨_, rfl⟩
theorem Prim.comes {name : String} {given : List Ty} {kind : Kind} {values : List Value} (h : Prim name given kind) (inside : Inside G variables world beside lists state) (each : Each (G.is world (G.shown world (opened lists ++ beside) state.objects)) given values) :
    Comes G variables gives world beside lists state kind (state.operate name values) := by
  have sees : Sees (G.shown world (opened lists ++ beside) state.objects) state.objects := State.hiding_sees (state := state)
  cases h with
  | int among =>
    obtain _ | ⟨one, _ | ⟨two, _ | _⟩⟩ := each
    cases one; cases two
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [State.operate, outside, operation] <;> (repeat' split) <;> first | exact inside.here (.int _) | trivial
  | test among =>
    obtain _ | ⟨one, _ | ⟨two, _ | _⟩⟩ := each
    cases one; cases two
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [State.operate, outside, operation] <;> exact inside.here (.truth _)
  | missing => obtain _ | ⟨_, _ | _⟩ := each; exact inside.here (.truth _)
  | same_text => obtain _ | ⟨one, _ | ⟨two, _ | _⟩⟩ := each; cases one; cases two; exact inside.here (.truth _)
  | join => obtain _ | ⟨one, _ | ⟨two, _ | _⟩⟩ := each; cases one; cases two; exact inside.here (.text _)
  | same_tag =>
    obtain _ | ⟨_, _ | ⟨_, _ | _⟩⟩ := each
    rcases tags_tested state _ _ with ⟨t, is⟩ | ⟨why, is⟩ <;> rw [is]
    · exact inside.here (.truth _)
    · trivial
  | itself =>
    obtain _ | ⟨_, _ | ⟨_, _ | _⟩⟩ := each
    rcases objects_tested state _ _ with ⟨t, is⟩ | ⟨why, is⟩ <;> rw [is]
    · exact inside.here (.truth _)
    · trivial
  | taken =>
    obtain _ | ⟨one, _ | _⟩ := each
    next a =>
      cases one with
      | missing => trivial
      | present is =>
        have : state.operate "optional_value" [a] = (state, .value a) ∨ ∃ why, state.operate "optional_value" [a] = (state, .stopped why) := by
          cases a <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
        rcases this with is' | ⟨why, is'⟩ <;> rw [is']
        · exact inside.here is
        · trivial
  | box => obtain _ | ⟨one, _ | _⟩ := each; exact inside.here one
  | raise => obtain _ | ⟨one, _ | _⟩ := each; next a => cases a <;> trivial
  | opposite => obtain _ | ⟨one, _ | _⟩ := each; cases one; exact inside.here (.truth _)
  | bytes => obtain _ | ⟨one, _ | _⟩ := each; cases one; exact inside.here (.int _)
  | byte =>
    obtain _ | ⟨one, _ | ⟨two, _ | _⟩⟩ := each
    cases one with | text a => cases two with | int place =>
    rw [show state.operate "array.get_u" [.text a, .int place] = (state, if place < 0 then .stuck pastText else match a.toUTF8.toList[place.toNat]? with | some one => Outcome.value (.int one.toNat) | none => .stuck pastText) from rfl]
    (repeat' split) <;> first | exact inside.here (.int _) | trivial
  | part =>
    obtain _ | ⟨one, _ | ⟨two, _ | ⟨three, _ | _⟩⟩⟩ := each
    cases one with | text a => cases two with | int start => cases three with | int stop =>
    rw [show state.operate "text.view" [.text a, .int start, .int stop] = (state, match viewed a start stop with | some between => .value (.text between) | none => .stuck pastText) from rfl]
    split <;> first | exact inside.here (.text _) | trivial
  | digits =>
    obtain _ | ⟨one, _ | _⟩ := each
    cases one with | int n =>
    rw [show state.operate "int.text" [.int n] = (state, if inWord n then .value (.text (toString n)) else .stuck pastWord) from rfl]
    split <;> first | exact inside.here (.text _) | trivial
  | count =>
    obtain _ | ⟨one, _ | _⟩ := each
    cases one
    simp only [State.operate]; split <;> first | exact inside.here (.int _) | trivial
  | item =>
    obtain _ | ⟨one, _ | ⟨two, _ | _⟩⟩ := each
    cases two with | int n =>
    cases one with | @list _ _ items there all =>
    simp only [State.operate, State.items, sees there (by nofun)]
    split
    · trivial
    · cases at_ : items[n.toNat]? with
      | none => trivial
      | some item => exact inside.here (all item (List.mem_of_getElem? at_))
  | slice =>
    obtain _ | ⟨one, _ | ⟨two, _ | ⟨three, _ | _⟩⟩⟩ := each
    cases two; cases three
    cases one with | list there all =>
    simp only [State.operate, State.items, sees there (by nofun)]
    split
    · obtain ⟨later, inside'⟩ := inside.opens _
      exact ⟨world, lists, _, _, rfl, later, inside', fun item among => Ground.is_later (all item (List.mem_of_mem_drop (List.mem_of_mem_take among))) later.grows later.sees⟩
    · trivial
  | stuck among =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl <;> exact trivial
end Language.Forms.Typing
