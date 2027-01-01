/- A term computed to its head by the checker is equal to it by the rules: a definition unfolded, a function applied, an elimination of a made value. -/
import stands
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
variable {world : World} {types : List Term} {s : Site}

/-! ### The names a check notes down -/
missing_word noted "map<int, bool>"
theorem noted_place (map : Value) : Gives exported (key% "by_method (map<int, bool>) -> map<int, bool>") [map] map := by word_does []
theorem noted_kept (map : Value) : Gives exported (key% "in_place (map<int, bool>) -> map<int, bool>") [map] map := by word_does []
theorem constant_id_is {seen : List Object} {id : Int} {levels : List Level} {x : Value} (state : State) (sees : Sees seen state.objects) (hx : Held seen (.constant id levels) x) :
    Calls exported (key% "constant_id (Term) -> int") [x] state (Right fun value after => after = state ∧ value = .int id) := by
  obtain ⟨shape, ⟨name, list, rfl, listed⟩, reads⟩ := hx.sight sees
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [reads]
/-- The value of a checker's field. -/
theorem Stands.reads {objects : List Object} (h : Stands world types s objects) : ∃ steps budget depth, ∀ (state : State) (name : String), state.objects = objects → state.part name (.object s.checker) = (s.fields steps budget depth).lookup name := by
  obtain ⟨steps, budget, depth, fields, there, is⟩ := h.checking.recorded
  exact ⟨steps, budget, depth, fun state name same => (part_is there state name same).trans (is name)⟩
theorem note_is (depth : Nat) {map : Nat} {places : Nat × Nat × Nat} (value : Value) (id : Int) (state : State) (h : Stands world types s state.objects) (names : s.named = some (map, places)) :
    Calls (checking depth) (key% "set (bool, map<int, bool>, int) -> ø") [value, .object map, .int id] state (Comes world types s state fun _ _ _ => True) := by
  have naming := h.checking.naming
  simp only [Naming, names] at naming
  obtain ⟨⟨keys, values, mapped⟩, outside⟩ := naming
  refine (truths_set depth value id state mapped).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
  obtain ⟨else_, keys', values', mapped', -⟩ := given
  have grown := else_.grown
  have at_ : s.naming = among places ++ (s.outside.map (·.1) ++ s.beside) := by simp [Site.naming, names]
  have apart : ∀ address ∈ among places, address ∉ s.checker :: s.hypotheses :: s.judgements :: (among s.heads ++ among s.equalities ++ among s.judged) := by
    intro address is
    have := h.checking.apart
    rw [Site.owned, at_, show ∀ a b c (d e : List Nat), a :: b :: c :: (d ++ e) = (a :: b :: c :: d) ++ e from fun _ _ _ _ _ => rfl, List.nodup_append] at this
    exact fun back => this.2.2 _ back _ (List.mem_append_left _ is) rfl
  have own : ∀ address ∈ among places, address ∈ s.owned := fun address is => s.naming_owned (at_ ▸ List.mem_append_left _ is)
  have next : Checking world (types ++ []) s after.objects := by
    refine h.checking.but [] (h.checking.still rfl grown own) (.inl fun is => apart _ is (by simp)) (.inl ⟨fun is => apart _ is (by simp), rfl⟩) (.inl fun is => apart _ is (by simp)) (.inl fun x at_ is => apart _ is ?_) (.inl fun x at_ is => apart _ is ?_) (.inl fun x at_ is => apart _ is ?_) (.inr ?_)
    · simp only [List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inl (.inl (by simpa using at_)))))
    · simp only [List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inl (.inr (by simpa using at_)))))
    · simp only [List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr (by simpa using at_))))
    · simp only [Naming, names]
      refine ⟨⟨keys', values', mapped'⟩, fun one among => (grown.same one.1 ?_ ?_).trans (outside one among)⟩
      · exact (List.getElem?_eq_some_iff.mp (outside one among)).1
      · intro is
        have all := h.checking.apart
        simp only [Site.owned, at_] at all
        have all := (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp all).2).2).2).2.1
        exact (List.nodup_append.mp all).2.2 _ is _ (List.mem_append_left _ (List.mem_map_of_mem among)) rfl
  have since : Since world types s state.objects (types ++ []) after.objects := .of h grown own rfl next
  rw [List.append_nil] at since
  refine ⟨types, after.objects, ?_, since, trivial⟩
  obtain ⟨_, _, _, _⟩ := after
  obtain ⟨rfl, rfl, rfl, _⟩ := grown
  rfl
rests_on note_is

/-! ### A computation nested one deeper -/

theorem raised_later (types : List Term) {s : Site} {objects : List Object} {fields : List (String × Value)} (h : Stands world types s objects) (there : objects[s.checker]? = some (.record "Checker" fields)) (value : Int) :
    Since world types s objects types (objects.set s.checker (.record "Checker" (replaced "depth" (.int value) fields))) := by
  obtain ⟨steps, budget, depth_, fields', there', held⟩ := h.checking.recorded
  obtain rfl : fields' = fields := by rw [there] at there'; injection there' with is; injection is with _ is; exact is.symm
  refine .of (state := ⟨[], [], objects, {}⟩) (next := ⟨[], [], objects.set s.checker _, {}⟩) (places := [s.checker]) (more := []) h (.put _) (by simp [Site.owned]) (by simp) (Checking.counts (state := ⟨[], [], objects, {}⟩) h.checking ⟨steps, budget, value, fun name => ?_⟩)
  by_cases is : name = "depth"
  · subst is; simp [replaced, List.lookup, Site.fields]
  · rw [lookup_replaced, ite_eq_right is, held]; simp [List.lookup, Site.fields, beq_eq_false_iff_ne.mpr is]
/-- What is computed one deeper is what the computation comes to. -/
theorem deeper_comes (depth : Nat) {key : String} {held : List (String × Value)} {gives : List Term → List Object → Value → Prop} {state : State} (h : Stands world types s state.objects)
    (seen : ∀ {types objects others value}, Sees objects others → gives types objects value → gives types others value)
    (computation : ∀ less, less < depth → ∀ now : State, now.globals = state.globals → Since world types s state.objects types now.objects → Calls (checking less) key [] now (Comes world types s now gives) held) :
    Calls (checking depth) (key% "deeper (Checker, () -> Term) -> Term") [.object s.checker, .function key held] state (Comes world types s state gives) := by
  have least : Gives exported (key% "DEPTH_BUDGET () -> int") [] (.int 10000) := by word_does []
  have at_least (a b : Int) : Gives exported (key% ">= (int, int) -> bool") [.int a, .int b] (.truth (a ≥ b)) := by word_does []
  obtain ⟨steps, budget, depth_, fields, there, is⟩ := h.checking.recorded
  refine Calls.right (function := function% "deeper (Checker, () -> Term) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  have part := part_is there
  have put := changed_is there
  straight [part, put, is, Site.fields, List.lookup, ↓least.calls, ↓(at_least _ _).calls, ↓(added _ _).calls]
  refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun _ => ⟨key, held, ⟨rfl, rfl⟩, ?_⟩⟩
  have raised := raised_later types h there (depth_ + 1)
  refine Calls.go (computation depth (by omega) (State.mk _ _ _ _) (by rfl) (by exact raised)) (Post.tried_easy (by easily) fun now => Meets.failing (forms := [_]) (by rfl) (by rfl) (raises_never (by rfl)) (by easily)) ?_
  rintro value _ ⟨types2, objects2, rfl, since2, is2⟩
  obtain ⟨steps2, budget2, depth2, fields2, there2, held2⟩ := since2.stands.checking.recorded
  have part := part_is there2
  have put := changed_is there2
  have lowered := raised_later types2 since2.stands there2 (depth2 - 1)
  straight [Outcome.caught, part, put, held2, Site.fields, List.lookup, ↓(subtracted _ _).calls]
  exact ⟨types2, (raised.then since2).then lowered, seen lowered.sees is2⟩
rests_on deeper_comes

/-! ### A definition unfolded -/

/-- What an asked function gives of an application: nothing, or a term the application computes to. -/
abbrev Step (key : String) (world : World) (depth : Nat) : Prop := ∀ {types : List Term} {s : Site} {state : State} {term : Term} {x : Value}, Stands world types s state.objects → state.globals = s.shared → Held (s.seen state.objects) term x → Fit world types 0 term →
    Calls (checking depth) key [.object s.checker, x] state (Comes world types s state (Perhaps (Result world term)))
theorem Term.heads (term : Term) (held : Fit world types 0 term) : Fit world types 0 term.head ∧ ∀ value ∈ term.arguments, Fit world types 0 value := Fit.parts (by rwa [term.taken_apart])
theorem World.Whole.unfolds (whole : world.Whole) {term value : Term} {id : Int} {levels : List Level} {declared : Declared} (known : world.declared id = some declared) (is : declared.kind = .value value) (leads : term.head = .constant id levels) (fits : Fit world types 0 term) :
    levels.length = declared.levels.length ∧ Computes world types term ((value.given declared.levels levels).applied term.arguments) := by
  have fits' := term.heads fits
  rw [leads] at fits'
  have long := fits'.1 declared known
  have good := whole.values id declared value known is
  obtain ⟨names, type, kind⟩ := declared
  subst is
  have equal := (Becomes.delta (hypotheses := typedBy types) known long).applied (given := term.arguments)
  rw [← leads, term.taken_apart] at equal
  refine ⟨long, equal, .applied fits'.2 (.given _ _ (good.anywhere _)), fun id at_ => .named ?_, fun idle => by cases term <;> first | exact (idle : False).elim | cases leads⟩
  rcases frees_applied.mp at_ with at_ | ⟨argument, among, at_⟩
  · rw [frees_given, good.names_none] at at_; cases at_
  · exact term.taken_apart ▸ frees_applied.mpr (.inr ⟨argument, among, at_⟩)
theorem unfolded_is (depth : Nat) (whole : world.Whole) (fired : ∀ less, less < depth → Step (key% "shortcut_fired (Checker, Term) -> Term?") world less) : Step (key% "unfolded (Checker, Term) -> Term?") world depth := by
  intro types s state term x h shares hx fits
  refine Calls.right (function := function% "unfolded (Checker, Term) -> Term?") (by known) (by known) (by rfl) fun depth is => ?_
  straight []
  onward head_is term x _ (by exact hide_sees) hx
  rintro lead _ ⟨rfl, hl⟩
  have fits' := term.heads fits
  generalize leads : term.head = leading at hl fits'
  obtain ⟨shape, shaped, reads⟩ := hl.sight hide_sees
  cases leading with
  | constant id levels =>
    obtain ⟨name, list, rfl, listed⟩ := shaped
    obtain ⟨steps, budget, depth_, fields⟩ := h.reads
    have ids := fun locals => constant_id_is (State.mk locals state.globals state.objects state.world) hide_sees hl
    cases names : s.named
    case' none =>
      straight [reads, fields, Site.fields, List.lookup, names, ↓(noted_missing (.inl ⟨rfl, rfl⟩)).calls, ↓(inverted _).calls]
      have since := Since.here h
    case' some named =>
      obtain ⟨map, places⟩ := named
      straight [reads, fields, Site.fields, List.lookup, names, ↓(noted_missing (.inr ⟨⟨map, rfl⟩, rfl⟩)).calls, ↓(inverted _).calls, ↓(noted_place _).calls, ↓(noted_kept _).calls]
      onward ids _
      rintro _ _ ⟨rfl, rfl⟩
      straight []
      onward note_is depth (.truth true) id _ (by exact h) names
      rintro _ _ ⟨types', objects', rfl, since, -⟩
      straight []
    all_goals
      onward fired depth (by omega) (by exact since.stands) shares (by exact hx.seen since.sees) (since.fits fits)
      rintro found _ ⟨types2, objects2, rfl, since2, rfl | ⟨⟨address, rfl⟩, result, held, computes⟩⟩
      · obtain ⟨steps, budget, depth_, fields⟩ := since2.stands.reads
        straight [↓term_absent.calls, fields, Site.fields, List.lookup, ↓(term_missing (.inl ⟨rfl, rfl⟩)).calls, ↓(inverted _).calls]
        have since := since.then since2
        onward declaration_of_is depth _ (by exact since2.stands.shows) since2.stands.tells (hl.seen since.sees)
        rintro d _ ⟨rfl, declared, known, says⟩
        straight []
        onward unfolding_is _ (by exact hide_sees) says
        rintro value _ ⟨rfl, rfl | ⟨value', is_value, held⟩⟩
        · straight [↓term_absent.calls]
          exact ⟨types2, since, .inl rfl⟩
        · obtain ⟨address, rfl⟩ := held.address
          straight [↓(term_there _).calls]
          onward stepped_comes depth (by exact since2.stands)
          rintro _ _ ⟨types3, objects3, rfl, since3, -⟩
          obtain ⟨at_, name', names, type, kind, rfl, there, listed', -⟩ := says
          obtain ⟨long, computes⟩ := whole.unfolds known is_value leads fits
          have part := part_is (hide_sees (since3.sees there (by nofun)) (by nofun))
          straight [part, List.lookup]
          onward levels_comes (by exact since3.stands) long (held.seen since3.sees) (listed'.seen since3.sees) (Items.seen ⟨list, rfl, listed⟩ (since.then since3).sees)
          rintro leveled _ ⟨types4, objects4, rfl, since4, held'⟩
          have since := (since.then since3).then since4
          straight []
          onward arguments_comes (by exact since4.stands) (hx.seen since.sees)
          rintro given _ ⟨types5, objects5, rfl, since5, all⟩
          straight []
          onward apply_comes (by exact since5.stands) (held'.seen since5.sees) all
          rintro result _ ⟨types6, objects6, rfl, since6, held''⟩
          have since := (since.then since5).then since6
          straight []
          exact ⟨types6, since, .inr ⟨held''.address, _, held'', computes.since since⟩⟩
      · straight [↓(term_there _).calls, ↓(term_missing (.inr ⟨⟨address, rfl⟩, rfl⟩)).calls, ↓(inverted _).calls]
        exact ⟨types2, since.then since2, .inr ⟨⟨address, rfl⟩, result, held, computes⟩⟩
  | _ =>
    simp only [Shaped] at shaped
    first
      | subst shaped
      | obtain ⟨_, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
    straight [reads]
    exact ⟨types, .here h, .inl rfl⟩
rests_on unfolded_is
end Language.Kernel
