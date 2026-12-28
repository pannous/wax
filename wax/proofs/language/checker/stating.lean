/- The rule for a constant: its declared type at the levels it is given. -/
import concluding
import multiplying
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types : List Term} {s : Site}

macro "stating% " name:str : term => `(variable% $name ∈ "constant_rule (Checker, Term) -> Checked")
theorem constant_rule_comes (whole : world.Whole) (depth : Nat) {id : Int} {levels : List Level} {x : Value} {state : State} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) (.constant id levels) x) :
    Calls (checking depth) (key% "constant_rule (Checker, Term) -> Checked") [.object s.checker, x] state (Comes world types s state (Judgement world s.names (.constant id levels))) := by
  have walks (value : Value) : Gives exported (key% "walked (list<Level>) -> list<Level>") [value] value := by word_does []
  have differs (one other : Int) : Gives exported (key% "!= (int, int) -> bool") [.int one, .int other] (.truth (one ≠ other)) := by word_does []
  obtain ⟨steps, budget, depth_, fields⟩ := h.reads
  refine Calls.right (function := function% "constant_rule (Checker, Term) -> Checked") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [fields, Site.fields, List.lookup]
  onward declaration_of_is depth _ (by exact h.shows) h.tells hx
  rintro _ _ ⟨rfl, declared, known, address, name, own, type, kind, rfl, there, listed, typed, -⟩
  cases named : s.named
  case' none =>
    straight [fields, Site.fields, List.lookup, named, ↓(noted_missing (.inl ⟨rfl, rfl⟩)).calls, ↓(inverted _).calls]
    have since := Since.here h
  case' some at_ =>
    obtain ⟨map, places⟩ := at_
    have naming := h.checking.naming
    simp only [Naming, named] at naming
    obtain ⟨⟨keys, values, mapped⟩, -⟩ := naming
    straight [fields, Site.fields, List.lookup, named, ↓(noted_missing (.inr ⟨⟨map, rfl⟩, rfl⟩)).calls, ↓(inverted _).calls, ↓(noted_place _).calls, ↓(noted_kept _).calls]
    onward constant_id_is _ (by exact hide_sees) hx
    rintro _ _ ⟨rfl, rfl⟩
    straight []
    onward truths_has depth id _ (by exact mapped)
    rintro _ _ ⟨rfl, has, rfl, -⟩
    cases has
    case' true =>
      straight [↓(inverted _).calls]
      have since := Since.here h
    case' false =>
      straight [↓(inverted _).calls, fields, Site.fields, List.lookup, named, ↓(noted_place _).calls, ↓(noted_kept _).calls]
      onward constant_id_is _ (by exact hide_sees) hx
      rintro _ _ ⟨rfl, rfl⟩
      straight []
      onward note_is depth (.truth false) id _ (by exact h) named
      rintro _ _ ⟨types1, objects1, rfl, since, -⟩
      straight []
  all_goals
    have hx := hx.seen since.sees
    have there := since.sees there (by nofun)
    obtain ⟨own_at, rfl, own_there⟩ := listed.seen since.sees
    have typed := typed.seen since.sees
    onward constant_levels_is _ (by exact hide_sees) hx
    rintro _ _ ⟨rfl, given, rfl, given_there⟩
    straight []
    refine (levels_count (hide_sees given_there (by nofun)) _ (by rfl) _).mpr ?_
    straight [part_is (hide_sees there (by nofun)), List.lookup]
    refine (text_list_count _ (by exact hide_sees own_there (by nofun)) _).mpr ?_
    straight [↓(differs _ _).calls]
    refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun long => ?_⟩
    have long : levels.length = declared.levels.length := Int.ofNat.inj (by simpa using long)
    straight [↓(walks _).calls]
    refine (levels_count (hide_sees given_there (by nofun)) _ (by rfl) _).mpr ?_
    refine ⟨_, rfl, Meets.times (fun done now => ∃ types' objects', (∀ level ∈ levels.take done, ∀ name ∈ level.parameters, name ∈ s.names) ∧ Since world _ s _ types' objects' ∧ now.objects = objects' ∧ now.globals = state.globals ∧ now.world = state.world ∧
      now.read (stating% "held·") = some (.object given) ∧ now.read (stating% "levels") = some (.object given) ∧ now.read (stating% "c") = some (.object s.checker) ∧ now.read (stating% "t") = some x ∧ now.read (stating% "d") = some (.object address)) (levels.map Level.held).length rfl ?_
      ⟨_, _, by simp, .here since.stands, rfl, rfl, rfl, by reads, by reads, by reads, by reads, by reads⟩ ?_⟩
    · rintro done ⟨locals, _, _, _⟩ within ⟨types2, objects2, owned, since2, rfl, rfl, rfl, held_is, levels_is, c_is, t_is, d_is⟩
      have low : done < levels.length := by simpa using within
      turning [held_is, levels_is, c_is, t_is, d_is]
      refine (levels_item (item := levels[done].held) (by simp [low]) (hide_sees (since2.sees given_there (by nofun)) (by nofun)) _ (by rfl) _).mpr ?_
      turning [held_is, levels_is, c_is, t_is, d_is]
      onward levels_declared_comes depth (state := State.mk _ _ _ _) (by exact since2.stands)
      rintro _ _ ⟨types3, objects3, rfl, since3, own_level⟩
      turning []
      exact ⟨⟨fun level among => by
        rw [List.take_succ, List.getElem?_eq_getElem low] at among
        rcases List.mem_append.mp among with old | new
        · exact owned _ old
        · obtain rfl : level = levels[done] := by simpa using new
          exact own_level, _, _, since2.then since3, rfl, by carried held_is, by carried levels_is, by carried c_is, by carried t_is, by carried d_is⟩, by simp [State.read, State.write, lookup_replaced, limitOf]⟩
    · rintro ⟨locals, _, _, _⟩ ⟨types2, objects2, owned, since2, rfl, rfl, rfl, held_is, levels_is, c_is, t_is, d_is⟩
      have there := part_is (hide_sees (since2.sees there (by nofun)) (by nofun))
      turning [levels_is, c_is, t_is, d_is, there, List.lookup]
      onward levels_comes (names := declared.levels) (levels := levels) (state := State.mk _ _ _ _) (by exact since2.stands) long (by exact typed.seen since2.sees) (by exact ⟨_, rfl, since2.sees own_there (by nofun)⟩) (by exact ⟨_, rfl, since2.sees given_there (by nofun)⟩)
      rintro z _ ⟨types3, objects3, rfl, since3, hz⟩
      turning [levels_is, c_is, t_is, d_is]
      have hx := hx.seen (since2.then since3).sees
      have fits : Fit world types3 0 (.constant id levels) := fun other is => by cases known.symm.trans is; exact long
      ending concluded_comes (state := State.mk _ _ _ _) (by exact since3.stands) (by exact hx) (by exact hz) (.constant known long) fits (((whole.types _ _ known).anywhere types3).given _ _)
        fun name among => by obtain ⟨level, at_, named⟩ := List.mem_flatMap.mp among; exact owned level (by rw [List.length_map, List.take_length]; exact at_) name named
      rintro value _ ⟨types4, objects4, rfl, since4, judged⟩
      exact ⟨types4, _, rfl, since.then (since2.then (since3.then since4)), judged⟩
rests_on constant_rule_comes
end Language.Kernel
