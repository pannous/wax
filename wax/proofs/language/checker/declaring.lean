/- A declaration checked and let in: what the kernel asks of it is what the rules ask. -/
import knotted
import growing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World}

theorem budget_is : Gives exported (key% "STEP_BUDGET () -> int") [] (.int 10000000) := by word_does []
theorem memory_makes (kept : Value) (state : State) (post : Post) : Calls exported (key% "Memory (map<int, list<Kept>>) -> Memory") [kept] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Memory" [("kept", kept)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
theorem checker_makes (a b c d e f g h i j k l m : Value) (state : State) (post : Post) :
    Calls exported (key% "Checker (Environment, list<text>, list<Hypothesis>, (Term) -> Term, int, int, int, Memory, Memory, list<Checked>, map<int, list<int>>, map<int, bool>?, bool) -> Checker") [a, b, c, d, e, f, g, h, i, j, k, l, m] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Checker" [("environment", a), ("levels", b), ("hypotheses", c), ("filled_in", d), ("steps", e), ("budget", f), ("depth", g), ("heads", h), ("equalities", i), ("judgements", j), ("judged", k), ("named", l), ("by_equations", m)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
theorem refusal_word : Gives exported (key% "REFUSED () -> text") [] (.text "refused by ") := by word_does []
theorem open_word : Gives exported (key% "NOT_CLOSED () -> text") [] (.text "not closed") := by word_does []
theorem text_is (said : String) : Gives exported (key% "text (text) -> text") [.text said] (.text said) := by word_does []
theorem refusal_is (why said : String) : Gives exported (key% "refusal_text (text, text) -> text") [.text why, .text said] (.text ("refused by " ++ why ++ ": " ++ said)) := by word_does [↓refusal_word.calls, ↓(texts_joined _ _).calls]
/-- What is refused comes to no value. -/
theorem refused_right (why said : String) (state : State) (gives : Value → State → Prop) : Calls exported (key% "refused (text, text) -> never") [.text why, .text said] state (Right gives) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(refusal_is _ _).calls]
  ending raises _ _
  exact fun _ _ is => is.elim

/-! ### A checker of its own -/

/-- What all the checks of a run share stands ready: the environment, whose own places are these, tells of the world, and the constants kept once are kept. -/
structure Ready (world : World) (own : Nat → Bool) (environment : Value) (shared : List (String × Value)) (objects : List Object) : Prop where
  stand : ∀ address, own address = true → ∃ object, objects[address]? = some object ∧ object ≠ .hidden
  tells : Tells world (rolled own objects) (hide own objects) environment
  rows : ∃ rows, shared.lookup (shared% "TEXT_ROWS" ∈ "row_step (Checker, text, list<Term>) -> Term?") = some rows ∧ TextRows (hide own objects) rows
  constants : Constants (hide own objects) shared
theorem Ready.old {own : Nat → Bool} {environment : Value} {shared : List (String × Value)} {objects : List Object} (h : Ready world own environment shared objects) : ∀ address, own address = true → address < objects.length :=
  fun address is => let ⟨_, there, _⟩ := h.stand address is; (List.getElem?_eq_some_iff.mp there).1
/-- Where nothing is kept apart the environment stands among all else. -/
theorem Ready.plain {own : Nat → Bool} {environment : Value} {shared : List (String × Value)} {objects : List Object} (h : Ready world own environment shared objects) : Ready world (fun _ => false) environment shared objects := by
  refine ⟨nofun, ?_, h.rows.imp fun _ is => ⟨is.1, by rw [hide_none]; exact is.2.seen hide_sees⟩, by rw [hide_none]; exact h.constants.seen hide_sees⟩
  obtain ⟨address, fields, log, items, rfl, there, log_is, listed, each, speaks, map, keys, values, places, map_is, mapped⟩ := h.tells
  have back : ∀ objects', Shows (rolled (fun _ => false) objects) objects objects' → Shows (rolled own objects) (hide own objects) objects' := fun _ shows => ⟨Sees.then hide_sees shows.sees, fun one among => by
    obtain ⟨object, there, shown⟩ := h.stand _ (rolled_is among).1
    have is := (rolled_is among).2
    rw [is] at there; cases there
    exact shows.sees is shown⟩
  rw [hide_none]
  exact ⟨address, fields, log, items, rfl, fun _ shows => there _ (back _ shows), log_is, fun _ shows => listed _ (back _ shows), fun id value high is => let ⟨declared, known, says, founds⟩ := each id value high is; ⟨declared, known, says.seen hide_sees, founds.seen hide_sees⟩, speaks.seen hide_sees back,
    map, keys, values, places, map_is, fun _ shows => mapped _ (back _ shows)⟩
theorem Ready.more {own : Nat → Bool} {environment : Value} {shared : List (String × Value)} {objects : List Object} (h : Ready world own environment shared objects) (more : List Object) : Ready world own environment shared (objects ++ more) :=
  have sees : Sees _ _ := hide_grows h.old more
  ⟨fun address is => let ⟨object, there, shown⟩ := h.stand address is; ⟨object, (List.getElem?_append_left (h.old address is)).trans there, shown⟩, by rw [rolled_more h.old]; exact h.tells.seen sees, h.rows.imp fun _ is => ⟨is.1, is.2.seen sees⟩, h.constants.seen sees⟩

/-- The objects of a checker made new: nothing supposed, nothing kept. -/
def beginning (environment levels : Value) (at_ : Nat) : List Object :=
  let empty (kind : String) (first : Nat) : List Object := [.list [], .list [], .list [], .record kind [("keys", .object first), ("values", .object (first + 1)), ("slots", .object (first + 2))]]
  let memory (first : Nat) : List Object := empty "map<int, list<Kept>>" first ++ [.record "Memory" [("kept", .object (first + 3))]]
  [.list []] ++ memory (at_ + 1) ++ memory (at_ + 6) ++ [.list []] ++ empty "map<int, list<int>>" (at_ + 12) ++
    [.record "Checker" [("environment", environment), ("levels", levels), ("hypotheses", .object at_), ("filled_in", .function (key% "λ (fn λ, Term) -> Term" ∈ "checker (Environment, list<text>) -> Checker") []), ("steps", .int 0), ("budget", .int 10000000), ("depth", .int 0),
      ("heads", .object (at_ + 5)), ("equalities", .object (at_ + 10)), ("judgements", .object (at_ + 11)), ("judged", .object (at_ + 15)), ("named", .nothing), ("by_equations", .truth false)]]
def beginner (outside : List (Nat × Object)) (environment levels : Value) (names : List String) (shared : List (String × Value)) (at_ : Nat) : Site :=
  { checker := at_ + 16, environment, levels, names, hypotheses := at_, judgements := at_ + 11, headsAt := at_ + 5, headsMap := at_ + 4, heads := (at_ + 1, at_ + 2, at_ + 3), equalitiesAt := at_ + 10, equalitiesMap := at_ + 9,
    equalities := (at_ + 6, at_ + 7, at_ + 8), judgedMap := at_ + 15, judged := (at_ + 12, at_ + 13, at_ + 14), named := none, shared, outside }
theorem beginner_owns {names : List String} {outside : List (Nat × Object)} {environment levels : Value} {shared : List (String × Value)} {at_ : Nat} : (beginner outside environment levels names shared at_).owned = [at_ + 16, at_, at_ + 11, at_ + 1, at_ + 2, at_ + 3, at_ + 6, at_ + 7, at_ + 8, at_ + 12, at_ + 13, at_ + 14] ++ outside.map (·.1) := by
  simp [Site.owned, Site.naming, beginner]
theorem beginner_sees {names : List String} {own : Nat → Bool} {environment levels : Value} {shared : List (String × Value)} {objects more : List Object} : Sees (hide own objects) ((beginner (rolled own objects) environment levels names shared objects.length).seen (objects ++ more)) := by
  intro address object there shown
  obtain ⟨free, there⟩ := hidden_at there shown
  have low := (List.getElem?_eq_some_iff.mp there).1
  refine shown_at ((List.getElem?_append_left low).trans there) ?_
  rw [← Bool.not_eq_true, Site.own_is, beginner_owns, List.mem_append]
  rintro (is | is)
  · simp at is; omega
  · obtain ⟨one, among, rfl⟩ := List.mem_map.mp is
    rw [(rolled_is among).1] at free; cases free
theorem beginner_stands {own : Nat → Bool} {environment levels : Value} {shared : List (String × Value)} {objects : List Object} {names : List String} (ready : Ready world own environment shared objects) {site : Site}
    (site_is : site = beginner (rolled own objects) environment levels names shared objects.length) (named : Items (site.seen (objects ++ beginning environment levels objects.length)) (names.map .text) levels) : Stands world [] site (objects ++ beginning environment levels objects.length) := by
  subst site_is
  have sees : Sees (hide own objects) ((beginner (rolled own objects) environment levels names shared objects.length).seen (objects ++ beginning environment levels objects.length)) := beginner_sees
  have fresh : ∀ k, (objects ++ beginning environment levels objects.length)[objects.length + k]? = (beginning environment levels objects.length)[k]? := fun k => by rw [List.getElem?_append_right (by omega)]; congr 1; omega
  have first := fresh 0
  have unowned : ∀ k ∈ [4, 5, 9, 10, 15], (beginner (rolled own objects) environment levels names shared objects.length).own (objects.length + k) = false := by
    intro k among; rw [← Bool.not_eq_true, Site.own_is, beginner_owns, List.mem_append]
    rintro (is | is)
    · simp at is among; omega
    · obtain ⟨one, among, is⟩ := List.mem_map.mp is
      have := ready.old _ (rolled_is among).1; omega
  have still : ∀ k ∈ [4, 5, 9, 10, 15], ((beginner (rolled own objects) environment levels names shared objects.length).seen (objects ++ beginning environment levels objects.length))[objects.length + k]? = (beginning environment levels objects.length)[k]? := by
    intro k among
    simp only [Site.seen, hide, List.getElem?_mapIdx, fresh, unowned k among]
    simp
  have empty : ∀ (kind : String) k, k + 3 < 17 → (beginning environment levels objects.length)[k]? = some (.list []) → (beginning environment levels objects.length)[k + 1]? = some (.list []) → (beginning environment levels objects.length)[k + 2]? = some (.list []) →
      (beginning environment levels objects.length)[k + 3]? = some (.record kind [("keys", .object (objects.length + k)), ("values", .object (objects.length + (k + 1))), ("slots", .object (objects.length + (k + 2)))]) →
      MapOf kind (objects ++ beginning environment levels objects.length) [] [] (objects.length + (k + 3)) (objects.length + k, objects.length + (k + 1), objects.length + (k + 2)) := by
    intro kind k _ a b c d
    exact ⟨by rw [fresh, d], by rw [fresh, a]; rfl, by rw [fresh, b], ⟨[], Slots.none, by rw [fresh, c]⟩, by simp, by simp, by simp, rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ready.tells.seen sees, ready.rows.imp fun _ is => ⟨is.1, is.2.seen sees⟩, ready.constants.seen sees, named⟩
  · rw [beginner_owns, List.nodup_append]
    refine ⟨by simp, rolled_apart, fun one among other among' => ?_⟩
    obtain ⟨two, inside, rfl⟩ := List.mem_map.mp among'
    have := ready.old _ (rolled_is inside).1
    simp at among; omega
  · rw [beginner_owns]; intro address among
    rcases List.mem_append.mp among with among | among
    · simp [beginning] at among ⊢; omega
    · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
      have := ready.old _ (rolled_is inside).1; simp; omega
  · intro map among
    have : map = objects.length + 4 ∨ map = objects.length + 9 ∨ map = objects.length + 15 := by simpa [Site.maps, beginner] using among
    rcases this with rfl | rfl | rfl <;> exact unowned _ (by simp)
  · exact ⟨0, 10000000, 0, _, fresh 16, fun _ => rfl⟩
  · exact ⟨⟨[], first, rfl, by simp⟩, by simp⟩
  · exact ⟨[], fresh 11, by simp⟩
  · exact ⟨still 5 (by simp), ⟨[], [], empty _ 1 (by omega) rfl rfl rfl rfl, by simp⟩, Site.own_is.mpr (by rw [beginner_owns]; simp [beginner]), Site.own_is.mpr (by rw [beginner_owns]; simp [beginner]), Site.own_is.mpr (by rw [beginner_owns]; simp [beginner])⟩
  · exact ⟨still 10 (by simp), ⟨[], [], empty _ 6 (by omega) rfl rfl rfl rfl, by simp⟩, Site.own_is.mpr (by rw [beginner_owns]; simp [beginner]), Site.own_is.mpr (by rw [beginner_owns]; simp [beginner]), Site.own_is.mpr (by rw [beginner_owns]; simp [beginner])⟩
  · exact ⟨[], [], empty _ 12 (by omega) rfl rfl rfl rfl, by simp⟩
  · exact ⟨trivial, fun one among => have is := (rolled_is among).2; (List.getElem?_append_left (List.getElem?_eq_some_iff.mp is).1).trans is⟩
/-- What a check of a declaration begins with: a checker of its own, beside all that was; the environment's own places stand outside it. -/
theorem checker_comes {own : Nat → Bool} {environment levels : Value} {names : List String} {state : State} (ready : Ready world own environment state.globals state.objects) (named : Items (hide own state.objects) (names.map .text) levels) :
    Calls exported (key% "checker (Environment, list<text>) -> Checker") [environment, levels] state (Right fun value after => ∃ (s : Site) (more : List Object), value = .object s.checker ∧ s.environment = environment ∧ s.names = names ∧ s.shared = state.globals ∧
      after = { state with objects := state.objects ++ more } ∧ Stands world [] s after.objects ∧ Sees (hide own state.objects) (s.seen after.objects) ∧ ∀ address object, own address = true → state.objects[address]? = some object → (address, object) ∈ s.outside) := by
  obtain ⟨address, rfl, there⟩ := named
  have there := hide_sees there (by nofun)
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
  generalize made : _ ++ [Object.record "Checker" _] = objects
  have made : objects = state.objects ++ more ++ beginning environment (.object out) (state.objects ++ more).length := by
    rw [← made]; simp only [beginning, List.length_append, List.append_assoc, List.cons_append, List.nil_append]
  have grown := ready.more more
  generalize site_is : beginner (rolled own (state.objects ++ more)) environment (.object out) names state.globals (state.objects ++ more).length = s
  have sees : Sees (hide own (state.objects ++ more)) (s.seen objects) := by rw [← site_is, made]; exact beginner_sees
  have apart : own out = false := by cases is : own out with | false => rfl | true => have := ready.old out is; simp only at high; omega
  have stands : Stands world [] s objects := by
    subst made
    exact beginner_stands (shared := state.globals) (levels := .object out) grown site_is.symm ⟨out, rfl, sees (shown_at listed apart) (by nofun)⟩
  refine ⟨s, by rw [← site_is]; simp [beginner], by rw [← site_is]; rfl, by rw [← site_is]; rfl, by rw [← site_is]; rfl, ⟨more ++ beginning environment (.object out) (state.objects ++ more).length, by rw [made, List.append_assoc]⟩, stands, Sees.then (hide_grows ready.old more) sees, fun address object is there => ?_⟩
  rw [← site_is]
  exact rolled_has is (kept more there)

/-! ### Closed terms -/

theorem closed_known {term : Term} (h : term.holdsFree = false) : term.Known [] := by
  intro id among
  exfalso
  induction term with
  | free => simp [Term.holdsFree] at h
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => simp only [Term.holdsFree, Bool.or_eq_false_iff] at h; simp only [Term.frees, List.mem_append] at among; exact among.elim (ih h.1) (jh h.2)
  | letIn _ _ _ ih jh kh => simp only [Term.holdsFree, Bool.or_eq_false_iff] at h; simp only [Term.frees, List.mem_append] at among; exact among.elim (·.elim (ih h.1.1) (jh h.1.2)) (kh h.2)
  | projection _ _ _ ih => exact ih h among
  | _ => simp [Term.frees] at among
/-- Past `closed` a term has no variable bound nowhere. -/
theorem closed_is {term : Term} {x : Value} (name : String) (state : State) (hx : Held state.objects term x) :
    Calls exported (key% "closed (Term, text) -> ø") [x, .text name] state (Right fun _ after => after = state ∧ term.loose = 0 ∧ term.holdsFree = false) := by
  obtain ⟨hash, parts⟩ := hx.parts
  have reads := fun locals => parts (State.mk locals state.globals state.objects state.world) rfl
  have never := fun said now => refused_right "not closed" said now fun _ _ => False
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  by_cases low : 0 < term.loose
  · straight [(reads _).2.1, (reads _).2.2.1, ↓(above _ _).calls, ↓open_word.calls, ↓(text_is _).calls, ↓(texts_joined _ _).calls, low]
    onward never _ _
    exact fun _ _ is => is.elim
  cases free : term.holdsFree
  · straight [(reads _).2.1, (reads _).2.2.1, ↓(above _ _).calls, ↓open_word.calls, ↓(text_is _).calls, ↓(texts_joined _ _).calls, low, free]
    omega
  · straight [(reads _).2.1, (reads _).2.2.1, ↓(above _ _).calls, ↓open_word.calls, ↓(text_is _).calls, ↓(texts_joined _ _).calls, low, free]
    onward never _ _
    exact fun _ _ is => is.elim
rests_on checker_comes
rests_on closed_is
end Language.Kernel
