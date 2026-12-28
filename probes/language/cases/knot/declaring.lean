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

/-- What all the checks of a run share stands ready: the environment tells of the world, and the constants kept once are kept. -/
structure Ready (world : World) (environment : Value) (shared : List (String × Value)) (objects : List Object) : Prop where
  tells : Tells world objects environment
  rows : ∃ rows, shared.lookup (shared% "TEXT_ROWS" ∈ "row_step (Checker, text, list<Term>) -> Term?") = some rows ∧ TextRows objects rows
  constants : Constants objects shared
theorem Ready.seen {environment : Value} {shared : List (String × Value)} {objects others : List Object} (h : Ready world environment shared objects) (sees : Sees objects others) : Ready world environment shared others :=
  ⟨h.tells.seen sees, h.rows.imp fun _ is => ⟨is.1, is.2.seen sees⟩, h.constants.seen sees⟩

/-- The objects of a checker made new: nothing supposed, nothing kept. -/
def beginning (environment levels : Value) (at_ : Nat) : List Object :=
  let empty (kind : String) (first : Nat) : List Object := [.list [], .list [], .list [], .record kind [("keys", .object first), ("values", .object (first + 1)), ("slots", .object (first + 2))]]
  let memory (first : Nat) : List Object := empty "map<int, list<Kept>>" first ++ [.record "Memory" [("kept", .object (first + 3))]]
  [.list []] ++ memory (at_ + 1) ++ memory (at_ + 6) ++ [.list []] ++ empty "map<int, list<int>>" (at_ + 12) ++
    [.record "Checker" [("environment", environment), ("levels", levels), ("hypotheses", .object at_), ("filled_in", .function (key% "λ (fn λ, Term) -> Term" ∈ "checker (Environment, list<text>) -> Checker") []), ("steps", .int 0), ("budget", .int 10000000), ("depth", .int 0),
      ("heads", .object (at_ + 5)), ("equalities", .object (at_ + 10)), ("judgements", .object (at_ + 11)), ("judged", .object (at_ + 15)), ("named", .nothing), ("by_equations", .truth false)]]
def beginner (environment levels : Value) (shared : List (String × Value)) (at_ : Nat) : Site :=
  { checker := at_ + 16, environment, levels, hypotheses := at_, judgements := at_ + 11, headsAt := at_ + 5, headsMap := at_ + 4, heads := (at_ + 1, at_ + 2, at_ + 3), equalitiesAt := at_ + 10, equalitiesMap := at_ + 9,
    equalities := (at_ + 6, at_ + 7, at_ + 8), judgedMap := at_ + 15, judged := (at_ + 12, at_ + 13, at_ + 14), named := none, shared }
theorem beginner_owns {environment levels : Value} {shared : List (String × Value)} {at_ : Nat} : (beginner environment levels shared at_).owned = [at_ + 16, at_, at_ + 11, at_ + 1, at_ + 2, at_ + 3, at_ + 6, at_ + 7, at_ + 8, at_ + 12, at_ + 13, at_ + 14] := rfl
theorem beginner_sees {environment levels : Value} {shared : List (String × Value)} {objects more : List Object} : Sees objects ((beginner environment levels shared objects.length).seen (objects ++ more)) := by
  intro address object there _
  have low := (List.getElem?_eq_some_iff.mp there).1
  have unowned : (beginner environment levels shared objects.length).own address = false := by
    rw [← Bool.not_eq_true, Site.own_is, beginner_owns]; intro is; simp at is; omega
  simp only [Site.seen, hide, List.getElem?_mapIdx, List.getElem?_append_left low, there, unowned]
  rfl
theorem beginner_stands {environment levels : Value} {shared : List (String × Value)} {objects : List Object} {names : List String} (ready : Ready world environment shared objects) (named : Items objects (names.map .text) levels) :
    Stands world [] (beginner environment levels shared objects.length) (objects ++ beginning environment levels objects.length) := by
  have sees : Sees objects ((beginner environment levels shared objects.length).seen (objects ++ beginning environment levels objects.length)) := beginner_sees (environment := environment) (levels := levels) (shared := shared) (objects := objects) (more := beginning environment levels objects.length)
  have fresh : ∀ k, (objects ++ beginning environment levels objects.length)[objects.length + k]? = (beginning environment levels objects.length)[k]? := fun k => by rw [List.getElem?_append_right (by omega)]; congr 1; omega
  have first := fresh 0
  have unowned : ∀ k ∈ [4, 5, 9, 10, 15], (beginner environment levels shared objects.length).own (objects.length + k) = false := by
    intro k among; rw [← Bool.not_eq_true, Site.own_is, beginner_owns]; intro is; simp at is among; omega
  have still : ∀ k ∈ [4, 5, 9, 10, 15], ((beginner environment levels shared objects.length).seen (objects ++ beginning environment levels objects.length))[objects.length + k]? = (beginning environment levels objects.length)[k]? := by
    intro k among
    simp only [Site.seen, hide, List.getElem?_mapIdx, fresh, unowned k among]
    simp
  have empty : ∀ (kind : String) k, k + 3 < 17 → (beginning environment levels objects.length)[k]? = some (.list []) → (beginning environment levels objects.length)[k + 1]? = some (.list []) → (beginning environment levels objects.length)[k + 2]? = some (.list []) →
      (beginning environment levels objects.length)[k + 3]? = some (.record kind [("keys", .object (objects.length + k)), ("values", .object (objects.length + (k + 1))), ("slots", .object (objects.length + (k + 2)))]) →
      MapOf kind (objects ++ beginning environment levels objects.length) [] [] (objects.length + (k + 3)) (objects.length + k, objects.length + (k + 1), objects.length + (k + 2)) := by
    intro kind k _ a b c d
    exact ⟨by rw [fresh, d], by rw [fresh, a]; rfl, by rw [fresh, b], ⟨[], Slots.none, by rw [fresh, c]⟩, by simp, by simp, by simp, rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (ready.seen sees).tells, (ready.seen sees).rows, (ready.seen sees).constants, names, named.seen sees⟩
  · rw [beginner_owns]; simp
  · rw [beginner_owns]; intro address among; simp [beginning] at among ⊢; omega
  · intro map among
    have : map = objects.length + 4 ∨ map = objects.length + 9 ∨ map = objects.length + 15 := by simpa [Site.maps, beginner] using among
    rcases this with rfl | rfl | rfl <;> exact unowned _ (by simp)
  · exact ⟨0, 10000000, 0, _, fresh 16, fun _ => rfl⟩
  · exact ⟨⟨[], first, rfl, by simp⟩, by simp⟩
  · exact ⟨[], fresh 11, by simp⟩
  · exact ⟨still 5 (by simp), ⟨[], [], empty _ 1 (by omega) rfl rfl rfl rfl, by simp⟩, Site.own_is.mpr (by rw [beginner_owns]; simp [beginner]), Site.own_is.mpr (by rw [beginner_owns]; simp [beginner]), Site.own_is.mpr (by rw [beginner_owns]; simp [beginner])⟩
  · exact ⟨still 10 (by simp), ⟨[], [], empty _ 6 (by omega) rfl rfl rfl rfl, by simp⟩, Site.own_is.mpr (by rw [beginner_owns]; simp [beginner]), Site.own_is.mpr (by rw [beginner_owns]; simp [beginner]), Site.own_is.mpr (by rw [beginner_owns]; simp [beginner])⟩
  · exact ⟨[], [], empty _ 12 (by omega) rfl rfl rfl rfl, by simp⟩
  · trivial
/-- What a check of a declaration begins with: a checker of its own, beside all that was. -/
theorem checker_comes {environment levels : Value} {names : List String} {state : State} (ready : Ready world environment state.globals state.objects) (named : Items state.objects (names.map .text) levels) :
    Calls exported (key% "checker (Environment, list<text>) -> Checker") [environment, levels] state (Right fun value after => ∃ (s : Site) (more : List Object), value = .object s.checker ∧ s.environment = environment ∧ s.shared = state.globals ∧
      after = { state with objects := state.objects ++ more } ∧ Stands world [] s after.objects ∧ Sees state.objects (s.seen after.objects)) := by
  obtain ⟨address, rfl, there⟩ := named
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
  have ready := ready.seen (Sees.more more)
  have stands := beginner_stands (shared := state.globals) ready ⟨out, rfl, listed⟩
  have sees : Sees (state.objects ++ more) ((beginner environment (.object out) state.globals (state.objects ++ more).length).seen (state.objects ++ more ++ beginning environment (.object out) (state.objects ++ more).length)) := beginner_sees
  rw [← made] at stands sees
  exact ⟨beginner environment (.object out) state.globals (state.objects ++ more).length, by simp [beginner], rfl, rfl, ⟨_, by rw [made, List.append_assoc]⟩, stands, Sees.then (Sees.more more) sees⟩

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
