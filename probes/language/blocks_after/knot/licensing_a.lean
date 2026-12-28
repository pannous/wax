import parameters
import enrolled
import followed
import texting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {r : Roll}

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

theorem Fact.shown {seen objects : List Object} {p : Part} (h : Fact world seen objects r p) : ∀ address ∈ r.places p, ∃ object, objects[address]? = some object ∧ object ≠ .hidden := by
  have spreads : ∀ {κ : Type} [Keyed κ] {kind : String} {keys : List κ} {values : List Value} {m : MapPlaces}, MapOf kind objects keys values m.1 m.2 → ∀ address ∈ spread m, ∃ object, objects[address]? = some object ∧ object ≠ .hidden := by
    rintro κ _ kind keys values m ⟨a, b, c, ⟨slots, _, d⟩, _⟩ address among
    simp only [spread, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl
    · exact ⟨_, a, by nofun⟩
    · exact ⟨_, b, by nofun⟩
    · exact ⟨_, c, by nofun⟩
    · exact ⟨_, d, by nofun⟩
  intro address among
  cases p
  case record => obtain ⟨fields, there, _⟩ := h; simp only [Roll.places, List.mem_singleton] at among; subst among; exact ⟨_, there, by nofun⟩
  case log => obtain ⟨items, there, _⟩ := h; simp only [Roll.places, List.mem_singleton] at among; subst among; exact ⟨_, there, by nofun⟩
  case kept => obtain ⟨items, there⟩ := h; simp only [Roll.places, List.mem_singleton] at among; subst among; exact ⟨_, there, by nofun⟩
  case taken => obtain ⟨_, _, mapped⟩ := h; exact spreads (m := r.taken) mapped _ among
  case promised => obtain ⟨_, _, mapped, _⟩ := h; exact spreads (m := r.promised) mapped _ among
  case ids => obtain ⟨_, _, mapped, _⟩ := h; exact spreads (m := r.ids) mapped _ among
  case outer => obtain ⟨_, _, mapped, _⟩ := h; exact spreads (m := r.outer) mapped _ among
  case core => obtain ⟨_, _, mapped, _⟩ := h; exact spreads (m := r.core) mapped _ among
  case axioms => obtain ⟨_, _, mapped, _⟩ := h; exact spreads (m := r.axioms) mapped _ among
/-! ### Level parameters named once -/

/-- A variable read does not ask what else the state holds. -/
theorem read_onto {state : State} {globals : List (String × Value)} {objects : List Object} {world : Language.Host.World} {key : String} : (State.mk state.locals globals objects world).read key = state.read key := rfl
theorem there_of {α : Type} {found : Option α} {value : α} {next : α → Prop} (is : found = some value) (goes : next value) : There found next := by subst is; exact goes
/-- What stood before two additions stands after them. -/
theorem later_still {objects more others : List Object} {address : Nat} {object : Object} (there : objects[address]? = some object) : (objects ++ more ++ others)[address]? = some object := kept _ (kept _ there)
/-- The first names of a list. -/
theorem names_taken {names : List String} {address : Nat} {count : Int} (low : 0 ≤ count) (fits : count ≤ names.length) (state : State) (there : state.objects[address]? = some (.list (names.map .text))) :
    Calls exported (key% "take (list<text>, int) -> list<text>") [.object address, .int count] state (Right fun value after => ∃ more, after = { state with objects := state.objects ++ more } ∧ Items after.objects ((names.take count.toNat).map .text) value) := by
  have ends (now : State) (range : Nat) (at_ : now.objects[address]? = some (.list (names.map .text))) (is : now.objects[range]? = some (.record "Range" [("from", .int 0), ("last", .int (count - 1))])) (post : Post) :
      Calls exported (key% "slice_end (list<text>, Range) -> int") [.object address, .object range] now post ↔ post (.value (.int count)) now := by
    have counts := fun locals post => text_list_count (State.mk locals now.globals now.objects now.world) at_ post
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    have less : count - 1 < (names.length : Int) := by omega
    straight [part_is is, ↓counts, ↓(below _ _).calls, ↓(added _ _).calls, List.lookup, less]
  have slices (now : State) (range : Nat) (at_ : now.objects[address]? = some (.list (names.map .text))) (is : now.objects[range]? = some (.record "Range" [("from", .int 0), ("last", .int (count - 1))])) :
      Calls exported (key% "slice (list<text>, Range) -> list<text>") [.object address, .object range] now (Right fun value after => value = .object now.objects.length ∧ after = { now with objects := now.objects ++ [.list ((names.map .text).take count.toNat)] }) := by
    have ends := fun locals post => ends (State.mk locals now.globals now.objects now.world) range at_ is post
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is is, List.lookup, ↓ends, ↓(subtracted _ _).calls, slice_operates at_ low (by simpa using fits)]
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(subtracted _ _).calls]
  refine (range_makes _ _ _ _).mpr ?_
  straight []
  refine Calls.ends_so (slices _ _ (by exact kept _ there) (by simp)) ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨_, by simp only [List.append_assoc]; rfl, _, rfl, by simp [List.map_take]⟩
/-- Past `levels_distinct` no level parameter is named twice. -/
theorem levels_distinct_is {names : List String} {levels : Value} (state : State) (named : Items state.objects (names.map .text) levels) :
    Calls exported (key% "levels_distinct (list<text>) -> ø") [levels] state (Right fun _ after => (∃ more, after = { state with objects := state.objects ++ more }) ∧ names.Nodup) := by
  obtain ⟨address, rfl, there⟩ := named
  have parameter : Gives exported (key% "LEVEL_PARAMETER () -> text") [] (.text "level parameter") := by word_does []
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  refine (text_list_count _ (by exact there) _).mpr ?_
  straight [↓(added _ _).calls, ↓(subtracted _ _).calls]
  refine Meets.each (fun done now => now.read (variable% "levels" ∈ "levels_distinct (list<text>) -> ø") = some (.object address) ∧ now.read (variable% "first·" ∈ "levels_distinct (list<text>) -> ø") = some (.int 1) ∧ now.globals = state.globals ∧ now.world = state.world ∧
    (∃ more, now.objects = state.objects ++ more) ∧ (names.take done).Nodup) names.length (by simp) ?round ⟨by reads, by reads, rfl, rfl, ⟨[], by simp [State.counting, State.write]⟩, by simp⟩ ?finish
  case round =>
    rintro done ⟨locals, _, _, _⟩ within ⟨levels_is, first_is, rfl, rfl, ⟨more, rfl⟩, single⟩
    turning [levels_is, first_is, ↓(added _ _).calls, ↓(subtracted _ _).calls]
    onward names_taken (names := names) (by omega) (by omega) _ (by exact kept _ there)
    rintro before _ ⟨extra, rfl, before_is⟩
    turning [read_onto, levels_is]
    have named (item : Value) (item_is : 0 < 1 + ((done : Int) + 1) - 1 → (names.map Value.text)[(1 + ((done : Int) + 1) - 1 - 1).toNat]? = some item) : item = .text names[done] := by
      have item_is := item_is (by omega)
      rw [show ((1 + ((done : Int) + 1) - 1) - 1).toNat = done by omega, List.getElem?_map, List.getElem?_eq_getElem within] at item_is
      exact (Option.some.inj item_is).symm
    onward text_list_item _ _ (by exact later_still there)
    rintro item _ ⟨rfl, _, item_is⟩
    obtain rfl := named _ item_is
    turning []
    refine (text_contained _ _ (by exact before_is) _).mpr ?_
    turning [↓parameter.calls, read_onto, levels_is, first_is, limitOf]
    refine ⟨fun _ => ?_, fun absent => ?_⟩
    · onward text_list_item _ _ (by exact later_still there)
      rintro item _ ⟨rfl, _, item_is⟩
      obtain rfl := named _ item_is
      turning [↓(text_is _).calls, ↓(texts_joined _ _).calls]
      exact (refused_right _ _ _ fun _ _ => False).go (by easily) fun _ _ no => no.elim
    · rw [List.take_succ_eq_append_getElem within]
      refine ⟨⟨more ++ extra, by simp⟩, List.nodup_append.mpr ⟨single, List.pairwise_singleton _ _, ?_⟩⟩
      have absent : ¬ names[done] ∈ names.take done := by rwa [show (1 + ((done : Int) + 1)).toNat - 1 - 1 = done by omega] at absent
      rintro a among b (rfl | ⟨⟨⟩⟩) rfl
      exact absent among
  case finish =>
    rintro ⟨locals, _, _, _⟩ ⟨levels_is, first_is, rfl, rfl, ⟨more, rfl⟩, single⟩
    turning []
    exact by simpa using single
rests_on levels_distinct_is

/-! ### What a declaration offers -/

/-- A kind of declaration that is checked by itself, what a constant of it computes by, whether it is a law, and the value it gives. -/
inductive Offered (objects : List Object) : Value → Kind → Bool → Option Term → Prop
  | postulate : Offered objects (.case (case% "Axiom") []) .postulate false none
  | definition : Held objects value x → Offered objects (.case (case% "Defined") [x]) (.value value) false (some value)
  | law : Held objects value x → Offered objects (.case (case% "Theorem") [x]) (.value value) true (some value)
  | opaque : Held objects value x → Offered objects (.case (case% "Opaque") [x]) .opaque false (some value)
  | joined : Offered objects (.case (case% "Row") [.text "text.join"]) (.texts .joined) false none
  | compared : Offered objects (.case (case% "Row") [.text "text.equal"]) (.texts .equal) false none
  | row (operation : String) : operation ≠ "text.join" → operation ≠ "text.equal" → Offered objects (.case (case% "Row") [.text operation]) .postulate false none
variable {declared : Declared} {law : Bool} {offered : Option Term} {d : Value}
theorem Offered.seen {objects others : List Object} {kind : Value} {is : Kind} (sees : Sees objects others) (h : Offered objects kind is law offered) : Offered others kind is law offered := by
  cases h with
  | definition held => exact .definition (held.seen sees)
  | law held => exact .law (held.seen sees)
  | «opaque» held => exact .opaque (held.seen sees)
  | row operation one other => exact .row operation one other
  | _ => constructor
theorem Offered.named {objects : List Object} {kind : Value} {is : Kind} (h : Offered objects kind is law offered) : ∃ name parts, kind = .case name parts ∧ name ∈ [case% "Axiom", case% "Defined", case% "Theorem", case% "Opaque", case% "Row"] := by
  cases h <;> exact ⟨_, _, rfl, by simp⟩
theorem Offered.kinded {objects : List Object} {kind : Value} {is : Kind} (h : Offered objects kind is law offered) : Kinded objects kind is := by
  cases h with
  | definition held => exact .definition held
  | law held => exact .theorem_ held
  | row operation one other => exact .row operation one other
  | _ => constructor
/-- Those that unfold a constant see the value its declaration gives. -/
theorem Offered.direct {objects : List Object} {kind : Value} {is : Kind} (h : Offered objects kind is law offered) (good : Term → Prop) (all : ∀ value, offered = some value → good value) : Direct good is := by
  cases h with
  | definition | law => exact .value (all _ rfl)
  | _ => constructor
/-- The value is this declaration, a law or not, with this value given. -/
def Offers (objects : List Object) (declared : Declared) (law : Bool) (offered : Option Term) (d : Value) : Prop := ∃ address name levels type kind, d = .object address ∧
  objects[address]? = some (.record "Declaration" [("name", .text name), ("levels", levels), ("type", type), ("kind", kind)]) ∧ Items objects (declared.levels.map .text) levels ∧ Held objects declared.type type ∧ Offered objects kind declared.kind law offered
theorem Offers.declares {objects : List Object} (h : Offers objects declared law offered d) : Declares objects declared d :=
  let ⟨address, name, levels, type, kind, is, there, names, held, offers⟩ := h; ⟨address, name, levels, type, kind, is, there, names, held, offers.kinded⟩
theorem Offers.seen {objects others : List Object} (sees : Sees objects others) (h : Offers objects declared law offered d) : Offers others declared law offered d :=
  let ⟨address, name, levels, type, kind, is, there, names, held, offers⟩ := h; ⟨address, name, levels, type, kind, is, sees there (by nofun), names.seen sees, held.seen sees, offers.seen sees⟩
theorem Offers.founds {objects : List Object} (h : Offers objects declared law offered d) (id : Int) : Founds world objects id d := by
  obtain ⟨address, name, levels, type, kind, is, there, _, _, offers⟩ := h
  exact ⟨address, _, levels, type, kind, is, there, fun facts same => by subst same; obtain ⟨_, _, one, among⟩ := offers.named; cases one; simp at among⟩
/-- The value is the term a declaration gives, or nothing where it gives none. -/
def Given (objects : List Object) (offered : Option Term) (value : Value) : Prop := value = .nothing ∧ offered = none ∨ ∃ term address, offered = some term ∧ value = .object address ∧ Held objects term value
theorem Given.of {objects : List Object} {term : Term} {value : Value} (h : Held objects term value) : Given objects (some term) value := by
  obtain ⟨address, is⟩ := h.address; exact .inr ⟨term, address, rfl, is, h⟩
theorem value_given_is (state : State) (h : Offers state.objects declared law offered d) :
    Calls exported (key% "value_given (Declaration) -> Term?") [d] state (Right fun value after => after = state ∧ Given state.objects offered value) := by
  obtain ⟨address, name, levels, type, kind, rfl, there, _, _, offers⟩ := h
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  generalize declared.kind = is at offers
  cases offers with
  | definition held => straight [part_is there, List.lookup]; exact .of held
  | law held => straight [part_is there, List.lookup]; exact .of held
  | «opaque» held => straight [part_is there, List.lookup]; exact .of held
  | _ => straight [part_is there, List.lookup]; exact .inl ⟨rfl, rfl⟩
rests_on value_given_is
/-- The values of a list of two of which the last may be missing. -/
theorem both_compact {list address : Nat} {value : Value} (state : State) (there : state.objects[list]? = some (.list [.object address, value])) {rest : List Value} (is : value = .nothing ∧ rest = [] ∨ (∃ address, value = .object address) ∧ rest = [value]) :
    Calls exported (key% "compact (list<Term?>) -> list<Term>") [.object list] state (Right fun given after => given = .object state.objects.length ∧ after = { state with objects := state.objects ++ [.list (.object address :: rest)] }) := by
  have there_is (address : Nat) : Gives exported (key% "missing (Term?) -> bool") [.object address] (.truth false) := by word_does []
  have missing : Gives exported (key% "missing (Term?) -> bool") [.nothing] (.truth true) := by word_does []
  have walks (value : Value) : Gives exported (key% "walked (list<Term?>) -> list<Term?>") [value] value := by word_does []
  have counts : ∀ (now : State) (_ : now.objects[list]? = some (.list [.object address, value])) (post : Post), Calls exported (key% "# (list<Term?>) -> int") [.object list] now post ↔ post (.value (.int 2)) now := fun now there post => by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    straight [count_operates there]
  have items : ∀ (now : State) (_ : now.objects[list]? = some (.list [.object address, value])) (at_ : Nat), at_ < 2 → Calls exported (key% "# (list<Term?>, int) -> Term?") [.object list, .int (at_ + 1)] now (Right fun given after => after = now ∧ given = if at_ = 0 then .object address else value) := fun now there at_ low => by
    have counts := fun locals post => counts (State.mk locals now.globals now.objects now.world) there post
    refine Calls.of_does (function := _) (by known) (by rfl) ?_
    straight [↓(below _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls, ↓counts, item_operates there]
    refine ⟨fun low => absurd low (by omega), fun _ => item_right fun value inside is => ⟨rfl, ?_⟩⟩
    rcases at_ with _ | _ | _ <;> simp_all <;> omega
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(walks _).calls]
  refine (counts _ (by exact kept _ there) _).mpr ?_
  refine ⟨_, rfl, Meets.each (fun done now => now.read (variable% "held·" ∈ "compact (list<Term?>) -> list<Term>") = some (.object list) ∧ now.read (variable% "out" ∈ "compact (list<Term?>) -> list<Term>") = some (.object state.objects.length) ∧ now.globals = state.globals ∧ now.world = state.world ∧
    now.objects = state.objects ++ [.list (if done = 0 then [] else if done = 1 then [.object address] else .object address :: rest)]) 2 (by simp) ?round ⟨by reads, by reads, rfl, rfl, rfl⟩ ?finish⟩
  case round =>
    rintro done ⟨locals, _, _, _⟩ within ⟨held_is, out_is, rfl, rfl, rfl⟩
    turning [held_is, out_is]
    onward items _ (by exact kept _ there) done within
    rintro item _ ⟨rfl, rfl⟩
    rcases done with _ | _ | _
    · turning [↓(there_is _).calls, ↓(inverted _).calls]
      refine there_of out_is ?_
      onward term_list_add _ _ (by exact List.getElem?_concat_length)
      rintro _ _ rfl
      turning [State.listed, read_onto]
      exact ⟨⟨held_is, out_is⟩, by simp [limitOf]⟩
    · rcases is with ⟨rfl, rfl⟩ | ⟨⟨second, rfl⟩, rfl⟩
      · turning [↓missing.calls, ↓(inverted _).calls]
        exact ⟨⟨held_is, out_is⟩, by simp [limitOf]⟩
      · turning [↓(there_is _).calls, ↓(inverted _).calls]
        refine there_of out_is ?_
        onward term_list_add _ _ (by exact List.getElem?_concat_length)
        rintro _ _ rfl
        turning [State.listed, read_onto]
        exact ⟨⟨held_is, out_is⟩, by simp [limitOf]⟩
    · omega
  case finish =>
    rintro ⟨locals, _, _, _⟩ ⟨held_is, out_is, rfl, rfl, rfl⟩
    turning []
    exact there_of out_is rfl
rests_on both_compact

end Language.Kernel
