/- A form typed by its variables does as its type says, whatever its depth. -/
import typing
namespace Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {L : Lexicon} {World : Type} {G : Ground L World} {world world' : World} {beside : List (Nat × Object)} {globals : List (String × Value)} {objects others : List Object} {variables : List (String × Kind)} {gives : Kind} {lists lists' : List Filled} {state state' : State} {program : Program}

/-- A name stands once, so it is of one kind. -/
theorem one_kind {α : Type} {all : List (String × α)} (single : (all.map (·.1)).Nodup) {name : String} {one two : α} (a : (name, one) ∈ all) (b : (name, two) ∈ all) : one = two := by
  induction all with
  | nil => simp at a
  | cons first more ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at single
    rcases List.mem_cons.mp a with here | past <;> rcases List.mem_cons.mp b with here' | past'
    · exact (Prod.mk.inj (here.trans here'.symm)).2
    · subst here; exact absurd rfl (single.1 (name, two) past')
    · subst here'; exact absurd rfl (single.1 (name, one) past)
    · exact ih single.2 past past'

theorem Each.append {α β : Type} {is : α → β → Prop} {as as' : List α} {bs bs' : List β} (h : Each is as bs) (more : Each is as' bs') : Each is (as ++ as') (bs ++ bs') := by
  induction h with
  | nil => exact more
  | cons one _ ih => exact .cons one ih
theorem Is.widens {atom : String → Value → Prop} {one two : Ty} {value : Value} (h : Is L atom objects one value) (sub : Sub one two) : Is L atom objects two value := by
  induction sub with
  | any => exact .any _
  | never => cases h
  | natural => cases h with | natural n => exact .int _
  | optional => exact .present h
  | within _ ih => cases h with
    | missing => exact .missing
    | present h => exact .present (ih h)

theorem Inside.write {key : String} {kind : Kind} {value : Value} (h : Inside G variables world beside lists state) (single : (variables.map (·.1)).Nodup) (among : (key, kind) ∈ variables) (is : Has G world (G.shown world (opened lists ++ beside) state.objects) lists kind value) :
    Inside G variables world beside lists (state.write key value) :=
  ⟨h.fine, h.filled, fun name kind' among' value' there => by
    rw [State.write, lookup_replaced] at there
    split at there
    · next same => subst same; cases there; exact one_kind single among among' ▸ is
    · exact h.locals name kind' among' value' there⟩
theorem Inside.hold {held : List (String × Value)} {holds : List (String × Ty)} (single : (variables.map (·.1)).Nodup) (within : ∀ one ∈ holds, (one.1, Kind.plain one.2) ∈ variables) :
    ∀ {state : State}, Inside G variables world beside lists state → Each (fun one two => one.1 = two.1 ∧ G.is world (G.shown world (opened lists ++ beside) state.objects) one.2 two.2) holds held → Inside G variables world beside lists (state.hold held) ∧ (state.hold held).objects = state.objects := by
  intro state h each
  generalize is : state.objects = objects at each
  induction each generalizing state with
  | nil => exact ⟨h, is⟩
  | @cons one two _ _ same _ ih =>
    exact ih (fun one among => within one (List.mem_cons_of_mem _ among)) (h.write single (same.1 ▸ within one (List.mem_cons_self ..)) (by rw [is]; exact same.2)) is

/-! ### What patterns hold -/
theorem Asks.holds {pattern : Pattern} {of : Ty} {holds : List (String × Ty)} (h : Asks L pattern of holds) : ∀ {value : Value} {held : List (String × Value)}, G.is world objects of value → pattern.held value = some held → Each (fun one two => one.1 = two.1 ∧ G.is world objects one.2 two.2) holds held := by
  refine Asks.rec (motive_1 := fun pattern of holds _ => ∀ {value : Value} {held : List (String × Value)}, G.is world objects of value → pattern.held value = some held → Each (fun one two => one.1 = two.1 ∧ G.is world objects one.2 two.2) holds held)
    (motive_2 := fun patterns types holds _ => ∀ {values : List Value} {held : List (String × Value)}, Each (G.is world objects) types values → Pattern.allHeld patterns values = some held → Each (fun one two => one.1 = two.1 ∧ G.is world objects one.2 two.2) holds held)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro of value held is fits; simp [Pattern.held] at fits; subst fits; exact .nil
  · intro key of value held is fits; simp [Pattern.held] at fits; subst fits; exact .cons ⟨rfl, is⟩ .nil
  · intro n of value held is fits; cases value <;> simp [Pattern.held] at fits; obtain ⟨_, rfl⟩ := fits; exact .nil
  · intro n of value held is fits; cases value <;> simp [Pattern.held] at fits; obtain ⟨_, rfl⟩ := fits; exact .nil
  · intro n of value held is fits; cases value <;> simp [Pattern.held] at fits; obtain ⟨_, rfl⟩ := fits; exact .nil
  · intro word name parts types holds splits _ ih value held is fits
    cases value <;> simp [Pattern.held] at fits
    obtain ⟨rfl, fits⟩ := fits
    cases is with | atom is => exact ih (G.splits splits is) fits
  · intro word parts of holds _ ih value held is fits
    cases is with
    | missing => simp [Pattern.held] at fits
    | present is => exact ih is fits
  · intro values held all fits; cases all; simp [Pattern.allHeld] at fits; subst fits; exact .nil
  · intro pattern patterns of types first more _ _ one two values held all fits
    cases all with | cons is all =>
    simp only [Pattern.allHeld] at fits
    split at fits
    · next a b =>
      cases fits
      exact (one is a).append (two all b)
    · cases fits
theorem Pattern.open_holds {pattern : Pattern} (h : pattern.open) (value : Value) : ∃ held, pattern.held value = some held := by
  cases pattern <;> first | exact h.elim | exact ⟨_, rfl⟩ | exact ⟨_, by simp [Pattern.held]; rfl⟩
theorem all_open_hold : ∀ {patterns : List Pattern} {values : List Value}, patterns.length = values.length → (∀ part ∈ patterns, part.open) → ∃ held, Pattern.allHeld patterns values = some held
  | [], [], _, _ => ⟨[], by simp [Pattern.allHeld]⟩
  | pattern :: patterns, value :: values, long, all => by
    obtain ⟨one, a⟩ := Pattern.open_holds (all pattern (by simp)) value
    obtain ⟨more, b⟩ := all_open_hold (patterns := patterns) (values := values) (by simpa using long) fun part among => all part (List.mem_cons_of_mem _ among)
    exact ⟨one ++ more, by simp [Pattern.allHeld, a, b]⟩
theorem chosen_some : ∀ {patterns : List Pattern} {results : List Form} {value : Value}, patterns.length = results.length → (∃ pattern ∈ patterns, ∃ held, pattern.held value = some held) → chosen patterns results value ≠ none
  | [], _, _, _, ⟨_, among, _⟩ => by simp at among
  | _ :: _, [], _, long, _ => by simp at long
  | pattern :: patterns, result :: results, value, long, ⟨other, among, held, fits⟩ => by
    unfold chosen
    split
    · nofun
    · next none_ =>
      rcases List.mem_cons.mp among with rfl | among
      · rw [none_] at fits; cases fits
      · exact chosen_some (by simpa using long) ⟨other, among, held, fits⟩
theorem Arms.long {of : Ty} {patterns : List Pattern} {results : List Form} {kind : Kind} : Arms L program variables gives of patterns results kind → patterns.length = results.length
  | .nil => rfl
  | .cons _ _ _ rest => by simp [rest.long]
theorem Arms.chosen {of : Ty} {patterns : List Pattern} {results : List Form} {kind : Kind} {value : Value} {held : List (String × Value)} {result : Form} : Arms L program variables gives of patterns results kind → chosen patterns results value = some (held, result) →
    ∃ pattern holds, Asks L pattern of holds ∧ pattern.held value = some held ∧ (∀ one ∈ holds, (one.1, Kind.plain one.2) ∈ variables) ∧ Types L program variables gives result kind
  | .nil, is => by simp [Forms.chosen] at is
  | .cons asks within typed rest, is => by
    unfold Forms.chosen at is
    split at is
    · next there => cases is; exact ⟨_, _, asks, there, within, typed⟩
    · exact rest.chosen is
theorem Covers.none {of : Ty} {patterns : List Pattern} {results : List Form} {kind : Kind} {value : Value} (h : Covers L patterns of kind) (long : patterns.length = results.length) (is : G.is world objects of value) (none_ : chosen patterns results value = none) :
    kind = .plain .any ∨ ∃ other, kind = .plain (.optional other) := by
  cases h with
  | any among open_ => exact absurd none_ (chosen_some long ⟨_, among, Pattern.open_holds open_ value⟩)
  | words known all =>
    cases is with | atom is =>
    obtain ⟨word, among, parts, rfl⟩ := G.words known is
    obtain ⟨patterns', types, there, splits, long', opens⟩ := all word among
    have each := G.splits splits is
    obtain ⟨held, fits⟩ := all_open_hold (long'.trans each.length) opens
    exact absurd none_ (chosen_some long ⟨_, there, held, by simp [Pattern.held, fits]⟩)
  | missing => exact .inr ⟨_, rfl⟩
  | unasked => exact .inl rfl
end Language.Forms.Typing
