/- A motive made: what is to be shown of a value of a type of the block, a function of the type's indices and the value into the motives' level. -/
import motives
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)}

list_joined local_list "Local"

/-- `pis` and `lambdas`: a term closed over these binders. -/
theorem pis_goes {entered : List (Int × Term)} {body : Term} {x l : Value} {state : State} (h : Beside world types s held state.objects) (hx : Held ((s.by held).seen state.objects) body x) (binds : Each ((s.by held).seen state.objects) (Binding ((s.by held).seen state.objects)) entered l) :
    Calls exported (key% "pis (list<Local>, Term) -> Term") [l, x] state (ComesBeside world types s held state fun _ objects value => Held objects (Term.over false entered body) value) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  ending abstracted_over_goes (function := false) (state := State.mk _ _ _ _) (by exact h) (by exact hx) (by exact binds)
  rintro value _ ⟨types1, objects1, rfl, since1, h1, made⟩
  exact ⟨types1, objects1, rfl, since1, h1, made⟩
theorem lambdas_goes {entered : List (Int × Term)} {body : Term} {x l : Value} {state : State} (h : Beside world types s held state.objects) (hx : Held ((s.by held).seen state.objects) body x) (binds : Each ((s.by held).seen state.objects) (Binding ((s.by held).seen state.objects)) entered l) :
    Calls exported (key% "lambdas (list<Local>, Term) -> Term") [l, x] state (ComesBeside world types s held state fun _ objects value => Held objects (Term.over true entered body) value) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  ending abstracted_over_goes (function := true) (state := State.mk _ _ _ _) (by exact h) (by exact hx) (by exact binds)
  rintro value _ ⟨types1, objects1, rfl, since1, h1, made⟩
  exact ⟨types1, objects1, rfl, since1, h1, made⟩
/-- Two lists of binders as one. -/
theorem locals_joined_goes {one other : List (Int × Term)} {a b : Value} {state : State} (h : Beside world types s held state.objects) (ha : Each ((s.by held).seen state.objects) (Binding ((s.by held).seen state.objects)) one a) (hb : Each ((s.by held).seen state.objects) (Binding ((s.by held).seen state.objects)) other b) :
    Calls exported (key% "+ (list<Local>, list<Local>) -> list<Local>") [a, b] state (ComesBeside world types s held state fun _ objects value => Each objects (Binding objects) (one ++ other) value) := by
  obtain ⟨a, items, rfl, a_there, count, each⟩ := ha
  obtain ⟨b, items', rfl, b_there, count', each'⟩ := hb
  refine (local_list_joined state (hide_sees a_there (by nofun)) (hide_sees b_there (by nofun))).so ?_
  rintro _ _ ⟨more, out, rfl, rfl, high, there⟩
  obtain ⟨since1, h1⟩ := h.makes more
  refine ⟨types, _, rfl, since1, h1, out, _, rfl, h.stands.sees_new high there, by simp [count, count'], fun place term is => ?_⟩
  rw [List.getElem?_append] at is
  split at is
  · next low => obtain ⟨item, at_, held⟩ := each _ _ is; exact ⟨item, by rw [List.getElem?_append_left (by omega)]; exact at_, held.seen since1.sees⟩
  · next high => obtain ⟨item, at_, held⟩ := each' _ _ is; exact ⟨item, by rw [List.getElem?_append_right (by omega), count]; exact at_, held.seen since1.sees⟩
/-- One binder as a list. -/
theorem Beside.one_binder {one : Int × Term} {v : Value} {objects : List Object} (h : Beside world types s held objects) (bound : Binding ((s.by held).seen objects) one v) : Since world types (s.by held) objects types (objects ++ [.list [v]]) ∧ Beside world types s held (objects ++ [.list [v]]) ∧
    Each ((s.by held).seen (objects ++ [.list [v]])) (Binding ((s.by held).seen (objects ++ [.list [v]]))) [one] (.object objects.length) := by
  obtain ⟨since1, h1⟩ := h.makes [.list [v]]
  refine ⟨since1, h1, objects.length, [v], rfl, h.stands.sees_new (Nat.le_refl _) (by simp), rfl, fun place term is => ?_⟩
  obtain _ | place := place
  · cases is; exact ⟨v, rfl, bound.seen since1.sees⟩
  · simp at is
rests_on pis_goes
rests_on locals_joined_goes

variable {m : Making} {block : WrittenBlock} {counts : List Nat} {anywhere : Bool} {r : Nat} {fields : List (String × Value)}
/-- A motive has some name; it is only shown. -/
theorem motive_name_is {place : Int} {state : State} (h : Beside world types s held state.objects) (r_in : (r, .record "Making" fields) ∈ held) (shares : Shares world types s m block counts anywhere ((s.by held).seen state.objects) fields) :
    Calls exported (key% "motive_name (Making, int) -> text") [.object r, .int place] state (Right fun value after => after = state ∧ ∃ name, value = .text name) := by
  obtain ⟨-, -, ⟨w, w_is, writes⟩, -, -, -, -, -, -⟩ := id shares
  obtain ⟨b, levels, _, rfl, b_there, l, items, rfl, l_there, long, each⟩ := writes
  obtain ⟨word, named⟩ : ∃ name, Gives exported (key% "MOTIVE () -> text") [] (.text name) := ⟨"motive", by word_does []⟩
  have same (one : String) : Gives exported (key% "text (text) -> text") [.text one] (.text one) := by word_does []
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is (h.is r_in), w_is, part_is (hide_sees b_there (by nofun)), List.lookup]
  refine (written_family_list_count _ (by exact hide_sees l_there (by nofun)) _).mpr ?_
  straight [↓(same_ints _ _).calls, ↓named.calls, ↓(same _).calls, ↓(texts_joined _ _).calls]
  intro _
  onward text_of_int _ _
  rintro _ _ ⟨rfl, digits, rfl⟩
  straight [↓(texts_joined _ _).calls]
rests_on motive_name_is

/-- The level what is to be shown lies in: any level, a parameter's, where the block may be taken apart into any, else Prop. -/
def motive_level (anywhere : Bool) : Level := if anywhere then .parameter "motive level" else .zero
/-- The motive of the type at this place. -/
def MotiveMade (world : World) (types : List Term) (m : Making) (block : WrittenBlock) (counts : List Nat) (level : Level) (place : Nat) (types' : List Term) (motive : Int × Term) : Prop :=
  ∃ types1 types2 indices major, EntersIndices world types m block counts place types1 indices ∧ Later (typedBy types1) (typedBy types2) ∧ Later (typedBy types2) (typedBy types') ∧ place < m.types.length ∧
    typedBy types1 major = none ∧ typedBy types2 major = some (m.type place (variables_of indices)) ∧
    typedBy types2 motive.1 = none ∧ typedBy types' motive.1 = some motive.2 ∧ motive.2 = Term.over false (indices ++ [(major, m.type place (variables_of indices))]) (.sort level) ∧ Fit world types' 0 (.free motive.1)
/-- `motive_made`. -/
theorem motive_made_goes {place : Nat} {state : State} (h : Beside world types s held state.objects) (r_in : (r, .record "Making" fields) ∈ held) (shares : Shares world types s m block counts anywhere ((s.by held).seen state.objects) fields) :
    Calls exported (key% "motive_made (Making, int) -> Local") [.object r, .int (1 + place)] state (ComesBeside world types s held state fun types' objects value => ∃ motive, MotiveMade world types m block counts (motive_level anywhere) place types' motive ∧ Binding objects motive value) := by
  have level_name : Gives exported (key% "MOTIVE_LEVEL () -> text") [] (.text "motive level") := by word_does []
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward indices_entered_goes (state := State.mk _ _ _ _) (by exact h) (by exact r_in) (by exact shares)
  rintro i _ ⟨types1, objects1, rfl, since1, h1, indices, enters, binds⟩
  have shares1 := shares.seen since1.sees since1.fits
  obtain ⟨type, count, rest, is, count_is, entrance, few, ends⟩ := id enters
  have indexed : ∀ one ∈ indices, Fit world types1 0 (.free one.1) := fun one among => ⟨_, (entrance.news one among).2⟩
  straight []
  onward major_local_goes (state := State.mk _ _ _ _) (by exact h1) (by exact r_in) (by exact shares1) (by exact binds) indexed
  rintro v _ ⟨types2, objects2, rfl, since2, h2, low, major, new, bound, free, known⟩
  have shares2 := shares1.seen since2.sees since2.fits
  obtain ⟨⟨f, facts, _, f_is, f_there, -, -, any_is⟩, c_is, -⟩ := id shares2
  straight [part_is (h2.is r_in), f_is, part_is (hide_sees f_there (by nofun)), any_is]
  cases anywhere
  all_goals
    straight [↓level_name.calls]
    first
      | onward h2.makes_term (state := State.mk _ _ _ _) (term := .sort .zero) fun {seen} _ => universe_made .zero seen
      | onward h2.makes_term (state := State.mk _ _ _ _) (term := .sort (.parameter "motive level")) fun {seen} _ => universe_made (.parameter "motive level") seen
    rintro u _ ⟨types3, objects3, rfl, since3, h3, hu⟩
    have shares3 := shares2.seen since3.sees since3.fits
    obtain ⟨-, c_is, -⟩ := id shares3
    straight [part_is (h3.is r_in), c_is]
    onward motive_name_is (state := State.mk _ _ _ _) (by exact h3) (by exact r_in) (by exact shares3)
    rintro _ _ ⟨rfl, name, rfl⟩
    obtain ⟨since4, h4, one⟩ := h3.one_binder (bound.seen since3.sees)
    straight []
    onward locals_joined_goes (state := State.mk _ _ _ _) (by exact h4) (by exact binds.seen (Sees.then since2.sees (Sees.then since3.sees since4.sees)) fun _ _ is => is.seen (Sees.then since2.sees (Sees.then since3.sees since4.sees))) (by exact one)
    rintro l _ ⟨types5, objects5, rfl, since5, h5, joined⟩
    straight []
    onward pis_goes (state := State.mk _ _ _ _) (by exact h5) (by exact hu.seen (Sees.then since4.sees since5.sees)) (by exact joined)
    rintro x _ ⟨types6, objects6, rfl, since6, h6, hx⟩
    straight []
    have since26 := since3.then (since4.then (since5.then since6))
    have since16 := since2.then since26
    have fits : ∀ level, Fit world types6 0 (Term.over false (indices ++ [(major, m.type place (variables_of indices))]) (.sort level)) := fun level => Fit.over (fun one among => h6.stands.checking.supposed_fits (id := one.1) (by
      rcases List.mem_append.mp among with among | among
      · exact since16.extends (entrance.news one among).2
      · obtain rfl := List.mem_singleton.mp among; exact since26.extends known)) trivial
    ending Beside.enters_local name (state := State.mk _ _ _ _) (by exact h6) (by exact hx) (fits _)
    rintro value _ ⟨types7, objects7, rfl, since7, h7, key, fresh, bound7, free7, known7, -⟩
    exact ⟨types7, objects7, rfl, since1.then (since16.then since7), h7, (key, _), ⟨types1, types6, indices, major, enters, since16.extends, since7.extends, low, new, since26.extends known, fresh, known7, rfl, free7⟩, bound7⟩
rests_on motive_made_goes
end Language.Kernel
