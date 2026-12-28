/- What building terms over variables of a checker needs again and again: variables told apart, their binders read, and lists of a few binders or terms. -/
import quotient_types
import motive_made
import recursors_told
import recursors_all
import equality_shape
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)}

/-- Variables entered one after another, the last first: each has a type and none is another. -/
def KeysApart (types : List Term) (keys : List Int) : Prop := keys.Nodup ∧ ∀ key ∈ keys, ∃ type, typedBy types key = some type
theorem KeysApart.later {keys : List Int} (h : KeysApart types keys) (more : Later (typedBy types) (typedBy types')) : KeysApart types' keys := ⟨h.1, fun key among => (h.2 key among).imp fun _ is => more is⟩
theorem KeysApart.next {keys : List Int} {key : Int} {type : Term} (h : KeysApart types keys) (more : Later (typedBy types) (typedBy types')) (new : typedBy types key = none) (known : typedBy types' key = some type) : KeysApart types' (key :: keys) :=
  ⟨List.nodup_cons.mpr ⟨fun among => (by obtain ⟨type, is⟩ := h.2 key among; rw [new] at is; cases is), h.1⟩, List.forall_mem_cons.mpr ⟨⟨type, known⟩, (h.later more).2⟩⟩

/-- Those at different places are different. -/
theorem KeysApart.pick {keys : List Int} (h : KeysApart types keys) (places : List Nat) (apart : places.Nodup) : (places.filterMap (keys[·]?)).Nodup := by
  induction places with
  | nil => exact List.nodup_nil
  | cons place rest ih =>
    obtain ⟨other, apart⟩ := List.nodup_cons.mp apart
    cases at_ : keys[place]? with
    | none => rw [List.filterMap_cons_none (by exact at_)]; exact ih apart
    | some key =>
      rw [List.filterMap_cons_some (by exact at_)]
      refine List.nodup_cons.mpr ⟨fun among => ?_, ih apart⟩
      obtain ⟨place', among', at'⟩ := List.mem_filterMap.mp among
      have := (List.getElem?_inj (List.getElem?_eq_some_iff.mp at_).1 h.1).mp (at_.trans at'.symm)
      exact other (this ▸ among')
theorem Fit.typed {id : Int} {type : Term} {depth : Nat} (h : typedBy types id = some type) : Fit world types depth (.free id) := ⟨type, h⟩
/-- A binder's variable, as it is read of it, whatever more is made. -/
theorem Binding.reads {objects : List Object} {one : Int × Term} {value : Value} (h : Binding ((s.by held).seen objects) one value) :
    ∃ x, ((∀ locals globals output, (State.mk locals globals objects output).part "variable" value = some x) ∧ ∀ more locals globals output, (State.mk locals globals (objects ++ more) output).part "variable" value = some x) ∧ Held ((s.by held).seen objects) (.free one.1) x := by
  obtain ⟨address, binder, y, x, rfl, there, -, varies⟩ := h
  have there := hide_sees there (by nofun)
  exact ⟨x, ⟨fun locals globals output => part_is there (State.mk locals globals objects output) "variable" rfl, fun more locals globals output => part_is ((Sees.more more) there (by nofun)) (State.mk locals globals (objects ++ more) output) "variable" rfl⟩, varies.held⟩

/-- Values one by one what these are. -/
inductive Alongside {α : Type} (holds : α → Value → Prop) : List α → List Value → Prop
  | none : Alongside holds [] []
  | next {one : α} {rest : List α} {value : Value} {values : List Value} : holds one value → Alongside holds rest values → Alongside holds (one :: rest) (value :: values)
theorem Alongside.paired {α : Type} {holds : α → Value → Prop} {all : List α} {values : List Value} (h : Alongside holds all values) : Paired holds all values := by
  induction h with
  | none => exact ⟨rfl, by simp⟩
  | next is _ ih =>
    refine ⟨by simp [ih.1], fun place one at_ => ?_⟩
    obtain _ | place := place
    · cases at_; exact ⟨_, rfl, is⟩
    · exact ih.2 place one at_
/-- A list written out. -/
theorem Beside.lists {α : Type} {holds : List Object → α → Value → Prop} (seen : ∀ {objects others one value}, Sees objects others → holds objects one value → holds others one value) {all : List α} {values : List Value} {objects : List Object} (h : Beside world types s held objects)
    (each : Alongside (holds ((s.by held).seen objects)) all values) : Since world types (s.by held) objects types (objects ++ [.list values]) ∧ Beside world types s held (objects ++ [.list values]) ∧
      Each ((s.by held).seen (objects ++ [.list values])) (holds ((s.by held).seen (objects ++ [.list values]))) all (.object objects.length) := by
  obtain ⟨since1, h1, there⟩ := h.makes_one (.list values) (by nofun)
  exact ⟨since1, h1, objects.length, values, rfl, there, each.paired.1, fun place one is => let ⟨item, at_, is⟩ := each.paired.2 place one is; ⟨item, at_, seen since1.sees is⟩⟩
theorem Beside.lists_binders {all : List (Int × Term)} {values : List Value} {objects : List Object} (h : Beside world types s held objects) (each : Alongside (Binding ((s.by held).seen objects)) all values) :
    Since world types (s.by held) objects types (objects ++ [.list values]) ∧ Beside world types s held (objects ++ [.list values]) ∧ Each ((s.by held).seen (objects ++ [.list values])) (Binding ((s.by held).seen (objects ++ [.list values]))) all (.object objects.length) :=
  h.lists (holds := Binding) (fun sees is => is.seen sees) each
theorem Beside.lists_terms {all : List Term} {values : List Value} {objects : List Object} (h : Beside world types s held objects) (each : Alongside (Held ((s.by held).seen objects)) all values) :
    Since world types (s.by held) objects types (objects ++ [.list values]) ∧ Beside world types s held (objects ++ [.list values]) ∧ AllHeld ((s.by held).seen (objects ++ [.list values])) all (.object objects.length) :=
  h.lists (holds := Held) (fun sees is => is.seen sees) each
end Language.Kernel
