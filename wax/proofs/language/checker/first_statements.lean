/- The first statements of a program that checks. Lean evaluates them, outside its kernel: the state they end in is one the checker's
   theorems start from. That the evaluation is right is not proven. -/
import sessions
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
variable {n : Nat}

/-! ### A start that can be decided -/

mutual
/-- Every object the value has is one of the first `n`. -/
def housed (n : Nat) : Value → Bool
  | .object address => address < n
  | .case _ parts => allHoused n parts
  | .function _ held => heldHoused n held
  | _ => true
def allHoused (n : Nat) : List Value → Bool
  | [] => true
  | value :: rest => housed n value && allHoused n rest
def heldHoused (n : Nat) : List (String × Value) → Bool
  | [] => true
  | (_, value) :: rest => housed n value && heldHoused n rest
end
mutual
theorem housed_like : ∀ {value : Value}, housed n value = true → Like (List.range n) value value
  | .int _, _ => .int _
  | .bare _, _ => .bare _
  | .truth _, _ => .truth _
  | .text _, _ => .text _
  | .nothing, _ => .nothing
  | .object address, h => .object (by rw [List.getElem?_range (by simpa [housed] using h)])
  | .case _ _, h => .case _ (allHoused_like h)
  | .function _ _, h => .function _ (heldHoused_like h)
theorem allHoused_like : ∀ {values : List Value}, allHoused n values = true → AllLike (List.range n) values values
  | [], _ => .nil
  | _ :: _, h => by simp only [allHoused, Bool.and_eq_true] at h; exact .cons (housed_like h.1) (allHoused_like h.2)
theorem heldHoused_like : ∀ {held : List (String × Value)}, heldHoused n held = true → HeldLike (List.range n) held held
  | [], _ => .nil
  | (_, _) :: _, h => by simp only [heldHoused, Bool.and_eq_true] at h; exact .cons (housed_like h.1) (heldHoused_like h.2)
end
def objectHoused (n : Nat) : Object → Bool
  | .record _ fields => heldHoused n fields
  | .list items => allHoused n items
  | .hidden => true
theorem objectHoused_like {object : Object} (h : objectHoused n object = true) : ObjectLike (List.range n) object object := by
  cases object with
  | record _ fields => exact .record _ (heldHoused_like h)
  | list items => exact .list (allHoused_like h)
  | hidden => exact .hidden
theorem lookup_among {key : String} {value : Value} {held : List (String × Value)} (h : held.lookup key = some value) (all : heldHoused n held = true) : housed n value = true := by
  induction held with
  | nil => cases h
  | cons one rest ih =>
    obtain ⟨_, _⟩ := one
    simp only [heldHoused, Bool.and_eq_true] at all
    simp only [List.lookup_cons] at h
    split at h
    · cases h; exact all.1
    · exact ih h all.2
def list_is (objects : List Object) (texts : List String) : Value → Bool
  | .object address => match objects[address]? with
    | some (.list items) => items.length == texts.length && (items.zip texts).all fun | (.text one, other) => one == other | _ => false
    | _ => false
  | _ => false
theorem list_is_ {objects : List Object} {texts : List String} {value : Value} (h : list_is objects texts value = true) : ∃ address, value = .object address ∧ objects[address]? = some (.list (texts.map .text)) := by
  unfold list_is at h
  split at h <;> try (cases h; done)
  split at h <;> try (cases h; done)
  next address _ items there =>
    refine ⟨address, rfl, there.trans ?_⟩
    congr 2
    clear there
    induction items generalizing texts with
    | nil => cases texts <;> simp at h ⊢
    | cons one rest ih => cases texts with
      | nil => simp at h
      | cons text texts =>
        simp only [List.length_cons, Bool.and_eq_true, beq_iff_eq, Nat.add_right_cancel_iff, List.zip_cons_cons, List.all_cons] at h ih
        obtain ⟨long, first, all⟩ := h
        rw [List.map_cons, ← ih ⟨long, all⟩]
        cases one <;> simp at first ⊢; exact first
/-- Whether a state is one the theorems start from. -/
def _root_.Language.Forms.State.primed (state : State) : Bool :=
  heldHoused state.objects.length state.locals && state.objects.all (objectHoused state.objects.length) && heldHoused state.objects.length state.globals && checker_constants.all (fun constant => (state.globals.lookup constant.key).isNone) &&
  (match state.globals.lookup (shared% "TEXT_ROWS" ∈ "row_step (Checker, text, list<Term>) -> Term?") with
    | some (.object address) => match state.objects[address]? with
      | some (.record "map<text, text>" [("keys", keys), ("values", values), ("slots", slots)]) =>
        list_is state.objects ["text.equal", "text.join"] keys && list_is state.objects ["equal(text, text)", "joined(text, text)"] values && list_is state.objects [] slots
      | _ => false
    | _ => false)
theorem _root_.Language.Forms.State.primed_is {state : State} (h : state.primed = true) : Primed state := by
  simp only [Forms.State.primed, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨locals, objects⟩, globals⟩, unset⟩, rows⟩ := h
  refine ⟨⟨heldHoused_like locals, fun object is => objectHoused_like (List.all_eq_true.mp objects object is), fun key value known => housed_like (lookup_among known globals)⟩, ?_, fun constant is => by simpa using List.all_eq_true.mp unset constant is⟩
  · split at rows <;> try (cases rows; done)
    split at rows <;> try (cases rows; done)
    next known _ _ _ _ there =>
      simp only [Bool.and_eq_true] at rows
      obtain ⟨⟨keys, values⟩, slots⟩ := rows
      obtain ⟨_, rfl, a⟩ := list_is_ keys
      obtain ⟨_, rfl, b⟩ := list_is_ values
      obtain ⟨_, rfl, c⟩ := list_is_ slots
      exact ⟨_, known, _, _, _, _, rfl, there, a, b, c⟩
rests_on Forms.State.primed_is

/-! ### The program's own first statements -/

/-- Where every program starts. -/
def start : State := ⟨[], [], [], {}⟩
open Lean Elab Term in
/-- The keys of the constants these functions keep, written out. -/
elab "kept_keys%" : term => do Meta.reduce (← elabTerm (← `(kept_types.map (·.1))) none)
def kept_keys : List String := kept_keys%
theorem kept_keys_are : kept_types.map (·.1) = kept_keys := by decide +kernel
/-- Whether these forms end, at this depth, in a state the theorems start from, where the constants of these keys are not made. -/
def leavesOpened (program : Program) (forms : Form) (kept : List String) (depth : Nat) : Bool := match run program depth start forms with
  | (state, .value _) => state.primed && kept.all fun key => (state.globals.lookup key).isNone
  | _ => false
/-- Whether the program's statements do. -/
def opens (depth : Nat) : Bool := leavesOpened exported opening kept_keys depth
theorem opens_is {depth : Nat} (h : opens depth = true) : ∃ after value, Ends exported start opening after (.value value) ∧ Opened after := by
  unfold opens leavesOpened at h
  split at h
  · next state value is =>
    simp only [Bool.and_eq_true] at h
    exact ⟨state, value, ⟨by nofun, depth, is⟩, State.primed_is h.1, fun key of among => by simpa using List.all_eq_true.mp h.2 key (kept_keys_are ▸ List.mem_map_of_mem (f := Prod.fst) among)⟩
  · cases h
rests_on opens_is
#eval IO.println s!"the program opens where the theorems start: {opens 250}"
end Language.Kernel
