/- A program starts without its constants: the state it would have with all of them made is alike. -/
import checker_constants
namespace Language.Forms
set_option maxHeartbeats 1000000
/-- The objects of a constant are the same wherever they stand. -/
structure Constant.Even (constant : Constant) : Prop where
  long : ∀ n, (constant.objects n).length = (constant.objects 0).length
  value : ∀ (places : List Nat) (n : Nat), Like (places ++ List.range' n (constant.objects 0).length) (constant.value places.length) (constant.value n)
  there : ∀ (places : List Nat) (n at_ : Nat), at_ < (constant.objects 0).length → ∃ one other, (constant.objects places.length)[at_]? = some one ∧ (constant.objects n)[at_]? = some other ∧ ObjectLike (places ++ List.range' n (constant.objects 0).length) one other
/-- The state with this constant made. -/
def State.with_constant (state : State) (constant : Constant) : State := State.share { state with objects := state.objects ++ constant.objects state.objects.length } constant.key (constant.value state.objects.length)
def State.warm (state : State) (constants : List Constant) : State := constants.foldl State.with_constant state

variable {constants : List Constant} {theirs : String → List Nat} {places : List Nat} {state other : State}
/-- One more constant made in the second state alone. -/
theorem Alike.adds (h : Alike constants theirs places state other) {constant : Constant} (among : constant ∈ constants) (even : constant.Even) (unset : state.globals.lookup constant.key = none) (unset' : other.globals.lookup constant.key = none) :
    Alike constants (fun key => if key = constant.key then List.range' other.objects.length (constant.objects 0).length else theirs key) places state (other.with_constant constant) := by
  have still : ∀ {address : Nat} {object : Object}, other.objects[address]? = some object → (other.with_constant constant).objects[address]? = some object := fun there => by
    simp only [State.with_constant, State.share]; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1]; exact there
  have grown : (other.with_constant constant).objects.length = other.objects.length + (constant.objects 0).length := by simp [State.with_constant, State.share, even.long]
  have looked : ∀ key, (other.with_constant constant).globals.lookup key = if key = constant.key then some (constant.value other.objects.length) else other.globals.lookup key := fun key => lookup_replaced
  refine ⟨h.world, h.locals, h.long, h.single, fun a b at_ => ?_, fun key value known => ?_, fun key none => ?_, fun key none => ?_, fun a b one two apart => ?_⟩
  · obtain ⟨x, y, there, here, like⟩ := h.objects a b at_; exact ⟨x, y, there, still here, like⟩
  · obtain ⟨kept, is, like⟩ := h.found key value known
    refine ⟨kept, ?_, like⟩
    rw [looked, ite_eq_right (by rintro rfl; rw [unset] at known; cases known)]; exact is
  · rw [looked]
    by_cases same : key = constant.key
    · subst same
      refine .inr ⟨constant, among, rfl, _, by rw [ite_eq_left rfl], ?_⟩
      rw [ite_eq_left rfl]
      refine ⟨fun n => by simp [even.long n], fun places => even.value places _, fun places n address at_ => ?_⟩
      have low := (List.getElem?_eq_some_iff.mp at_).1
      simp only [List.length_range'] at low
      obtain ⟨one, two, a, b, like⟩ := even.there places other.objects.length n low
      refine ⟨one, two, a, ?_, like⟩
      obtain rfl : other.objects.length + n = address := by simpa [low] using at_
      simp only [State.with_constant, State.share]; rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact b
    · simp only [ite_eq_right same]
      refine (h.missing key none).imp id fun ⟨c, among, named, kept, known, stands⟩ => ⟨c, among, named, kept, known, stands.still fun b at_ => ?_⟩
      simp only [State.with_constant, State.share]; exact List.getElem?_append_left ((h.inside key none).2 b at_).1
  · rw [grown]
    split
    · refine ⟨List.nodup_range', fun place at_ => ?_⟩
      have := List.mem_range'_1.mp at_
      exact ⟨by omega, fun is => by have := h.within is; omega⟩
    · exact ⟨(h.inside key none).1, fun place at_ => ⟨by have := ((h.inside key none).2 place at_).1; omega, ((h.inside key none).2 place at_).2⟩⟩
  · split <;> split
    · next x y => exact absurd (x.trans y.symm) apart
    · intro place at_ is
      have := List.mem_range'_1.mp at_; have := ((h.inside b two).2 place is).1; omega
    · intro place at_ is
      have := List.mem_range'_1.mp is; have := ((h.inside a one).2 place at_).1; omega
    · exact h.apart a b one two apart
/-- A state is alike to itself. -/
def State.bounded (state : State) : Prop := HeldLike (List.range state.objects.length) state.locals state.locals ∧ (∀ object ∈ state.objects, ObjectLike (List.range state.objects.length) object object) ∧
  ∀ key value, state.globals.lookup key = some value → Like (List.range state.objects.length) value value
theorem Alike.itself (h : state.bounded) : Alike constants (fun _ => []) (List.range state.objects.length) state state := by
  refine ⟨rfl, h.1, by simp, List.nodup_range, fun a b at_ => ?_, fun key value known => ⟨value, known, h.2.2 key value known⟩, fun _ none => .inl none, by simp, by simp⟩
  have low := (List.getElem?_eq_some_iff.mp at_).1
  simp only [List.length_range] at low
  obtain rfl : a = b := by simpa [low] using at_
  exact ⟨_, _, List.getElem?_eq_getElem low, List.getElem?_eq_getElem low, h.2.1 _ (List.getElem_mem low)⟩
/-- Its constants made one after the other, a state is still alike to the one without them, and has each of them. -/
theorem Alike.warms (h : Alike constants theirs places state other) (some_ : List Constant) (among : ∀ constant ∈ some_, constant ∈ constants) (even : ∀ constant ∈ some_, constant.Even) (single : (some_.map (·.key)).Nodup)
    (unset : ∀ constant ∈ some_, state.globals.lookup constant.key = none ∧ other.globals.lookup constant.key = none) :
    (∃ theirs, Alike constants theirs places state (other.warm some_)) ∧ (∀ key, key ∉ some_.map (·.key) → (other.warm some_).globals.lookup key = other.globals.lookup key) ∧ (∃ more, (other.warm some_).objects = other.objects ++ more) ∧
      ∀ constant ∈ some_, ∃ n, (other.warm some_).globals.lookup constant.key = some (constant.value n) ∧ ∀ (at_ : Nat) object, (constant.objects n)[at_]? = some object → (other.warm some_).objects[n + at_]? = some object := by
  induction some_ generalizing theirs other with
  | nil => exact ⟨⟨_, h⟩, by simp [State.warm], ⟨[], by simp [State.warm]⟩, by simp⟩
  | cons constant rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.forall_mem_cons] at single unset among even
    have looked : ∀ key, (other.with_constant constant).globals.lookup key = if key = constant.key then some (constant.value other.objects.length) else other.globals.lookup key := fun key => lookup_replaced
    obtain ⟨alike, others, ⟨more, grown⟩, each⟩ := ih (h.adds among.1 even.1 unset.1.1 unset.1.2) among.2 even.2 single.2 fun c is => ⟨(unset.2 c is).1, by
      rw [looked, ite_eq_right fun e : c.key = constant.key => single.1 (by rw [← e]; exact List.mem_map_of_mem is)]; exact (unset.2 c is).2⟩
    have step : other.warm (constant :: rest) = (other.with_constant constant).warm rest := rfl
    rw [step]
    refine ⟨alike, fun key apart => ?_, ⟨constant.objects other.objects.length ++ more, by rw [grown]; simp [State.with_constant, State.share]⟩, List.forall_mem_cons.mpr ⟨⟨other.objects.length, ?_, fun at_ object there => ?_⟩, each⟩⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at apart
      rw [others key apart.2, looked, ite_eq_right apart.1]
    · rw [others _ single.1, looked, ite_eq_left rfl]
    · rw [grown]; simp only [State.with_constant, State.share]
      rw [List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp there).1; simp; omega), List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact there
rests_on Alike.warms
end Language.Forms
