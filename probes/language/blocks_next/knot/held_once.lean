/- A value of wax is one term at most, and what a call leaves is all that any number of accounts say of it. -/
import tells
import beside
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- A value is one level at most. -/
theorem Level.held_once : ∀ {one other : Level}, one.held = other.held → one = other := by
  intro one
  induction one with
  | zero => intro other h; cases other <;> simp [Level.held] at h ⊢
  | parameter => intro other h; cases other <;> simp [Level.held] at h ⊢; exact h
  | successor _ ih => intro other h; cases other <;> simp [Level.held] at h ⊢; exact ih h
  | max _ _ ih jh | imax _ _ ih jh => intro other h; cases other <;> simp [Level.held] at h ⊢; exact ⟨ih h.1, jh h.2⟩
theorem levels_held_once {one other : List Level} (h : one.map Level.held = other.map Level.held) : one = other := by
  induction one generalizing other with
  | nil => cases other <;> simp at h ⊢
  | cons _ _ ih => cases other <;> simp at h ⊢; exact ⟨Level.held_once h.1, ih h.2⟩
theorem ints_once {one other : List Int} (h : one.map Value.int = other.map Value.int) : one = other := by
  induction one generalizing other with
  | nil => cases other <;> simp at h ⊢
  | cons _ _ ih => cases other <;> simp at h ⊢; exact ⟨h.1, ih h.2⟩
theorem Named.once {objects : List Object} {one other : Int} {value : Value} (h : Named objects one value) (g : Named objects other value) : one = other := by
  obtain ⟨_, _, _, _, _, rfl, there, -⟩ := h; obtain ⟨_, _, _, _, _, same, there', -⟩ := g
  cases same; rw [there] at there'; simp at there'; exact there'.1.2.2
/-- A value is one term at most. -/
theorem Held.once {objects : List Object} {one other : Term} {value : Value} (h : Held objects one value) (g : Held objects other value) : one = other := by
  induction one generalizing other value with
  | bound | free | numeral | quoted =>
    obtain ⟨a, s, n, rfl, there, h⟩ := Held.is.mp h; obtain ⟨_, _, _, same, there', g⟩ := Held.is.mp g
    cases same; rw [there] at there'; simp only [Term.object, Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, true_and] at there'
    obtain ⟨rfl, -⟩ := there'
    simp only [Shaped] at h; subst h
    cases other <;> simp [Shaped] at g ⊢; first | exact g | exact Int.ofNat.inj g | omega
  | sort =>
    obtain ⟨a, s, n, rfl, there, h⟩ := Held.is.mp h; obtain ⟨_, _, _, same, there', g⟩ := Held.is.mp g
    cases same; rw [there] at there'; simp only [Term.object, Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, true_and] at there'
    obtain ⟨rfl, -⟩ := there'
    simp only [Shaped] at h; subst h
    cases other <;> simp [Shaped] at g ⊢; exact Level.held_once g
  | constant =>
    obtain ⟨a, s, n, rfl, there, name, list, h, items⟩ := Held.is.mp h; obtain ⟨_, _, _, same, there', g⟩ := Held.is.mp g
    cases same; rw [there] at there'; simp only [Term.object, Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, true_and] at there'
    obtain ⟨rfl, -⟩ := there'
    subst h
    cases other <;> simp only [Shaped, reduceCtorEq, Value.case.injEq, List.cons.injEq, false_and, exists_false] at g <;> try (simp at g; done)
    obtain ⟨_, _, shape, items'⟩ := g
    simp at shape; obtain ⟨rfl, rfl, rfl⟩ := shape
    rw [items] at items'; simp only [Option.some.injEq, Object.list.injEq] at items'
    rw [levels_held_once items']
  | large =>
    obtain ⟨a, s, n, rfl, there, number, list, h, limbs, items⟩ := Held.is.mp h; obtain ⟨_, _, _, same, there', g⟩ := Held.is.mp g
    cases same; rw [there] at there'; simp only [Term.object, Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, true_and] at there'
    obtain ⟨rfl, -⟩ := there'
    subst h
    cases other <;> simp only [Shaped] at g <;> try (simp at g; done)
    obtain ⟨_, _, shape, limbs', items'⟩ := g
    simp at shape; subst shape
    rw [limbs] at limbs'; simp at limbs'; subst limbs'
    rw [items] at items'; simp only [Option.some.injEq, Object.list.injEq] at items'
    rw [ints_once items']
  | apply _ _ ih jh =>
    obtain ⟨a, s, n, rfl, there, x, y, h, hx, hy⟩ := Held.is.mp h; obtain ⟨_, _, _, same, there', g⟩ := Held.is.mp g
    cases same; rw [there] at there'; simp only [Term.object, Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, true_and] at there'
    obtain ⟨rfl, -⟩ := there'
    subst h
    cases other <;> simp only [Shaped] at g <;> try (simp at g; done)
    obtain ⟨_, _, shape, hx', hy'⟩ := g
    simp at shape; obtain ⟨rfl, rfl⟩ := shape
    rw [ih hx hx', jh hy hy']
  | lambda _ _ ih jh | pi _ _ ih jh =>
    obtain ⟨a, s, n, rfl, there, b, x, y, h, hx, hy⟩ := Held.is.mp h; obtain ⟨_, _, _, same, there', g⟩ := Held.is.mp g
    cases same; rw [there] at there'; simp only [Term.object, Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, true_and] at there'
    obtain ⟨rfl, -⟩ := there'
    subst h
    cases other <;> simp only [Shaped] at g <;> try (simp at g; done)
    obtain ⟨_, _, _, shape, hx', hy'⟩ := g
    simp at shape; obtain ⟨rfl, rfl, rfl⟩ := shape
    rw [ih hx hx', jh hy hy']
  | letIn _ _ _ ih jh kh =>
    obtain ⟨a, s, n, rfl, there, b, x, y, z, h, hx, hy, hz⟩ := Held.is.mp h; obtain ⟨_, _, _, same, there', g⟩ := Held.is.mp g
    cases same; rw [there] at there'; simp only [Term.object, Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, true_and] at there'
    obtain ⟨rfl, -⟩ := there'
    subst h
    cases other <;> simp only [Shaped] at g <;> try (simp at g; done)
    obtain ⟨_, _, _, _, shape, hx', hy', hz'⟩ := g
    simp at shape; obtain ⟨rfl, rfl, rfl, rfl⟩ := shape
    rw [ih hx hx', jh hy hy', kh hz hz']
  | projection _ _ _ ih =>
    obtain ⟨a, s, n, rfl, there, x, y, h, hx, hy⟩ := Held.is.mp h; obtain ⟨_, _, _, same, there', g⟩ := Held.is.mp g
    cases same; rw [there] at there'; simp only [Term.object, Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, true_and] at there'
    obtain ⟨rfl, -⟩ := there'
    subst h
    cases other <;> simp only [Shaped] at g <;> try (simp at g; done)
    obtain ⟨_, _, shape, hx', hy'⟩ := g
    simp at shape; obtain ⟨rfl, rfl, rfl⟩ := shape
    rw [hx.once hx', ih hy hy']
rests_on Held.once
theorem AllHeld.once {objects : List Object} {one other : List Term} {value : Value} (h : AllHeld objects one value) (g : AllHeld objects other value) : one = other := by
  obtain ⟨_, items, rfl, there, long, each⟩ := h; obtain ⟨_, items', same, there', long', each'⟩ := g
  cases same; rw [there] at there'; cases there'
  refine List.ext_getElem (long.symm.trans long') fun place low low' => ?_
  obtain ⟨item, at_, held⟩ := each place _ (List.getElem?_eq_getElem low)
  obtain ⟨item', at_', held'⟩ := each' place _ (List.getElem?_eq_getElem low')
  cases at_.symm.trans at_'
  exact held.once held'
rests_on AllHeld.once
/-- What a call leaves is all that these accounts of it say. -/
theorem _root_.Language.Forms.Calls.all {α : Type} (some_ : α) {program : Program} {key : String} {values : List Value} {state : State} {post : α → Post} {held : List (String × Value)} (h : ∀ one, Calls program key values state (post one) held) :
    Calls program key values state (fun outcome after => ∀ one, post one outcome after) held := by
  rcases h some_ with far | ⟨function, after, outcome, known, fits, ends, ended, -⟩
  · exact .inl far
  by_cases far : FarCall program key values state held
  · exact .inl far
  refine .inr ⟨function, after, outcome, known, fits, ends, ended, fun one => ?_⟩
  obtain ⟨function', after', outcome', known', _, ends', _, holds'⟩ := (h one).resolve_left far
  cases known.symm.trans known'
  obtain ⟨rfl, rfl⟩ := ends_once ends ends'
  exact holds'
rests_on _root_.Language.Forms.Calls.all
end Language.Kernel
