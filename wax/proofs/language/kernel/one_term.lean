/- A value of wax is one term at most. -/
import trees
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
end Language.Kernel
