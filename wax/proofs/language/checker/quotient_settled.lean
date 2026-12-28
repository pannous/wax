/- The world with the quotients' four declarations: each is well formed in the world that has those before it. -/
import quotient_types
import growing
import grown
namespace Language.Kernel
variable {world : World} {added : List (Int × Entry)}

/-- The world declares this id, with so many levels. -/
def World.Knows (world : World) (id : Int) (count : Nat) : Prop := ∃ declared, world.declared id = some declared ∧ declared.levels.length = count
theorem World.Knows.with {id other : Int} {count : Nat} {declared : Declared} {block : Option Block} (h : world.Knows id count) (free : world.Free other declared) : (world.with other declared block).Knows id count := by
  obtain ⟨before, is, long⟩ := h
  by_cases same : id = other
  · subst same; exact ⟨declared, World.with_here, by rw [← long, (free.1 _ is).1]⟩
  · exact ⟨before, by rw [World.with_apart same, is], long⟩
theorem World.grown_next {place : Nat} {one : Int × Entry} (is : added[place]? = some one) : world.grown (added.take (place + 1)) = (world.grown (added.take place)).with one.1 one.2.1 one.2.2 := by
  rw [List.take_add_one, is, Option.toList_some, World.grown_one]
theorem World.Opens.knows {id : Int} {count start : Nat} (opens : world.Opens added) (h : (world.grown (added.take start)).Knows id count) : ∀ more, (world.grown (added.take (start + more))).Knows id count
  | 0 => h
  | more + 1 => by
    have before := knows opens h more
    cases is : added[start + more]? with
    | none => rwa [← Nat.add_assoc, List.take_add_one, is, Option.toList_none, List.append_nil]
    | some one => rw [← Nat.add_assoc, World.grown_next is]; exact before.with (opens _ _ is).2
/-- What was added is known from then on. -/
theorem World.Opens.knows_added {place later : Nat} {one : Int × Entry} (opens : world.Opens added) (is : added[place]? = some one) (after : place < later) : (world.grown (added.take later)).Knows one.1 one.2.1.levels.length := by
  have := opens.knows (start := place + 1) (id := one.1) (count := one.2.1.levels.length) (by rw [World.grown_next is]; exact ⟨_, World.with_here, rfl⟩) (later - (place + 1))
  rwa [show place + 1 + (later - (place + 1)) = later by omega] at this
/-- A world stays settled where each declaration added is well formed in the world before it, and computes by nothing, by its value or out of a quotient. -/
theorem World.Settled.each (settled : world.Settled) (opens : world.Opens added)
    (forms : ∀ (place : Nat) one, added[place]? = some one → one.2.2 = none ∧ Fit (world.grown (added.take place)) [] 0 one.2.1.type ∧ one.2.1.type.Founded (world.grown (added.take place)) ∧
      Direct (fun value => Fit (world.grown (added.take place)) [] 0 value ∧ value.Founded (world.grown (added.take place))) one.2.1.kind) : ∀ count, (world.grown (added.take count)).Settled
  | 0 => by simpa [World.grown] using settled
  | count + 1 => by
    have before := each settled opens forms count
    cases is : added[count]? with
    | none => rwa [List.take_add_one, is, Option.toList_none, List.append_nil]
    | some one =>
      obtain ⟨blockless, fit, founded, kind⟩ := forms _ _ is
      rw [World.grown_next is, blockless]
      exact before.with (opens _ _ is).1 (opens _ _ is).2 fit founded kind
/-- More declarations leave what makes the values of quotients as it is. -/
theorem World.grown_made {world : World} : ∀ {added : List (Int × Entry)}, (world.grown added).made = world.made := fun {added} => by
  induction added generalizing world with
  | nil => rfl
  | cons one rest ih => exact ih (world := world.with one.1 one.2.1 one.2.2)

namespace Quotients
variable {equality quotient maker lifter inducter : Int}
/-- The four, under their ids. -/
def parts (equality quotient maker lifter inducter : Int) : List (Int × Entry) := [quotient, maker, lifter, inducter].zip (entries equality quotient maker)
theorem former_formed : Fit world [] 0 former ∧ former.Founded world := by constructor <;> simp [Fit, former, Term.Founded, Term.named]
theorem of_formed (known : world.Knows quotient 1) : Fit world [] 0 (of quotient) ∧ (of quotient).Founded world := by
  obtain ⟨declared, is, long⟩ := known
  constructor
  · simp [Fit, of, quotiented, Term.applied, is, long]
  · simp [of, quotiented, Term.applied, Term.Founded, Term.named, is]
theorem lift_formed (known : world.Knows quotient 1) (equal : world.Knows equality 1) : Fit world [] 0 (lift equality quotient) ∧ (lift equality quotient).Founded world := by
  obtain ⟨declared, is, long⟩ := known; obtain ⟨declared', is', long'⟩ := equal
  constructor
  · simp [Fit, lift, quotiented, Term.applied, is, long, is', long']
  · simp [lift, quotiented, Term.applied, Term.Founded, Term.named, is, is']
theorem induct_formed (known : world.Knows quotient 1) (made : world.Knows maker 1) : Fit world [] 0 (induct quotient maker) ∧ (induct quotient maker).Founded world := by
  obtain ⟨declared, is, long⟩ := known; obtain ⟨declared', is', long'⟩ := made
  constructor
  · simp [Fit, induct, quotiented, Term.applied, is, long, is', long']
  · simp [induct, quotiented, Term.applied, Term.Founded, Term.named, is, is']
/-- Each of the four is well formed in the world that has those before it. -/
theorem formed {count : Nat} (equal : world.Knows equality 1) (opens : world.Opens ((parts equality quotient maker lifter inducter).take count)) (place : Nat) (one : Int × Entry) (is : ((parts equality quotient maker lifter inducter).take count)[place]? = some one) :
    one.2.2 = none ∧ (Fit (world.grown (((parts equality quotient maker lifter inducter).take count).take place)) [] 0 one.2.1.type ∧ one.2.1.type.Founded (world.grown (((parts equality quotient maker lifter inducter).take count).take place))) ∧
      ∀ good, Direct good one.2.1.kind := by
  have low : place < count := by
                             rcases Nat.lt_or_ge place count with low | high
                             · exact low
                             · rw [List.getElem?_take, ite_eq_right (by omega)] at is; cases is
  have here : (parts equality quotient maker lifter inducter)[place]? = some one := by rwa [List.getElem?_take, ite_eq_left low] at is
  have equal' := opens.knows (start := 0) (id := equality) (count := 1) (by simpa [World.grown] using equal) place
  rw [Nat.zero_add] at equal'
  have quotient_known (some_ : 0 < place) := opens.knows_added (place := 0) (later := place) (one := (quotient, ⟨["u"], former, .postulate⟩, none)) (by rw [List.getElem?_take, ite_eq_left (by omega)]; rfl) some_
  have maker_known (two : 1 < place) := opens.knows_added (place := 1) (later := place) (one := (maker, ⟨["u"], of quotient, .postulate⟩, none)) (by rw [List.getElem?_take, ite_eq_left (by omega)]; rfl) two
  match place, here with
  | 0, here => cases here; exact ⟨rfl, former_formed, fun _ => .postulate⟩
  | 1, here => cases here; exact ⟨rfl, of_formed (quotient_known (by omega)), fun _ => .postulate⟩
  | 2, here => cases here; exact ⟨rfl, lift_formed (quotient_known (by omega)) equal', fun _ => .quotient⟩
  | 3, here => cases here; exact ⟨rfl, induct_formed (quotient_known (by omega)) (maker_known (by omega)), fun _ => .quotient⟩
/-- So many of the four leave the world settled, and the last one's type is well formed in it. -/
theorem settles (settled : world.Settled) (equal : world.Knows equality 1) (count : Nat) (opens : world.Opens ((parts equality quotient maker lifter inducter).take count)) : (world.grown ((parts equality quotient maker lifter inducter).take count)).Settled := by
  have := settled.each opens (fun place one is => let ⟨a, b, c⟩ := formed equal opens place one is; ⟨a, b.1, b.2, c _⟩) count
  rwa [List.take_take, Nat.min_self] at this
end Quotients
rests_on Quotients.settles
rests_on World.Settled.each

/-- What makes a quotient's values is nothing that well-formed terms ask of. -/
theorem fit_making {maker : Option Int} {types : List Term} : ∀ {depth : Nat} {term : Term}, Fit { world with made := maker } types depth term ↔ Fit world types depth term := by
  intro depth term
  induction term generalizing depth <;> simp_all [Fit]
end Language.Kernel
