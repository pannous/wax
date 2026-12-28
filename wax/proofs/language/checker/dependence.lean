/- Which declarations a declaration depends on, and which axioms the kernel keeps for it: nothing here speaks of the program. -/
namespace Language.Kernel

/-- What a declaration depends on: the constants it names, and whether it rests on itself, as an axiom does. -/
structure Dependence where
  names : Int → Prop
  own : Prop
abbrev Dependences := Int → Option Dependence
/-- The list kept for each id: axioms, one of which may since have been kept by a declaration, whose own list stands for it then. -/
abbrev Rests := Int → List Int

/-- One declaration names another. -/
def Dependences.Names (all : Dependences) (id used : Int) : Prop := ∃ one, all id = some one ∧ one.names used
/-- What a declaration comes to through the names in it, itself included. -/
inductive Dependences.Reaches (all : Dependences) : Int → Int → Prop
  | here {id} : all.Reaches id id
  | through {id used last} : all.Names id used → all.Reaches used last → all.Reaches id last
def Dependences.Own (all : Dependences) (id : Int) : Prop := ∃ one, all id = some one ∧ one.own
/-- What the kernel says an id rests on: an axiom in its list that rests on itself, any other by its own list. -/
inductive Rests.Finds (kept : Rests) : Int → Int → Prop
  | here {id} : id ∈ kept id → kept.Finds id id
  | through {id axiom_ last} : axiom_ ∈ kept id → axiom_ ≠ id → kept.Finds axiom_ last → kept.Finds id last

/-- The lists say what the declarations rest on: exactly the axioms they come to, and no declaration comes back to itself. -/
structure Rests.Exact (kept : Rests) (all : Dependences) : Prop where
  finds : ∀ id last, kept.Finds id last ↔ all.Reaches id last ∧ all.Own last
  within : ∀ id, ∀ one ∈ kept id, all.Reaches id one
  founded : WellFounded fun used id => all.Names id used

/-- One id's list written again: it rests on itself where it is its own, and on what the names in it rest on. -/
structure Rests.Noted (kept : Rests) (id : Int) (one : Dependence) (after : Rests) : Prop where
  apart : ∀ other, other ≠ id → after other = kept other
  here : ∀ last, last ∈ after id ↔ one.own ∧ last = id ∨ ∃ used, one.names used ∧ kept.Finds used last

def Dependences.with (all : Dependences) (id : Int) (one : Dependence) : Dependences := fun other => if other = id then some one else all other

variable {all : Dependences} {kept after : Rests} {id : Int} {one : Dependence}
theorem Dependences.Reaches.then {a b c : Int} (h : all.Reaches a b) (k : all.Reaches b c) : all.Reaches a c := by
  induction h with
  | here => exact k
  | through names _ ih => exact .through names (ih k)
theorem Dependences.names_with {other used : Int} (apart : other ≠ id) : (all.with id one).Names other used ↔ all.Names other used := by simp [Dependences.Names, Dependences.with, apart]
theorem Dependences.names_here {used : Int} : (all.with id one).Names id used ↔ one.names used := by simp [Dependences.Names, Dependences.with]
theorem Dependences.own_with {other : Int} (apart : other ≠ id) : (all.with id one).Own other ↔ all.Own other := by simp [Dependences.Own, Dependences.with, apart]
theorem Dependences.own_here : (all.with id one).Own id ↔ one.own := by simp [Dependences.Own, Dependences.with]
/-- What does not come to an id comes to the same as before. -/
theorem Dependences.Reaches.same {a b : Int} (apart : ¬ all.Reaches a id) (h : (all.with id one).Reaches a b) : all.Reaches a b := by
  induction h with
  | here => exact .here
  | @through a used b names _ ih =>
    have other : a ≠ id := fun is => apart (is ▸ .here)
    have names := (names_with other).mp names
    exact .through names (ih fun back => apart (.through names back))
/-- A way in the larger one is a way in the old one, or goes through the id. -/
theorem Dependences.Reaches.split {a b : Int} (h : (all.with id one).Reaches a b) : all.Reaches a b ∨ all.Reaches a id ∧ (all.with id one).Reaches id b := by
  induction h with
  | here => exact .inl .here
  | @through a used b names rest ih =>
    by_cases is : a = id
    · subst is; exact .inr ⟨.here, .through names rest⟩
    · have names := (names_with is).mp names
      rcases ih with old | ⟨to, from_⟩
      · exact .inl (.through names old)
      · exact .inr ⟨.through names to, from_⟩
theorem Dependences.Reaches.more {a b : Int} (names : ∀ used, all.Names id used → one.names used) (h : all.Reaches a b) : (all.with id one).Reaches a b := by
  induction h with
  | here => exact .here
  | @through a used b step _ ih =>
    refine .through ?_ ih
    by_cases is : a = id
    · subst is; exact names_here.mpr (names _ step)
    · exact (names_with is).mpr step

/-- One id noted, whose names come to nothing that comes back to it: the lists are exact again, and there is still no circle. An id already named was an axiom of its own. -/
theorem Rests.Exact.noted (h : kept.Exact all) (noted : kept.Noted id one after) (apart : ∀ used, one.names used → ¬ all.Reaches used id) (names : ∀ used, all.Names id used → one.names used) (waited : all.Own id ∨ ∀ other, all.Reaches other id → other = id) : after.Exact (all.with id one) := by
  have within : ∀ x, ∀ b ∈ after x, (all.with id one).Reaches x b := by
    intro x b among
    by_cases is : x = id
    · subst is
      rcases (noted.here b).mp among with ⟨_, rfl⟩ | ⟨used, named, finds⟩
      · exact .here
      · exact .through (Dependences.names_here.mpr named) (((h.finds _ _).mp finds).1.more names)
    · rw [noted.apart x is] at among; exact (h.within x b among).more names
  have still {y a : Int} (far : ¬ all.Reaches y id) (finds : kept.Finds y a) : after.Finds y a := by
    induction finds with
    | here among => exact .here (by rwa [noted.apart _ (fun is => far (is ▸ .here))])
    | through among other _ ih => exact .through (by rwa [noted.apart _ (fun is => far (is ▸ .here))]) other (ih fun back => far ((h.within _ _ among).then back))
  have from_id {a : Int} (reaches : (all.with id one).Reaches id a) (own : (all.with id one).Own a) : after.Finds id a := by
    by_cases is : a = id
    · subst is; exact .here ((noted.here a).mpr (.inl ⟨Dependences.own_here.mp own, rfl⟩))
    · cases reaches with
      | here => exact absurd rfl is
      | through step rest =>
        have named := Dependences.names_here.mp step
        have far := apart _ named
        have old := rest.same far
        have own := (Dependences.own_with is).mp own
        refine .through ((noted.here a).mpr (.inr ⟨_, named, (h.finds _ _).mpr ⟨old, own⟩⟩)) is (still (fun back => far (old.then back)) ((h.finds _ _).mpr ⟨.here, own⟩))
  have over {x a : Int} (to : kept.Finds x id) (rest : after.Finds id a) : after.Finds x a := by
    generalize is : id = last at to
    induction to with
    | here _ => subst is; exact rest
    | @through x b _ among other _ ih =>
      by_cases same : x = id
      · subst same; exact rest
      · exact .through (by rwa [noted.apart x same]) other (ih is)
  have again {x a : Int} (apart' : a ≠ id) (own : (all.with id one).Own a) (finds : kept.Finds x a) : after.Finds x a := by
    induction finds with
    | here among => exact .here (by rwa [noted.apart _ apart'])
    | @through x b a among other rest ih =>
      by_cases same : x = id
      · subst same; exact from_id (((h.finds _ _).mp (.through among other rest)).1.more names) own
      · exact .through (by rwa [noted.apart x same]) other (ih apart' own)
  refine ⟨fun x a => ⟨fun finds => ?_, fun ⟨reaches, own⟩ => ?_⟩, within, ⟨fun x => ?_⟩⟩
  · induction finds with
    | @here a among =>
      refine ⟨.here, ?_⟩
      by_cases is : a = id
      · subst is
        rcases (noted.here a).mp among with ⟨own, _⟩ | ⟨used, named, finds⟩
        · exact Dependences.own_here.mpr own
        · exact absurd ((h.finds _ _).mp finds).1 (apart _ named)
      · rw [noted.apart a is] at among
        exact (Dependences.own_with is).mpr ((h.finds _ _).mp (.here among)).2
    | through among _ _ ih => exact ⟨(within _ _ among).then ih.1, ih.2⟩
  · by_cases here : x = id
    · subst here; exact from_id reaches own
    · have through_id (to : all.Reaches x id) (rest : (all.with id one).Reaches id a) : after.Finds x a := by
        rcases waited with waits | alone
        · exact over ((h.finds _ _).mpr ⟨to, waits⟩) (from_id rest own)
        · exact absurd (alone x to) here
      by_cases is : a = id
      · subst is
        rcases reaches.split with to | ⟨to, _⟩ <;> exact through_id to .here
      · rcases reaches.split with old | ⟨to, rest⟩
        · exact again is own ((h.finds _ _).mpr ⟨old, (Dependences.own_with is).mp own⟩)
        · exact through_id to rest
  · have far (y : Int) : ¬ all.Reaches y id → Acc (fun used id' => (all.with id one).Names id' used) y := by
      induction h.founded.apply y with
      | intro y _ ih =>
        intro far
        refine ⟨_, fun used step => ?_⟩
        have step := (Dependences.names_with (fun is : y = id => far (by subst is; exact .here))).mp step
        exact ih used step fun back => far (.through step back)
    have here : Acc (fun used id' => (all.with id one).Names id' used) id := ⟨_, fun used step => far used (apart _ (Dependences.names_here.mp step))⟩
    induction h.founded.apply x with
    | intro x _ ih =>
      by_cases is : x = id
      · subst is; exact here
      · exact ⟨_, fun used step => ih used ((Dependences.names_with is).mp step)⟩
/-- Nothing declared, nothing kept. -/
theorem Rests.Exact.none : Rests.Exact (fun _ => []) (fun _ => .none) :=
  ⟨fun _ _ => ⟨fun finds => by cases finds with | here among => simp at among | through among => simp at among, fun ⟨_, _, no, _⟩ => by cases no⟩, nofun, ⟨fun _ => ⟨_, fun _ ⟨_, no, _⟩ => by cases no⟩⟩⟩
end Language.Kernel
