/- An environment stands whatever else is laid beside it: lists being filled come, change and go, and what it tells stays. -/
import whole_environment
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World} {r : Roll}

/-- The roll with these beside its parts. -/
def Roll.with (r : Roll) (beside : List (Nat × Object)) : Roll := { r with beside }
theorem Roll.with_places {p : Part} (apart : p ≠ .beside) (beside : List (Nat × Object)) : (r.with beside).places p = r.places p := by cases p <;> first | rfl | exact absurd rfl apart
theorem Roll.with_own (beside : List (Nat × Object)) (address : Nat) : (r.with beside).own address = true ↔ (∃ p, p ≠ .beside ∧ address ∈ r.places p) ∨ address ∈ beside.map (·.1) := by
  rw [Roll.own_is]
  constructor
  · rintro ⟨p, among⟩
    by_cases is : p = .beside
    · subst is; exact .inr among
    · exact .inl ⟨p, is, Roll.with_places is beside ▸ among⟩
  · rintro (⟨p, is, among⟩ | among)
    · exact ⟨p, (Roll.with_places is beside).symm ▸ among⟩
    · exact ⟨.beside, among⟩
/-- What a part says it says with other things beside, where they show as much. -/
theorem Fact.with_beside {p : Part} {seen seen' objects objects' : List Object} {beside : List (Nat × Object)} (h : Fact world seen objects r p) (apart : p ≠ .beside) (sees : Sees seen seen') (same : ∀ address ∈ r.places p, objects'[address]? = objects[address]?) :
    Fact world seen' objects' (r.with beside) p := by
  have h := h.still sees same
  cases p with
  | beside => exact absurd rfl apart
  | record => obtain ⟨fields, there, is⟩ := h; exact ⟨fields, there, is.log, is.kept, is.courses, is.bridges, is.promised, is.ids, is.outer, is.core, is.axioms, is.taken, is.called, is.heldAs, is.speaks, is.given, is.rolled, is.strict⟩
  | _ => exact h
/-- With other things beside it the environment stands: they are apart from its parts, and show what was shown. -/
theorem Upright.laid {locals globals : List (String × Value)} {output output' : Host.World} {locals' : List (String × Value)} {objects objects' : List Object} {beside : List (Nat × Object)} {waits : Int → Prop} {all : Dependences} (h : Upright world r waits all ⟨locals, globals, objects, output⟩)
    (sees : Sees (r.seen objects) ((r.with beside).seen objects')) (same : ∀ p, p ≠ .beside → ∀ address ∈ r.places p, objects'[address]? = objects[address]?) (listing : Listing beside objects') (apart : ∀ one ∈ beside, ∀ p, p ≠ .beside → one.1 ∉ r.places p) :
    Upright world (r.with beside) waits all ⟨locals', globals, objects', output'⟩ := by
  have away {address : Nat} {p : Part} (among : address ∈ (r.with beside).places .beside) (other : p ≠ .beside) (is : address ∈ (r.with beside).places p) : False := by
    obtain ⟨one, member, rfl⟩ := List.mem_map.mp among
    exact apart one member p other (Roll.with_places other beside ▸ is)
  refine ⟨h.settled, h.counted, ⟨fun p q address one two => ?_, fun p address among => ?_, fun p => ?_⟩, ⟨h.equipped.rows.imp fun _ is => ⟨is.1, is.2.seen sees⟩, h.equipped.constants.seen sees⟩, h.kept.seen sees⟩
  · by_cases hp : p = .beside
    · by_cases hq : q = .beside
      · rw [hp, hq]
      · subst hp; exact (away one hq two).elim
    · by_cases hq : q = .beside
      · subst hq; exact (away two hp one).elim
      · exact h.enrolled.single p q address (Roll.with_places hp beside ▸ one) (Roll.with_places hq beside ▸ two)
  · by_cases hp : p = .beside
    · subst hp
      obtain ⟨one, member, rfl⟩ := List.mem_map.mp among
      exact (List.getElem?_eq_some_iff.mp (listing.2 one member).1).1
    · have among : address ∈ r.places p := Roll.with_places (r := r) hp beside ▸ among
      have low := h.enrolled.inside p address among
      have is := same p hp address among
      rw [List.getElem?_eq_getElem low] at is
      exact (List.getElem?_eq_some_iff.mp is).1
  · by_cases hp : p = .beside
    · subst hp; exact listing
    · exact (h.enrolled.facts p).with_beside hp sees (same p hp)
rests_on Upright.laid
end Language.Kernel
