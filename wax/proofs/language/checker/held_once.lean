/- A list of wax holds one list of terms at most, and what a call leaves is all that any number of accounts say of it. -/
import tells
import beside
import one_term
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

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
