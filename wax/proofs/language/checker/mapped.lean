/- Whether one of a list is as asked, and lists of a check's own beside the checker. -/
import headers
import slotting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' types'' : List Term} {s : Site} {objects after last : List Object}

/-- Whether one of a list is as asked, where each question may make new objects: a yes means what a yes of one of them does. -/
syntax "list_asks " ident str : command
set_option hygiene false in  -- rintro takes `rfl` for the equality only by its bare name
open Lean in
macro_rules
  | `(list_asks $name $item) => do
    let of := item.getString
    let any := Syntax.mkStrLit s!"any (list<{of}>, ({of}) -> bool) -> bool"
    let sought := Syntax.mkStrLit s!"index_where (list<{of}>, ({of}) -> bool) -> position"
    let named (part : String) := Lean.mkIdentFrom name (name.getId.appendAfter part)
    `(theorem $(named "_any") {means : Prop} {list : Nat} {items : List Value} {test : String} {held : List (String × Value)} (state : State) (listed : state.objects[list]? = some (.list items))
          (each : ∀ item ∈ items, ∀ (more : List Object) (locals : List (String × Value)), Calls exported test [item] (State.mk locals state.globals (state.objects ++ more) state.world) (Right (Yes means (State.mk locals state.globals (state.objects ++ more) state.world))) held) :
          Calls exported (key% $any) [.object list, .function test held] state (Right (Yes means state)) := by
        have searched (locals : List (String × Value)) : Calls exported (key% $sought) [.object list, .function test held] (State.mk locals state.globals state.objects state.world)
            (Right fun value after => ∃ (found : Int) (more : List Object), value = .int found ∧ after = State.mk locals state.globals (state.objects ++ more) state.world ∧ (found > 0 → means)) := by
          refine Calls.plainly (function := _) (by known) (by rfl) ?_
          straight []
          refine Meets.loop (fun rest now => ∃ done : Nat, rest + done = items.length ∧ now.read (variable% "at" ∈ $sought) = some (.int done) ∧ now.read (variable% "xs" ∈ $sought) = some (.object list) ∧ now.read (variable% "fits" ∈ $sought) = some (.function test held) ∧
            now.globals = state.globals ∧ now.world = state.world ∧ ∃ more, now.objects = state.objects ++ more) ?_ items.length _ ⟨0, by omega, by reads, by reads, by reads, rfl, rfl, [], by simp⟩
          rintro rest ⟨locals, _, _, _⟩ ⟨done, whole, at_is, xs_is, fits_is, rfl, rfl, more, rfl⟩
          have listed := kept more listed
          have counts := fun locals post => $(named "_count") (State.mk locals state.globals (state.objects ++ more) state.world) listed post
          turning [at_is, xs_is, fits_is, ↓counts, ↓(below _ _).calls, ↓(added _ _).calls]
          intro inside
          onward $(named "_item") _ _ (by exact listed)
          rintro item _ ⟨rfl, among, -⟩
          turning [at_is, xs_is, fits_is]
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          onward each _ among more _
          rintro _ _ ⟨yes, others, rfl, rfl, means⟩
          turning [read_made, write_made]
          exact ⟨fun yes_is => ⟨⟨more ++ others, by simp⟩, means yes_is⟩, fun _ => ⟨rest - 1, by omega, done + 1, by omega, by simp, xs_is, fits_is, more ++ others, by simp⟩⟩
        refine Calls.plainly (function := _) (by known) (by rfl) ?_
        straight []
        onward searched _
        rintro _ _ ⟨found, more, rfl, rfl, is⟩
        straight [↓(above _ _).calls]
        exact ⟨_, more, rfl, rfl, by simpa using is⟩)
list_asks term_list "Term"

/-! ### Lists of a check's own -/

/-- What is made after an object is seen from where its place changes too. -/
theorem Site.with_more {news places : List Nat} (high : ∀ place ∈ news, objects.length ≤ place) (more : List Object) : Sees ((s.with places).seen objects) ((s.with (news ++ places)).seen (objects ++ more)) := by
  intro address object there shown
  simp only [Site.seen, hide, List.getElem?_mapIdx, Option.map_eq_some_iff] at there ⊢
  obtain ⟨object', at_, is⟩ := there
  refine ⟨object', (List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1).trans at_, ?_⟩
  have low := (List.getElem?_eq_some_iff.mp at_).1
  split at is
  · exact absurd is.symm shown
  · next out =>
    rw [ite_eq_right ?_]; exact is
    rw [Site.own_is, Site.with_owned, List.mem_append] at out ⊢
    rintro (in_ | in_)
    · exact out (.inl in_)
    · rcases List.mem_append.mp in_ with new | old
      · exact absurd (high _ new) (by omega)
      · exact out (.inr old)
/-- A run beside more than there was before, told from before. -/
theorem Since.beyond {news places : List Nat} {more : List Object} (first : Since world types (s.with places) objects types' after) (high : ∀ place ∈ news, after.length ≤ place)
    (next : Since world types' (s.with (news ++ places)) (after ++ more) types'' last) : Since world types (s.with places) objects types'' last := by
  obtain ⟨⟨a, rfl⟩, sees, stands⟩ := first
  obtain ⟨⟨b, rfl⟩, sees', stands'⟩ := next
  have apart := stands'.checking.apart
  rw [Site.with_owned, List.nodup_append] at apart
  exact ⟨⟨a ++ b, by simp⟩, fun there shown => Site.with_sees (fun _ is => List.mem_append_right _ is) (sees' (Site.with_more high more (sees there shown) shown) shown) shown,
    stands'.with_fewer (fun _ is => List.mem_append_right _ is) (List.nodup_append.mp apart.2.1).2.1⟩
/-- What changed and changes no more is an object like all the others. -/
theorem Beside.outside {news held : List (Nat × Object)} (h : Beside world types s (news ++ held) objects) {place : Nat} {object : Object} (among_ : (place, object) ∈ news) : ((s.by held).seen objects)[place]? = some object := by
  have there := h.is (List.mem_append_left held among_)
  have apart := h.stands.checking.apart
  rw [Site.by, Site.with_owned, List.nodup_append, List.map_append] at apart
  simp only [Site.seen, hide, List.getElem?_mapIdx, there, Option.map_some, Option.some.injEq]
  refine ite_eq_right ?_
  rw [Site.own_is, Site.by, Site.with_owned, List.mem_append]
  have mine : place ∈ news.map (·.1) := List.mem_map_of_mem (f := (·.1)) among_
  rintro (in_ | in_)
  · exact apart.2.2 _ in_ _ (List.mem_append_left _ mine) rfl
  · exact (List.nodup_append.mp apart.2.1).2.2 _ mine _ in_ rfl
theorem Beside.drops {news held : List (Nat × Object)} (h : Beside world types s (news ++ held) objects) : Beside world types s held objects := by
  have apart := h.stands.checking.apart
  rw [Site.by, Site.with_owned, List.nodup_append, List.map_append] at apart
  exact h.fewer (fun _ is => List.mem_append_right _ is) (List.nodup_append.mp apart.2.1).2.1
rests_on Since.beyond
rests_on Beside.outside
rests_on Beside.drops
end Language.Kernel
