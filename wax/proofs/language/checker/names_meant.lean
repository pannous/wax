/- The constants that names mean: each looked up in the environment, none changed. -/
import new_lists
import enrolling
import leveled
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
variable {world : World} {r : Roll}

list_joined text_list "text"
list_news texts_of_places int_list "int" text_list "text"

/-- The id a name stands for, or 0. -/
theorem place_is (depth : Nat) (name : String) (state : State) (h : Enrolled world r state.objects) :
    Calls (checking depth) (key% "place (Environment, text) -> int") [.object r.record, .text name] state (Right fun value after => after = state ∧ ∃ n : Int, value = .int n) := by
  refine Calls.right (function := function% "place (Environment, text) -> int") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward named_id_is depth name _ (by exact h)
  rintro _ _ ⟨rfl, rfl | ⟨n, rfl⟩⟩
  · straight [↓id_absent.calls]
  · straight [↓(id_there _).calls]
/-- A name is a constant without levels, of the id it stands for or of none. -/
theorem named_meant (depth : Nat) {own : Nat → Bool} {b : Nat} {fields : List (String × Value)} {name : String} (state : State) (old : Old own state.objects) (h : Enrolled world r state.objects) (building : state.objects[b]? = some (.record "Building" fields)) (e : fields.lookup "e" = some (.object r.record)) :
    Calls (checking depth) (key% "named (Building, text) -> Term") [.object b, .text name] state (Adds own state fun seen value => ∃ id : Int, Held seen (.constant id []) value) := by
  obtain ⟨locals, globals, objects, output⟩ := state
  have constant : ∀ less locals, Calls (checking less) (key% "constant_of (Environment, text, list<Level>) -> Term") [.object r.record, .text name, .object objects.length] (State.mk locals globals (objects ++ [.list []]) output)
      (Adds own (State.mk locals globals (objects ++ [.list []]) output) fun seen value => ∃ id : Int, Held seen (.constant id []) value) := fun less locals => by
    refine Calls.right (function := function% "constant_of (Environment, text, list<Level>) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
    straight []
    onward place_is depth name (State.mk _ _ _ _) (by exact h.beside _)
    rintro _ _ ⟨rfl, n, rfl⟩
    straight []
    have old' : Old own (objects ++ [.list []]) := fun address is => Nat.lt_of_lt_of_le (old address is) (by simp)
    have made locals := constant_made (levels := []) n name (State.hiding own (State.mk locals globals (objects ++ [.list []]) output)) ⟨objects.length, rfl, shown_at List.getElem?_concat_length (by cases is : own objects.length with | false => rfl | true => exact absurd (old _ is) (Nat.lt_irrefl _))⟩
    ending (Calls.adds (own := own) (holds := (Held · (.constant n []))) (Calls.among (places := own) (state := State.mk _ globals (objects ++ [Object.list []]) output) (made _) (fun sees held => held.seen sees) old'))
    rintro value _ ⟨more, rfl, held⟩
    exact ⟨more, rfl, n, held⟩
  refine Calls.right (function := function% "named (Building, text) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is building, e]
  ending constant depth _
  rintro value _ ⟨more, rfl, id, held⟩
  exact ⟨[.list []] ++ more, by simp, id, held⟩
rests_on named_meant
/-- So are they all, in turn. -/
theorem names_meant (depth : Nat) {b list : Nat} {fields : List (String × Value)} {names : List String} (state : State) (h : Enrolled world r state.objects) (there : state.objects[list]? = some (.list (names.map .text))) (building : state.objects[b]? = some (.record "Building" fields)) (e : fields.lookup "e" = some (.object r.record)) :
    Calls (checking depth) (key% "map (list<text>, (text) -> Term) -> list<Term>") [.object list, .function (key% "λ (fn λ<Building>, text) -> Term" ∈ "shortcut_fixed (Building, Shortcut, text, list<text>) -> ø") [(variable% "b" ∈ "shortcut_fixed (Building, Shortcut, text, list<text>) -> ø", .object b)]] state
      (Adds r.own state fun seen value => ∃ ids : List Int, ids.length = names.length ∧ AllHeld seen (ids.map (.constant · [])) value) := by
  have walks (value : Value) : Gives exported (key% "walked (list<text>) -> list<text>") [value] value := by word_does []
  obtain ⟨locals0, globals, objects, output⟩ := state
  have old : Old r.own objects := fun address is => let ⟨p, among⟩ := Roll.own_is.mp is; h.inside p _ among
  have own_out : r.own objects.length = false := by
    cases is : r.own objects.length
    · rfl
    · exact absurd (old _ is) (Nat.lt_irrefl _)
  have each : ∀ less name more locals own', Old own' (objects ++ more) → Calls (checking less) (key% "λ (fn λ<Building>, text) -> Term" ∈ "shortcut_fixed (Building, Shortcut, text, list<text>) -> ø") [.text name] (State.mk locals globals (objects ++ more) output)
      (Adds own' (State.mk locals globals (objects ++ more) output) fun seen value => ∃ id : Int, Held seen (.constant id []) value) [(variable% "b" ∈ "shortcut_fixed (Building, Shortcut, text, list<text>) -> ø", .object b)] := fun less name more locals own' old' => by
    refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
    straight []
    ending named_meant depth (State.mk _ _ _ _) (by exact old') (h.beside more) (kept more building) e
    rintro value _ ⟨new, rfl, is⟩; exact ⟨new, rfl, is⟩
  refine Calls.right (function := function% "map (list<text>, (text) -> Term) -> list<Term>") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [↓(walks _).calls]
  refine (text_list_count _ (by exact kept _ there) _).mpr ?_
  refine ⟨_, rfl, Meets.times (fun done now => now.read (variable% "held·" ∈ "map (list<text>, (text) -> Term) -> list<Term>") = some (.object list) ∧ now.read (variable% "f" ∈ "map (list<text>, (text) -> Term) -> list<Term>") = some (.function (key% "λ (fn λ<Building>, text) -> Term" ∈ "shortcut_fixed (Building, Shortcut, text, list<text>) -> ø") [(variable% "b" ∈ "shortcut_fixed (Building, Shortcut, text, list<text>) -> ø", .object b)]) ∧
    now.read (variable% "out" ∈ "map (list<text>, (text) -> Term) -> list<Term>") = some (.object objects.length) ∧ now.globals = globals ∧ now.world = output ∧ Filling id (fun _ seen value => ∃ id : Int, Held seen (.constant id []) value) r.own objects done now.objects) names.length (by simp) ?_ ⟨by reads, by reads, by reads, rfl, rfl, by simpa only [State.counting, write_objects] using Filling.first rfl⟩ ?_⟩
  · rintro done ⟨locals, _, _, _⟩ within ⟨held_is, f_is, out_is, rfl, rfl, results, more, rfl, rfl, all⟩
    simp only [id_eq] at held_is f_is out_is all ⊢
    generalize ends : Post.onValue _ _ = post
    turning [held_is, f_is, out_is]
    subst ends
    onward text_list_item _ _ (by exact kept _ there)
    rintro item _ ⟨rfl, -, is⟩
    have is := is (by simp)
    rw [show ((results.length : Int) + 1 - 1).toNat = results.length by omega, List.getElem?_map] at is
    obtain ⟨name, name_at, rfl⟩ := Option.map_eq_some_iff.mp is
    turning [held_is, f_is, out_is]
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    have old' : Old (withOut r.own objects.length) (objects ++ Object.list results :: more) := withOut_old old
    onward each depth name (.list results :: more) _ _ old'
    rintro value _ ⟨new, rfl, made⟩
    turning [held_is, f_is, out_is]
    onward term_list_add _ _ (by simp : (objects ++ Object.list results :: more ++ new)[objects.length]? = some (.list results))
    rintro _ _ rfl
    rw [List.append_assoc, List.cons_append, listed_other]
    turning [read_made, write_made]
    exact ⟨⟨held_is, f_is, out_is, Filling.next (flat := id) (holds := fun _ seen value => ∃ id : Int, Held seen (.constant id []) value) (fun sees is => is.imp fun _ held => held.seen sees) old all made rfl⟩, rfl⟩
  · rintro ⟨locals, _, _, _⟩ ⟨held_is, f_is, out_is, rfl, rfl, results, more, rfl, long, all⟩
    simp only [id_eq] at held_is f_is out_is all ⊢
    turning [out_is]
    have there' : (hide r.own (objects ++ Object.list results :: more))[objects.length]? = some (.list results) := shown_at (by simp) own_out
    obtain ⟨ids, id_long, ids_are⟩ : ∃ ids : List Int, ids.length = results.length ∧ ∀ (place : Nat) id, ids[place]? = some id → ∃ value, results[place]? = some value ∧ Held (hide r.own (objects ++ Object.list results :: more)) (.constant id []) value := by
      have made : ∀ value ∈ results, ∃ id : Int, Held (hide r.own (objects ++ Object.list results :: more)) (.constant id []) value := fun value among => by
        obtain ⟨place, at_⟩ := List.getElem?_of_mem among
        exact (all place value at_).imp fun _ held => held.seen withOut_fewer
      generalize hide r.own (objects ++ Object.list results :: more) = seen at made
      clear all long there' held_is f_is out_is each old own_out h there building
      induction results with
      | nil => exact ⟨[], rfl, by simp⟩
      | cons value results ih =>
        obtain ⟨id, held⟩ := made value (.head _)
        obtain ⟨ids, long, each⟩ := ih fun value among => made value (.tail _ among)
        refine ⟨id :: ids, by simp [long], fun place other at_ => ?_⟩
        cases place with
        | zero => simp at at_; subst at_; exact ⟨value, by simp, held⟩
        | succ place => simpa using each place other (by simpa using at_)
    refine ⟨ids, id_long.trans long, objects.length, results, rfl, there', by simp [id_long], fun place term is => ?_⟩
    rw [List.getElem?_map] at is
    obtain ⟨id, at_, rfl⟩ := Option.map_eq_some_iff.mp is
    exact ids_are place id at_
rests_on names_meant
end Language.Kernel
