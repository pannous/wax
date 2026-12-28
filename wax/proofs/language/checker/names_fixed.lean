/- A name stands for one id, however often it is asked for: more objects beside the environment change nothing of it. -/
import names_meant
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
variable {world : World} {r : Roll}

/-- A map from names, among more objects, is as it was. -/
theorem names_kept {keys : List String} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} {objects : List Object} (h : MapOf "map<text, int>" objects keys values map places) (more : List Object) : MapOf "map<text, int>" (objects ++ more) keys values map places := by
  obtain ⟨a, b, c, ⟨slots, d, e⟩, f⟩ := h
  exact ⟨kept more a, kept more b, kept more c, ⟨slots, d, kept more e⟩, f⟩
/-- What a map of the environment's names gives for one of them is fixed. -/
theorem name_fixed {fits : String → Int → Prop} {m : MapPlaces} {objects : List Object} (h : Naming.Names fits objects m) (name : String) : ∃ value, (value = .nothing ∨ ∃ n : Int, value = .int n) ∧ ∀ depth locals globals output more,
    Calls (checking depth) (key% "get (map<text, int>, text) -> int?") [.object m.1, .text name] (State.mk locals globals (objects ++ more) output) (Right fun got after => after = State.mk locals globals (objects ++ more) output ∧ got = value) := by
  obtain ⟨keys, values, is, all, -⟩ := h
  have single : keys.Nodup := let ⟨_, _, _, ⟨_, ⟨_, _, single⟩, _⟩, _⟩ := is; single
  obtain ⟨value, got⟩ : ∃ value, Got keys values name value := by
    by_cases among : name ∈ keys
    · obtain ⟨place, there⟩ := List.getElem?_of_mem among
      have low := (List.getElem?_eq_some_iff.mp there).1
      have long : keys.length = values.length := is.2.2.2.2.2.2.2
      exact ⟨values[place]'(long ▸ low), .inr ⟨place, there, List.getElem?_eq_getElem _⟩⟩
    · exact ⟨.nothing, .inl ⟨rfl, among⟩⟩
  refine ⟨value, got.imp (·.1) fun ⟨_, _, there⟩ => all _ (List.mem_of_getElem? there), fun depth locals globals output more => ?_⟩
  refine Calls.rightly (ids_got depth name _ (by exact names_kept is more)) ?_
  rintro other _ ⟨rfl, given⟩
  exact ⟨rfl, given.one single got⟩
/-- And so is what the environment gives, asking them in turn. -/
theorem named_id_fixed {objects : List Object} (h : Enrolled world r objects) (name : String) : ∃ value, (value = .nothing ∨ ∃ n : Int, value = .int n) ∧ ∀ depth locals globals output more,
    Calls (checking depth) (key% "named_id (Environment, text) -> int?") [.object r.record, .text name] (State.mk locals globals (objects ++ more) output) (Right fun got after => after = State.mk locals globals (objects ++ more) output ∧ got = value) := by
  obtain ⟨fields, there, is⟩ := h.facts .record
  obtain ⟨own, own_is, own_got⟩ := name_fixed (h.facts .ids) name
  obtain ⟨outer, outer_is, outer_got⟩ := name_fixed (h.facts .outer) name
  obtain ⟨core, core_is, core_got⟩ := name_fixed (h.facts .core) name
  have part (more : List Object) := part_is (kept more there)
  rcases own_is with rfl | ⟨n, rfl⟩
  · rcases outer_is with rfl | ⟨n, rfl⟩
    · refine ⟨core, core_is, fun depth locals globals output more => Calls.right (function := function% "named_id (Environment, text) -> int?") (by known) (by known) (by rfl) fun depth _ => ?_⟩
      straight [part more, is.ids]
      onward own_got depth _ _ _ more
      rintro _ _ ⟨rfl, rfl⟩
      straight [↓id_absent.calls, part more, is.outer]
      onward outer_got depth _ _ _ more
      rintro _ _ ⟨rfl, rfl⟩
      straight [↓id_absent.calls, part more, is.core]
      onward core_got depth _ _ _ more
      rintro _ _ ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · refine ⟨.int n, .inr ⟨n, rfl⟩, fun depth locals globals output more => Calls.right (function := function% "named_id (Environment, text) -> int?") (by known) (by known) (by rfl) fun depth _ => ?_⟩
      straight [part more, is.ids]
      onward own_got depth _ _ _ more
      rintro _ _ ⟨rfl, rfl⟩
      straight [↓id_absent.calls, part more, is.outer]
      onward outer_got depth _ _ _ more
      rintro _ _ ⟨rfl, rfl⟩
      straight [↓(id_there _).calls]
  · refine ⟨.int n, .inr ⟨n, rfl⟩, fun depth locals globals output more => Calls.right (function := function% "named_id (Environment, text) -> int?") (by known) (by known) (by rfl) fun depth _ => ?_⟩
    straight [part more, is.ids]
    onward own_got depth _ _ _ more
    rintro _ _ ⟨rfl, rfl⟩
    straight [↓(id_there _).calls]
/-- Among these objects the name stands for this id. -/
def Meant (r : Roll) (objects : List Object) (name : String) (id : Int) : Prop := ∀ depth locals globals output more,
  Calls (checking depth) (key% "place (Environment, text) -> int") [.object r.record, .text name] (State.mk locals globals (objects ++ more) output) (Right fun value after => after = State.mk locals globals (objects ++ more) output ∧ value = .int id)
theorem Meant.more {objects : List Object} {name : String} {id : Int} (h : Meant r objects name id) (more : List Object) : Meant r (objects ++ more) name id := fun depth locals globals output others => by
  rw [List.append_assoc]; exact h depth locals globals output _
theorem name_meant {objects : List Object} (h : Enrolled world r objects) (name : String) : ∃ id, Meant r objects name id := by
  obtain ⟨value, is, got⟩ := named_id_fixed h name
  refine ⟨match value with | .int n => n | _ => 0, fun depth locals globals output more => ?_⟩
  refine Calls.right (function := function% "place (Environment, text) -> int") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward got depth _ _ _ more
  rintro _ _ ⟨rfl, rfl⟩
  rcases is with rfl | ⟨n, rfl⟩
  · straight [↓id_absent.calls]
  · straight [↓(id_there _).calls]
/-- The constant of a name, without levels, is of the id the name stands for. -/
theorem constant_fixed (depth : Nat) {own : Nat → Bool} {name : String} {id : Int} {locals globals : List (String × Value)} {objects : List Object} {output : Host.World} (meant : Meant r objects name id) (old : Old own objects) :
    Calls (checking depth) (key% "constant_of (Environment, text, list<Level>) -> Term") [.object r.record, .text name, .object objects.length] (State.mk locals globals (objects ++ [.list []]) output)
      (Adds own (State.mk locals globals (objects ++ [.list []]) output) fun seen value => Held seen (.constant id []) value) := by
  refine Calls.right (function := function% "constant_of (Environment, text, list<Level>) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward meant depth _ _ _ _
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  have old' : Old own (objects ++ [.list []]) := fun address is => Nat.lt_of_lt_of_le (old address is) (by simp)
  have made locals := constant_made (levels := []) id name (State.hiding own (State.mk locals globals (objects ++ [.list []]) output)) ⟨objects.length, rfl, shown_at List.getElem?_concat_length (by cases is : own objects.length with | false => rfl | true => exact absurd (old _ is) (Nat.lt_irrefl _))⟩
  ending (Calls.adds (own := own) (holds := (Held · (.constant id []))) (Calls.among (places := own) (state := State.mk _ globals (objects ++ [Object.list []]) output) (made _) (fun sees held => held.seen sees) old'))
  rintro value _ ⟨more, rfl, held⟩
  exact ⟨more, rfl, held⟩
theorem named_fixed (depth : Nat) {own : Nat → Bool} {b : Nat} {fields : List (String × Value)} {name : String} {id : Int} (state : State) (meant : Meant r state.objects name id) (old : Old own state.objects) (building : state.objects[b]? = some (.record "Building" fields)) (e : fields.lookup "e" = some (.object r.record)) :
    Calls (checking depth) (key% "named (Building, text) -> Term") [.object b, .text name] state (Adds own state fun seen value => Held seen (.constant id []) value) := by
  obtain ⟨locals, globals, objects, output⟩ := state
  refine Calls.right (function := function% "named (Building, text) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is building, e]
  ending constant_fixed depth (by exact meant) (by exact old)
  rintro value _ ⟨more, rfl, held⟩
  exact ⟨[.list []] ++ more, by simp, held⟩
rests_on named_fixed
rests_on name_meant
end Language.Kernel
