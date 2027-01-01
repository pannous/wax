/- A list without what comes twice: the keys of a map that gets each item in turn. -/
import joined_lists
import gathering
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A map made beside these objects has exactly these keys, and only it goes on. -/
structure Filled {κ : Type} [Keyed κ] (kind : String) (before : State) (all : List κ) (now : State) : Prop where
  globals : now.globals = before.globals
  world : now.world = before.world
  long : before.objects.length + 4 ≤ now.objects.length
  same : ∀ address, address < before.objects.length → now.objects[address]? = before.objects[address]?
  keyed : ∃ keys values, MapOf kind now.objects keys values (before.objects.length + 3) (before.objects.length, before.objects.length + 1, before.objects.length + 2) ∧ ∀ key, key ∈ keys ↔ key ∈ all
theorem Filled.more {κ : Type} [Keyed κ] {kind : String} {before now after : State} {all : List κ} (h : Filled kind before all now) {key : κ} {value : Value} {keys : List κ} {values : List Value}
    (is : ∀ key, key ∈ keys ↔ key ∈ all) (globals : after.globals = now.globals) (world : after.world = now.world) (count : after.objects.length = now.objects.length)
    (unchanged : ∀ address, address ∉ [before.objects.length, before.objects.length + 1, before.objects.length + 2] → after.objects[address]? = now.objects[address]?)
    (entered : ∃ keys' values', MapOf kind after.objects keys' values' (before.objects.length + 3) (before.objects.length, before.objects.length + 1, before.objects.length + 2) ∧ Entered keys values key value keys' values') :
    Filled kind before (all ++ [key]) after := by
  obtain ⟨keys', values', mapped, entered⟩ := entered
  refine ⟨globals.trans h.globals, world.trans h.world, count ▸ h.long, fun address low => (unchanged address (by simp; omega)).trans (h.same address low), keys', values', mapped, fun one => ⟨fun among => ?_, fun among => ?_⟩⟩
  · obtain ⟨place, there⟩ := List.mem_iff_getElem?.mp among
    have low := (List.getElem?_eq_some_iff.mp there).1
    have long : keys'.length = values'.length := mapped.2.2.2.2.2.2.2
    rcases entered.either place one _ there (List.getElem?_eq_getElem (long ▸ low)) with ⟨old, -⟩ | ⟨rfl, -⟩
    · exact List.mem_append_left _ ((is one).mp (List.mem_of_getElem? old))
    · simp
  · exact entered.among one (by simpa [is] using among)

/-- `<name>_once`: a list of these keys without what comes twice, in a list of its own. -/
syntax "once_words " ident str : command
set_option hygiene false in  -- rintro takes `rfl` for the equality only by its bare name
open Lean in
macro_rules
  | `(once_words $name $key) => do
    let k := key.getString
    let (type, held, _, _) ← keyRules k
    let keying (part : String) := mkIdent (.mkSimple (k ++ part))
    let named (part : String) := mkIdentFrom name (name.getId.appendAfter part)
    let kind := Syntax.mkStrLit s!"map<{k}, bool>"
    let walked_key := Syntax.mkStrLit s!"walked (list<{k}>) -> list<{k}>"
    let once_key := Syntax.mkStrLit s!"each_once (list<{k}>) -> list<{k}>"
    let unique_key := Syntax.mkStrLit s!"unique (list<{k}>) -> list<{k}>"
    let keys_key := Syntax.mkStrLit s!"keys (map<{k}, bool>) -> list<{k}>"
    `(theorem $(keying "_each_once") (depth : Nat) {all : List $type} {address : Nat} (state : State) (there : state.objects[address]? = some (.list (all.map $held))) :
          Calls (checking depth) (key% $once_key) [.object address] state (Right fun value after => ∃ keys : List $type, Joined state (keys.map $held) value after ∧ ∀ key, key ∈ keys ↔ key ∈ all) := by
        have walks (value : Value) : Gives exported (key% $walked_key) [value] value := by word_does []
        refine Calls.right (function := function% $once_key) (by known) (by known) (by rfl) fun depth _ => ?_
        straight [↓(walks _).calls]
        refine ($(keying "_list_count") _ (by exact kept _ (kept _ (kept _ (kept _ there)))) _).mpr ?_
        refine ⟨_, rfl, Meets.times (fun done now => now.read (variable% "held·" ∈ $once_key) = some (.object address) ∧ now.read (variable% "seen" ∈ $once_key) = some (.object (state.objects.length + 3)) ∧ Filled $kind state (all.take done) now) (all.map $held).length rfl ?_ ⟨by reads, by reads, rfl, rfl, by simp [State.counting, State.write], fun _ low => by simp [State.counting, State.write, List.getElem?_append, low], [], [], ⟨by simp [State.counting, State.write], by simp [State.counting, State.write], by simp [State.counting, State.write], ⟨[], Slots.none, by simp [State.counting, State.write]⟩, by simp [State.counting, State.write], by simp [State.counting, State.write], by simp [State.counting, State.write], rfl⟩, by simp⟩ ?_⟩
        · rintro done ⟨locals, globals, objects, world⟩ within ⟨held_is, seen_is, filled⟩
          turning [held_is, seen_is]
          onward $(keying "_list_item") _ _ (by exact (filled.same _ (List.getElem?_eq_some_iff.mp there).1).trans there)
          rintro item _ ⟨rfl, -, is⟩
          have is := is (by omega)
          rw [show ((done : Int) + 1 - 1).toNat = done by omega, List.getElem?_map] at is
          obtain ⟨one, one_is, rfl⟩ := Option.map_eq_some_iff.mp is
          have next : all.take (done + 1) = all.take done ++ [one] := by rw [List.take_add_one, one_is]; rfl
          turning [held_is, seen_is]
          obtain ⟨keys, values, mapped, same⟩ := filled.keyed
          onward $(named "_set") _ _ _ _ (by exact mapped)
          rintro _ ⟨locals', _, _, _⟩ ⟨elsewhere, entered⟩
          obtain rfl : locals' = _ := elsewhere.locals
          turning []
          rw [next]
          exact ⟨⟨by reads [held_is], by reads [seen_is], filled.more same elsewhere.globals elsewhere.world elsewhere.count elsewhere.same entered⟩, by reads, by reads⟩
        · rintro ⟨locals, _, objects, _⟩ ⟨held_is, seen_is, filled⟩
          obtain ⟨globals_, world_, long, same, keys, values, mapped, all_⟩ := filled
          simp only at globals_ world_ long same mapped; subst globals_ world_
          obtain ⟨more, rfl⟩ := begins (before := state.objects) (objects := objects) (by omega) same
          turning [seen_is]
          have keys_is := fun locals post => $(named "_held_keys") (State.mk locals state.globals (state.objects ++ more) state.world) mapped post
          have copied : ∀ locals, Calls exported (key% $keys_key) [.object (state.objects.length + 3)] (State.mk locals state.globals (state.objects ++ more) state.world) (Right (Joined (State.mk locals state.globals (state.objects ++ more) state.world) (keys.map $held))) := by
            intro locals
            refine Calls.plainly (function := _) (by known) (by rfl) ?_
            straight [↓keys_is]
            ending $(keying "_list_copy") _ (by exact mapped.2.1)
            exact fun _ _ ⟨made, place, is, value_is, high, listed⟩ => by subst is value_is; exact ⟨made, place, rfl, rfl, high, listed⟩
          onward copied _
          rintro _ _ ⟨more', place, rfl, rfl, high, there'⟩
          turning []
          exact ⟨keys, ⟨more ++ more', place, by simp, rfl, by simp at high; omega, by simpa using there'⟩, fun key => by rw [all_]; simp⟩
      theorem $(keying "_once") (depth : Nat) {all : List $type} {address : Nat} (state : State) (there : state.objects[address]? = some (.list (all.map $held))) :
          Calls (checking depth) (key% $unique_key) [.object address] state (Right fun value after => ∃ keys : List $type, Joined state (keys.map $held) value after ∧ ∀ key, key ∈ keys ↔ key ∈ all) := by
        refine Calls.right (function := function% $unique_key) (by known) (by known) (by rfl) fun depth _ => ?_
        straight []
        ending $(keying "_each_once") _ _ (by exact there)
        rintro _ _ ⟨keys, ⟨more, place, rfl, rfl, high, listed⟩, same⟩
        exact ⟨keys, ⟨more, place, rfl, rfl, high, listed⟩, same⟩)
end Language.Kernel
