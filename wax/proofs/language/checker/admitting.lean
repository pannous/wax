/- `added`: a checked declaration becomes part of its environment, in the place of its promise or under a new id. -/
import enrolling
import turns
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {r : Roll}

theorem Held.names {objects : List Object} {names others : List Value} {value : Value} (one : Items objects names value) (two : Items objects others value) : names = others := by
  obtain ⟨_, rfl, a⟩ := one; obtain ⟨_, is, b⟩ := two
  cases is; rw [a] at b; cases b; rfl


theorem Fields.larger {seen : List Object} {fields : List (String × Value)} {id : Int} {declared : Declared} {block : Option Block} (free : world.Free id declared) (is : Fields world seen r fields) : Fields (world.with id declared block) seen r fields :=
  ⟨is.log, is.kept, is.courses, is.bridges, is.promised, is.ids, is.outer, is.core, is.axioms, is.taken, is.called, is.heldAs, is.speaks.with (World.with_within free), is.given, is.rolled, is.strict⟩
/-- Written at the log's end in a new list, the environment's record written again. -/
theorem Enrolled.lengthened {state after : State} {fields : List (String × Value)} {items : List Value} {declared : Declared} {block : Option Block} {d : Value} (h : Enrolled world r state.objects) (there : state.objects[r.record]? = some (.record "Environment" fields)) (is : Fields world (r.seen state.objects) r fields)
    (listed : state.objects[r.log]? = some (.list items)) (says : Declares (r.seen state.objects) declared d) (founds : world.block (items.length + 1) = none → Founds (world.with (items.length + 1) declared block) (r.seen state.objects) (items.length + 1) d)
    (same : after = { state with objects := ((state.objects ++ [Object.list [d]]).set r.log (.list (items ++ [d]))).set r.record (.record "Environment" (replaced "log" (.object r.log) fields)) }) :
    world.Free (items.length + 1) declared ∧ Goes (world.with (items.length + 1) declared block) r state after ∧ after.objects[r.log]? = some (.list (items ++ [d])) := by
  have none_ := h.past listed
  have free : world.Free (items.length + 1) declared := ⟨fun before known => (by rw [none_] at known; cases known), h.blockless none_⟩
  have grown := h.grows [.list [d]] rfl
  have listed' : (state.objects ++ [Object.list [d]])[r.log]? = some (.list items) := kept _ listed
  have appended := grown.enrolled.appended (after := State.listed { state with objects := state.objects ++ [.list [d]] } r.log (items ++ [d])) listed' (says.seen grown.sees) ((founds free.2).seen grown.sees) rfl
  have so_far := grown.then appended
  have apart : r.record ≠ r.log := fun one => by have := h.single .record .log r.record (by simp [Roll.places]) (by simp [Roll.places, one]); cases this
  have record_low := (List.getElem?_eq_some_iff.mp there).1
  have recorded := so_far.enrolled.recorded (after := after) (fields := replaced "log" (.object r.log) fields) (Fields.log_again (h := (Fields.larger free is).later so_far.sees)) (by rw [same]; rfl)
  refine ⟨free, so_far.then recorded, ?_⟩
  rw [same]
  have inside := (List.getElem?_eq_some_iff.mp listed).1
  rw [List.getElem?_set_ne apart, List.getElem?_set_self (by simp; omega)]
rests_on Enrolled.lengthened

/-- One more promise kept, the environment's record written again. -/
theorem Enrolled.longer {state after : State} {fields : List (String × Value)} {items more : List Value} (h : Enrolled world r state.objects) (there : state.objects[r.record]? = some (.record "Environment" fields)) (is : Fields world (r.seen state.objects) r fields)
    (listed : state.objects[r.kept]? = some (.list items))
    (same : after = { state with objects := ((state.objects ++ [Object.list more]).set r.kept (.list (items ++ more))).set r.record (.record "Environment" (replaced "kept" (.object r.kept) fields)) }) : Goes world r state after := by
  have inside := (List.getElem?_eq_some_iff.mp listed).1
  have grown := h.grows [.list more] rfl
  have so_far := grown.then (grown.enrolled.goes (after := State.listed { state with objects := state.objects ++ [.list more] } r.kept (items ++ more)) .kept rfl rfl (by simp [State.listed]) (fun address apart => set_apart apart) ⟨items ++ more, by simp only [State.listed]; rw [List.getElem?_set_self (by simp; omega)]⟩)
  exact so_far.then (so_far.enrolled.recorded (after := after) (fields := replaced "kept" (.object r.kept) fields) (Fields.kept_again (h := is.later so_far.sees)) (by rw [same]; rfl))
rests_on Enrolled.longer

/-- The name a declaration has among these objects. -/
def Bears (objects : List Object) (d : Value) (name : String) : Prop := ∃ address fields, d = .object address ∧ objects[address]? = some (.record "Declaration" fields) ∧ fields.lookup "name" = some (.text name)
/-- A declaration takes an id that is free or holds its promise, its name being one an id not declared yet may have; the environment goes on in the world that has it, and its block where it is a type's. -/
theorem added_told (depth : Nat) (core : Bool) {declared : Declared} {block : Option Block} {d : Value} (state : State) (h : Enrolled world r state.objects) (says : Declares (r.seen state.objects) declared d)
    (founds : ∀ id, world.block id = none → Founds (world.with id declared block) (r.seen state.objects) id d) (unmet : ∀ name, Bears (r.seen state.objects) d name → ∀ id, world.declared id = none → r.means name id) :
    Calls (checking depth) (key% "added (Environment, Declaration, bool) -> int") [.object r.record, d, .truth core] state (Right fun value after => ∃ id : Int, value = .int id ∧ id ≠ 0 ∧ (core = true → id = world.given + 1) ∧ (world.declared id = none ∨ core = false ∧ r.waits id ∧ ∀ name, Bears (r.seen state.objects) d name → r.Promised state.objects name id) ∧ world.Free id declared ∧ Goes (world.with id declared block) (r.unwaited id) state after) := by
  obtain ⟨fields, there, is⟩ := h.facts .record
  obtain ⟨items, listed, each, all, -, given_is⟩ := h.facts .log
  have part := part_is there
  have seen_sees : Sees (r.seen state.objects) state.objects := hide_sees
  have log_low := (List.getElem?_eq_some_iff.mp listed).1
  obtain ⟨address, name, levels, type, kind, rfl, d_there, names, held, kinded⟩ := id says
  have d_part := part_is (seen_sees d_there (by nofun))
  have bears : Bears (r.seen state.objects) (.object address) name := ⟨_, _, rfl, d_there, rfl⟩
  refine Calls.right (function := function% "added (Environment, Declaration, bool) -> int") (by known) (by known) (by rfl) fun depth _ => ?_
  cases core
  · straight [d_part]
    onward promise_told depth name _ (by exact h)
    rintro _ _ ⟨rfl, ⟨rfl, -⟩ | ⟨place, before, rfl, known, assumed, blockless, waited, meant, promised_⟩⟩
    · straight [↓id_missing.calls, ↓(inverted _).calls, part, d_part, is.ids]
      obtain ⟨_, _, ids, -⟩ := h.facts .ids
      onward ids_has depth name _ (by exact ids)
      rintro _ _ ⟨rfl, taken, rfl, -⟩
      cases taken
      · straight [part, is.log, d_part]
        onward declaration_list_extended _ (a := r.log) (by omega) (by exact kept _ listed) (by exact List.getElem?_concat_length)
        rintro _ _ ⟨rfl, rfl⟩
        straight [State.listed]
        have record_low := (List.getElem?_eq_some_iff.mp there).1
        have apart : r.log ≠ r.record := fun one => by have := h.single .record .log r.record (by simp [Roll.places]) (by simp [Roll.places, one]); cases this
        have still : ((state.objects ++ [Object.list [Value.object address]]).set r.log (Object.list (items ++ [Value.object address])))[r.record]? = some (.record "Environment" fields) := by
          rw [List.getElem?_set_ne apart]; exact kept _ there
        rw [changed_is still _ _ _ rfl]
        have new := h.unwaited (h.unknown (h.past listed))
        obtain ⟨fields', there', is'⟩ := new.facts .record
        obtain rfl : fields = fields' := by have := there.symm.trans there'; simpa using this
        obtain ⟨free, goes, listed_⟩ := new.lengthened (after := State.mk state.locals state.globals (((state.objects ++ [Object.list [Value.object address]]).set r.log (Object.list (items ++ [Value.object address]))).set r.record (.record "Environment" (replaced "log" (.object r.log) fields))) state.world) there is' listed says (founds _) rfl
        revert goes listed_
        generalize ((state.objects ++ [Object.list [Value.object address]]).set r.log (Object.list (items ++ [Value.object address]))).set r.record (.record "Environment" (replaced "log" (.object r.log) fields)) = objects
        intro goes listed_
        obtain ⟨fields_, there_, is_⟩ := goes.enrolled.facts .record
        have part_ := part_is there_
        have d_part_ := part_is ((hide_sees : Sees (r.seen objects) objects) (goes.sees d_there (by nofun)) (by nofun))
        have counts := fun locals post => declaration_list_count (State.mk locals state.globals objects state.world) listed_ post
        straight [part_, d_part_, is_.log, is_.ids, ↓counts, ↓id_absent.calls]
        onward (name_put (world := world.with _ declared block) (r := r.unwaited (items.length + 1)) depth .ids (.inl ⟨rfl, rfl⟩) _ name _ (.inr ⟨by rw [World.with_here]; nofun, unmet name bears _ (h.past listed)⟩) (by exact goes.enrolled)).keeps
        rintro _ ⟨_, _, _, _⟩ ⟨went, rfl⟩
        straight []
        exact ⟨by omega, .inl (h.past listed), free, ⟨went.globals, went.output, Sees.then goes.sees went.sees, went.enrolled⟩⟩
      · straight []
        exact ⟨refused_never (by rfl), by easily⟩
    · straight [↓(id_given _).calls, ↓(inverted _).calls, ↓(id_taken _).calls, part, d_part, is.log]
      obtain ⟨positive, within⟩ := all _ _ known
      onward declaration_list_item place _ (by exact listed)
      rintro old _ ⟨rfl, old_is⟩
      have old_is := old_is.2 (by omega)
      obtain ⟨_, known_, before_says, -⟩ := each place old (by omega) old_is
      rw [known] at known_; cases known_
      obtain ⟨old_address, _, _, _, _, rfl, old_there, ⟨old_levels, rfl, old_names⟩, old_held, -⟩ := id before_says
      obtain ⟨new_levels, rfl, new_names⟩ := names
      have old_part := part_is (seen_sees old_there (by nofun))
      straight [old_part, d_part]
      onward same_apart _ old_held held (by exact fun address is => let ⟨p, among⟩ := Roll.own_is.mp is; h.inside p _ among)
      rintro _ _ ⟨alike, more, rfl, rfl, types⟩
      cases alike
      · straight [↓(inverted _).calls]
        exact ⟨refused_never (by rfl), by easily⟩
      have grown := h.grows more rfl
      have listed := kept more listed
      have listed_item := fun locals => declaration_list_item place (State.mk locals state.globals (state.objects ++ more) state.world) listed
      have part := part_is (kept more there)
      have d_part := part_is (kept more (seen_sees d_there (by nofun)))
      have old_part := part_is (kept more (seen_sees old_there (by nofun)))
      straight [↓(inverted _).calls, part, d_part, old_part, is.log]
      onward listed_item _
      rintro again _ ⟨rfl, again_is⟩
      obtain rfl := Option.some.inj ((again_is.2 (by omega)).symm.trans old_is)
      straight [old_part, d_part]
      onward texts_same _ (by exact kept more (seen_sees old_names (by nofun))) (by exact kept more (seen_sees new_names (by nofun)))
      rintro _ _ ⟨rfl, differ, rfl, levels_same⟩
      cases differ
      case true =>
        straight []
        exact ⟨refused_never (by rfl), by easily⟩
      have free : world.Free place declared := ⟨fun now known_ => by
        rw [known] at known_; cases known_
        obtain ⟨_, _, _⟩ := before
        simp only at assumed levels_same types
        exact ⟨by rw [assumed, levels_same trivial, types trivial], blockless.2⟩, blockless.1⟩
      obtain ⟨keys, values, promised, all_promised⟩ := grown.enrolled.facts .promised
      straight [part, is.promised]
      onward truths_removed depth place _ (by exact promised)
      rintro _ ⟨locals, _, objects, _⟩ ⟨⟨rfl, rfl, rfl, count, apart⟩, keys', ⟨values', promised'⟩, gone, fewer⟩
      have removed := grown.enrolled.goes (after := ⟨state.locals, state.globals, objects, state.world⟩) .promised rfl rfl count (fun address outside => apart _ fun among => outside (by simp [Roll.places, spread] at among ⊢; exact .inr among))
        ⟨keys', values', promised', fun other among => all_promised _ (fewer _ among)⟩
      have free_ : Unpromised world r objects place := ⟨keys', values', promised', gone, fun other among => all_promised _ (fewer _ among)⟩
      have removed := removed.unwaited free_
      have free_ := free_.unwaited
      have so_far : Goes world (r.unwaited place) _ _ := ⟨removed.globals.trans grown.globals, removed.output.trans grown.output, Sees.then grown.sees removed.sees, removed.enrolled⟩
      obtain ⟨fields, there, is⟩ := so_far.enrolled.facts .record
      obtain ⟨kepts, kept_there⟩ := so_far.enrolled.facts .kept
      have part := part_is there
      have kept_low := (List.getElem?_eq_some_iff.mp kept_there).1
      simp only at there kept_there kept_low
      straight [part, is.kept]
      onward int_list_extended _ (a := r.kept) (by omega) (by exact kept _ kept_there) (by exact List.getElem?_concat_length)
      rintro _ _ ⟨rfl, rfl⟩
      straight [State.listed]
      have record_low := (List.getElem?_eq_some_iff.mp there).1
      have apart : r.kept ≠ r.record := fun one => by have := h.single .record .kept r.record (by simp [Roll.places]) (by simp [Roll.places, one]); cases this
      have still : ((objects ++ [Object.list [Value.int place]]).set r.kept (Object.list (kepts ++ [Value.int place])))[r.record]? = some (.record "Environment" fields) := by
        rw [List.getElem?_set_ne apart]; exact kept _ there
      rw [changed_is still _ _ _ rfl]
      have longer := so_far.enrolled.longer (more := [.int place]) (after := State.mk state.locals state.globals (((objects ++ [Object.list [Value.int place]]).set r.kept (Object.list (kepts ++ [Value.int place]))).set r.record (.record "Environment" (replaced "kept" (.object r.kept) fields))) state.world) there is kept_there rfl
      have free_ : Unpromised world (r.unwaited place) (((objects ++ [Object.list [Value.int place]]).set r.kept (Object.list (kepts ++ [Value.int place]))).set r.record (.record "Environment" (replaced "kept" (.object r.kept) fields))) place := free_.still fun address among => by
        have low := so_far.enrolled.inside .promised address among
        rw [List.getElem?_set_ne (fun one => by have := h.single .promised .record address among (by simp [Roll.places, one]); cases this), List.getElem?_set_ne (fun one => by have := h.single .promised .kept address among (by simp [Roll.places, one]); cases this), List.getElem?_append_left low]
      revert longer free_
      generalize ((objects ++ [Object.list [Value.int place]]).set r.kept (Object.list (kepts ++ [Value.int place]))).set r.record (.record "Environment" (replaced "kept" (.object r.kept) fields)) = objects_
      intro longer free_
      have so_far := so_far.then longer
      obtain ⟨fields, there, is⟩ := so_far.enrolled.facts .record
      obtain ⟨items, listed, -, all, -⟩ := so_far.enrolled.facts .log
      have part := part_is there
      have d_part := part_is ((hide_sees : Sees (r.seen objects_) objects_) (so_far.sees d_there (by nofun)) (by nofun))
      straight [part, d_part, is.log]
      onward declaration_list_set _ _ _ (by exact listed)
      rintro _ _ ⟨spot, spot_is, rfl⟩
      obtain rfl := spot_is (by omega)
      have entered := so_far.enrolled.kept_promise listed known free free_ (says.seen so_far.sees) ((founds _ free.2).seen so_far.sees) rfl
      have so_far := so_far.then entered
      simp only [State.listed, show (place - 1).toNat = place.toNat - 1 by omega] at so_far
      obtain ⟨fields, there, is⟩ := so_far.enrolled.facts .record
      have part := part_is there
      have d_part := part_is ((hide_sees : Sees (r.seen _) _) (so_far.sees d_there (by nofun)) (by nofun))
      straight [State.listed, part, d_part, is.ids, ↓(id_there _).calls]
      onward (name_put (world := world.with _ declared block) (r := r.unwaited place) depth .ids (.inl ⟨rfl, rfl⟩) _ name _ (.inr ⟨by rw [World.with_here]; nofun, meant⟩) (by exact so_far.enrolled)).keeps
      rintro _ ⟨_, _, _, _⟩ ⟨went, rfl⟩
      straight []
      exact ⟨by omega, .inr ⟨waited, fun name' ⟨address', fields', same, there', is'⟩ => by cases same; rw [d_there] at there'; cases there'; obtain rfl : name = name' := (by simpa [List.lookup] using is'); exact promised_⟩, free, ⟨went.globals, went.output, Sees.then so_far.sees went.sees, went.enrolled⟩⟩
  · straight [↓id_missing.calls, ↓(inverted _).calls, part, d_part, is.core]
    obtain ⟨_, _, cores, -⟩ := h.facts .core
    onward ids_has depth name _ (by exact cores)
    rintro _ _ ⟨rfl, taken, rfl, -⟩
    cases taken
    · straight [part, is.log, d_part]
      onward declaration_list_extended _ (a := r.log) (by omega) (by exact kept _ listed) (by exact List.getElem?_concat_length)
      rintro _ _ ⟨rfl, rfl⟩
      straight [State.listed]
      have record_low := (List.getElem?_eq_some_iff.mp there).1
      have apart : r.log ≠ r.record := fun one => by have := h.single .record .log r.record (by simp [Roll.places]) (by simp [Roll.places, one]); cases this
      have still : ((state.objects ++ [Object.list [Value.object address]]).set r.log (Object.list (items ++ [Value.object address])))[r.record]? = some (.record "Environment" fields) := by
        rw [List.getElem?_set_ne apart]; exact kept _ there
      rw [changed_is still _ _ _ rfl]
      have new := h.unwaited (h.unknown (h.past listed))
      obtain ⟨fields', there', is'⟩ := new.facts .record
      obtain rfl : fields = fields' := by have := there.symm.trans there'; simpa using this
      obtain ⟨free, goes, listed_⟩ := new.lengthened (after := State.mk state.locals state.globals (((state.objects ++ [Object.list [Value.object address]]).set r.log (Object.list (items ++ [Value.object address]))).set r.record (.record "Environment" (replaced "log" (.object r.log) fields))) state.world) there is' listed says (founds _) rfl
      revert goes listed_
      generalize ((state.objects ++ [Object.list [Value.object address]]).set r.log (Object.list (items ++ [Value.object address]))).set r.record (.record "Environment" (replaced "log" (.object r.log) fields)) = objects
      intro goes listed_
      obtain ⟨fields_, there_, is_⟩ := goes.enrolled.facts .record
      have part_ := part_is there_
      have d_part_ := part_is ((hide_sees : Sees (r.seen objects) objects) (goes.sees d_there (by nofun)) (by nofun))
      have counts := fun locals post => declaration_list_count (State.mk locals state.globals objects state.world) listed_ post
      straight [part_, d_part_, is_.log, is_.core, ↓counts, ↓id_absent.calls]
      onward (name_put (world := world.with _ declared block) (r := r.unwaited (items.length + 1)) depth .core (.inr ⟨rfl, rfl⟩) _ name _ (.inr ⟨by rw [World.with_here]; nofun, unmet name bears _ (h.past listed)⟩) (by exact goes.enrolled)).keeps
      rintro _ ⟨_, _, _, _⟩ ⟨went, rfl⟩
      straight []
      exact ⟨by omega, by omega, h.past listed, free, ⟨went.globals, went.output, Sees.then goes.sees went.sees, went.enrolled⟩⟩
    · straight []
      exact ⟨refused_never (by rfl), by easily⟩

rests_on added_told
end Language.Kernel
