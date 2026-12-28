/- What a reader is told a declaration rests on: every axiom it comes to is among the names shown, but for a promise that waits. -/
import depending
import names_meant
import block_names
import given_ids
import rooted
import quotients_told
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
variable {world : World} {r : Roll}

/-- The declaration of this id is logged under this name. -/
def Roll.Logged (r : Roll) (objects : List Object) (id : Int) (name : String) : Prop := ∃ items address fields, objects[r.log]? = some (.list items) ∧ items[(id - 1).toNat]? = some (.object address) ∧
  objects[address]? = some (.record "Declaration" fields) ∧ fields.lookup "name" = some (.text name)

/-- `axioms_of`: the names of the axioms the lists come to, each once it is no promise that waits. -/
theorem axioms_of_is (depth : Nat) {rests : Rests} {id : Int} {x : Value} (state : State) (h : Enrolled world (r.exactly rests) state.objects) (known_ : ∀ last, rests.Finds id last → world.declared last ≠ none) (hx : Named state.objects id x) :
    Calls (checking depth) (key% "axioms_of (Environment, Term) -> list<text>") [.object r.record, x] state (Right fun value after => ∃ more, after = { state with objects := state.objects ++ more } ∧ ∃ names : List String, Items after.objects (names.map .text) value ∧
      (∀ last, rests.Finds id last → (∃ name ∈ names, r.Logged state.objects last name) ∨ r.waits last) ∧ ∀ name ∈ names, ∃ last, rests.Finds id last ∧ r.Logged state.objects last name) := by
  obtain ⟨locals0, globals, objects, output⟩ := state
  obtain ⟨fields, record_there, is⟩ := h.facts .record
  obtain ⟨logs, listed, logged, within, -⟩ := h.facts .log
  obtain ⟨called, _, called_map⟩ := h.facts .called
  obtain ⟨promised, _, promised_map, waiting⟩ := h.facts .promised
  let picks : Value → Bool := fun | .int n => decide (n ∈ called ∨ n ∉ promised) | _ => false
  refine Calls.right (function := function% "axioms_of (Environment, Term) -> list<text>") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward named_id_of _ (by exact fun there _ => there) hx
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  onward resting_is depth (own := nothing) (kept := rests) id _ Old.nothing (by rw [hide_nothing]; exact h.keeping)
  rintro _ _ ⟨more, rfl, ints, ⟨list, rfl, listed_⟩, means⟩
  rw [hide_nothing] at listed_
  straight []
  refine Calls.go (ints_sifted picks (key := key% "λ (fn λ<Environment>, int) -> bool" ∈ "axioms_of (Environment, Term) -> list<text>") (items := ints.map .int) (state := State.mk _ _ _ _) (by exact listed_) ?_) (by easily) ?_
  · intro less _ item among more' locals
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp among
    have part := part_is (kept more' (kept more record_there))
    refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
    straight [part, is.called]
    onward truths_has depth n _ (by exact MapHeld.seen called_map fun there _ => kept more' (kept more there))
    rintro _ _ ⟨rfl, b, rfl, is_called⟩
    straight []
    refine ⟨fun yes => ?_, fun no => ?_⟩
    · subst yes; simp [picks, is_called.mp rfl]
    · straight [part, is.promised]
      onward truths_has depth n _ (by exact MapHeld.seen promised_map fun there _ => kept more' (kept more there))
      rintro _ _ ⟨rfl, c, rfl, is_promised⟩
      have out : n ∉ called := fun among => by simp [is_called.mpr among] at no
      straight [↓(inverted _).calls]
      have so : picks (.int n) = !c := by
        show decide (n ∈ called ∨ n ∉ promised) = !c
        rw [Bool.eq_iff_iff]; simp [out, ← is_promised]
      simp [so]
  rintro _ _ ⟨picked, picked_is, rfl, rfl⟩
  have record_there' := kept [.list picked] (kept more record_there)
  straight []
  refine Calls.go (Calls.followed (texts_of_places (key := key% "λ (fn λ<Environment>, int) -> text" ∈ "axioms_of (Environment, Term) -> list<text>") (own := nothing) (state := State.mk _ _ _ _) Old.nothing (fun place _ value => ∃ last name, picked[place]? = some (.int last) ∧ value = .text name ∧ r.Logged objects last name) (fun _ is => is) (by exact (by rw [← List.length_append]; exact List.getElem?_concat_length : (objects ++ more ++ [Object.list picked])[objects.length + more.length]? = some (.list picked))) ?_)) (by easily) ?_
  · intro place item at_ now own' _ _ old' sees
    obtain ⟨n, among, rfl⟩ : ∃ n ∈ ints, Value.int n = item := by
      have among := List.mem_of_getElem? at_
      rw [picked_is] at among
      exact List.mem_map.mp (List.mem_filter.mp among).1
    rw [hide_nothing] at sees
    have grown {address : Nat} {object : Object} (there : objects[address]? = some object) (shows : object ≠ .hidden) : now.objects[address]? = some object := hide_sees (sees (kept [.list picked] (kept more there)) shows) shows
    obtain ⟨positive, low⟩ : 0 < n ∧ n ≤ logs.length := by
      obtain ⟨declared, is⟩ := Option.ne_none_iff_exists'.mp (known_ n ((means n).mp among))
      exact within n declared is
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    have part := part_is (grown record_there (by nofun))
    straight [part, is.log]
    onward declaration_list_item n _ (by exact grown listed (by nofun))
    rintro d _ ⟨rfl, -, d_at⟩
    obtain ⟨declared, -, ⟨address, name, levels, type, kind, rfl, d_there, -⟩, -⟩ := logged n d positive (d_at positive)
    have d_part := part_is (grown ((hide_sees : Sees (r.seen objects) objects) d_there (by nofun)) (by nofun))
    straight [d_part]
    exact ⟨n, at_, logs, address, _, listed, d_at positive, (hide_sees : Sees (r.seen objects) objects) d_there (by nofun), rfl⟩
  rintro _ _ ⟨more', rfl, out, results, rfl, out_there, long, each⟩
  obtain ⟨names, rfl, -⟩ := texts_of (says := fun _ => True) fun one among => let ⟨place, at_⟩ := List.getElem?_of_mem among; let ⟨_, name, _, is, _⟩ := each place one at_; ⟨name, is, trivial⟩
  rw [hide_nothing] at out_there
  refine ⟨more ++ [.list picked] ++ more', by simp, names, ⟨out, rfl, out_there⟩, fun last finds => ?_, fun name among => ?_⟩
  · by_cases shown : last ∈ called ∨ last ∉ promised
    · have among : Value.int last ∈ picked := by rw [picked_is]; exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨last, (means last).mpr finds, rfl⟩, by simp [picks, shown]⟩
      obtain ⟨place, at_⟩ := List.getElem?_of_mem among
      have low := (List.getElem?_eq_some_iff.mp at_).1
      obtain ⟨name, name_at⟩ : ∃ name, names[place]? = some name := ⟨_, List.getElem?_eq_getElem (by have long := long; simp only [List.length_map] at long; omega)⟩
      obtain ⟨last', name', at_', is, logged⟩ := each place (.text name) (by rw [List.getElem?_map, name_at]; rfl)
      cases is; cases at_.symm.trans at_'
      exact .inl ⟨name, List.mem_of_getElem? name_at, logged⟩
    · exact .inr (waiting last (by grind)).2
  · obtain ⟨place, at_⟩ := List.getElem?_of_mem among
    obtain ⟨last, name', at_', is, logged⟩ := each place (.text name) (by rw [List.getElem?_map, at_]; rfl)
    cases is
    have among := List.mem_of_getElem? at_'
    rw [picked_is] at among
    obtain ⟨n, inside, same⟩ := List.mem_map.mp (List.mem_filter.mp among).1
    cases same
    exact ⟨last, (means last).mp inside, logged⟩
rests_on axioms_of_is

/-- Of a declared id the log's name is the same however many objects come after. -/
theorem logged_before {objects more : List Object} {id : Int} {name : String} (h : Enrolled world r objects) (is : world.declared id ≠ none) (logged_ : r.Logged (objects ++ more) id name) : r.Logged objects id name := by
  obtain ⟨logs, listed, logged, within, -⟩ := h.facts .log
  obtain ⟨declared, known⟩ := Option.ne_none_iff_exists'.mp is
  obtain ⟨positive, low⟩ := within id declared known
  have inside : (id - 1).toNat < logs.length := by omega
  obtain ⟨-, -, ⟨address, name', levels, type, kind, same, there, -⟩, -⟩ := logged id _ positive (List.getElem?_eq_getElem inside)
  have there := (hide_sees : Sees (r.seen objects) objects) there (by nofun)
  obtain ⟨items, address', fields, items_there, at_, there', named⟩ := logged_
  cases (kept more listed).symm.trans items_there
  rw [List.getElem?_eq_getElem inside, same] at at_
  cases at_
  cases (kept more there).symm.trans there'
  exact ⟨logs, address, _, listed, by rw [List.getElem?_eq_getElem inside, same], there, named⟩
rests_on logged_before

/-- These names are those of the axioms this id comes to through what it names, but for the promises that wait: none is missing, and there is no other. -/
structure Roll.Shows (r : Roll) (waits : Int → Prop) (all : Dependences) (objects : List Object) (id : Int) (names : List String) : Prop where
  every : ∀ last, all.Reaches id last → all.Own last → (∃ name ∈ names, r.Logged objects last name) ∨ waits last
  only : ∀ name ∈ names, ∃ last, all.Reaches id last ∧ all.Own last ∧ r.Logged objects last name

/-- An environment that stands shows of a declaration every axiom it comes to. -/
theorem axioms_shown (depth : Nat) {waits : Int → Prop} {all : Dependences} {id : Int} {x : Value} (state : State) (h : Enrolled world (r.rooted world waits all) state.objects) (hx : Named state.objects id x) :
    Calls (checking depth) (key% "axioms_of (Environment, Term) -> list<text>") [.object r.record, x] state (Right fun value after => ∃ more, after = { state with objects := state.objects ++ more } ∧ ∃ names : List String, Items after.objects (names.map .text) value ∧ r.Shows waits all state.objects id names) := by
  obtain ⟨kept, rooted, enrolled⟩ := h.exactly
  refine (axioms_of_is depth (r := r.rooted world waits all) state enrolled (fun last finds => rooted.reached ((rooted.exact_.finds id last).mp finds).1 (rooted.found finds)) hx).rightly ?_
  rintro value after ⟨more, same, names, listed, every, only⟩
  exact ⟨more, same, names, listed, fun last reaches own => every last ((rooted.exact_.finds id last).mpr ⟨reaches, own⟩), fun name among => let ⟨last, finds, logged⟩ := only name among; ⟨last, ((rooted.exact_.finds id last).mp finds).1, ((rooted.exact_.finds id last).mp finds).2, logged⟩⟩
rests_on axioms_shown

/-- `axioms of` a name: what the declaration it calls comes to, and nothing for a name that calls none. -/
theorem axioms_named_shown (depth : Nat) {waits : Int → Prop} {all : Dependences} (name : String) (state : State) (h : Enrolled world (r.rooted world waits all) state.objects) :
    Calls (checking depth) (key% "axioms_named (Environment, text) -> list<text>") [.object r.record, .text name] state (Right fun value after => ∃ more, after = { state with objects := state.objects ++ more } ∧ ∃ names : List String, Items after.objects (names.map .text) value ∧
      (r.Called state.objects name .nothing ∧ names = [] ∨ ∃ id : Int, r.Called state.objects name (.int id) ∧ r.Shows waits all state.objects id names)) := by
  obtain ⟨locals0, globals, objects, output⟩ := state
  refine Calls.right (function := function% "axioms_named (Environment, text) -> list<text>") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward named_told (r := r.rooted world waits all) depth name _ (by exact h)
  rintro _ _ ⟨rfl, called, rfl | ⟨id, rfl⟩⟩
  · straight [↓id_absent.calls]
    exact ⟨[], ⟨_, rfl, List.getElem?_concat_length⟩, .inl ⟨called, rfl⟩⟩
  straight [↓(id_there _).calls]
  onward constant_named (own := nothing) id name (state := State.mk _ _ _ _) Old.nothing (by rw [hide_nothing]; exact List.getElem?_concat_length)
  rintro x _ ⟨more, rfl, hx⟩
  rw [hide_nothing] at hx
  straight []
  have later := (h.beside [.list []]).beside more
  ending axioms_shown depth (State.mk _ _ _ _) (by exact later) (by exact hx)
  rintro _ _ ⟨more', rfl, names, listed, every, only⟩
  obtain ⟨kept_, rooted, -⟩ := h.exactly
  have back {last : Int} {one : String} (reaches : all.Reaches id last) (own : all.Own last) (logged : r.Logged (objects ++ [.list []] ++ more) last one) : r.Logged objects last one := by
    rw [List.append_assoc] at logged
    exact logged_before (r := r.rooted world waits all) h (rooted.reached reaches (rooted.found ((rooted.exact_.finds id last).mpr ⟨reaches, own⟩))) logged
  exact ⟨[.list []] ++ more ++ more', by simp, names, listed, .inr ⟨id, called, fun last reaches own => (every last reaches own).imp_left fun ⟨one, among, logged⟩ => ⟨one, among, back reaches own logged⟩, fun one among => let ⟨last, reaches, own, logged⟩ := only one among; ⟨last, reaches, own, back reaches own logged⟩⟩⟩
rests_on axioms_named_shown
end Language.Kernel
