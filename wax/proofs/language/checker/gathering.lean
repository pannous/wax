/- The constants a term holds, gathered in a map of its own. -/
import removing
import eliminating
import joined_lists
import growing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A map made beside these objects holds constants of theirs, each under its id, these ids among them. -/
def Gathering (before : List Object) (m : Nat × Nat × Nat × Nat) (among : Int → Prop) (objects : List Object) : Prop := Sees before objects ∧ (∀ address ∈ [m.1, m.2.1, m.2.2.1, m.2.2.2], before.length ≤ address) ∧ ∃ keys values, MapOf "map<int, Term>" objects keys values m.1 m.2 ∧
  (∀ (place : Nat) id value, keys[place]? = some id → values[place]? = some value → Named before id value) ∧ ∀ id, among id → id ∈ keys
/-- Only this map goes on, new objects beside the old. -/
structure Gathers (before : List Object) (m : Nat × Nat × Nat × Nat) (among : Int → Prop) (state after : State) : Prop where
  globals : after.globals = state.globals
  output : after.world = state.world
  long : state.objects.length ≤ after.objects.length
  same : ∀ address, address < state.objects.length → address ∉ [m.1, m.2.1, m.2.2.1, m.2.2.2] → after.objects[address]? = state.objects[address]?
  gathering : Gathering before m among after.objects
variable {before : List Object} {m : Nat × Nat × Nat × Nat} {among more_ less : Int → Prop}
theorem Gathers.then {state now after : State} (one : Gathers before m among state now) (two : Gathers before m more_ now after) : Gathers before m more_ state after :=
  ⟨two.globals.trans one.globals, two.output.trans one.output, Nat.le_trans one.long two.long, fun address low apart => (two.same address (Nat.lt_of_lt_of_le low one.long) apart).trans (one.same address low apart), two.gathering⟩
theorem Gathering.fewer {objects : List Object} (h : Gathering before m among objects) (fewer : ∀ id, less id → among id) : Gathering before m less objects :=
  let ⟨sees, high, keys, values, mapped, all, there⟩ := h; ⟨sees, high, keys, values, mapped, all, fun id is => there id (fewer id is)⟩
theorem Gathering.beside {state : State} (h : Gathering before m among state.objects) (more : List Object) (locals : List (String × Value)) : Gathers before m among state (State.mk locals state.globals (state.objects ++ more) state.world) :=
  let ⟨sees, high, keys, values, mapped, all, there⟩ := h
  ⟨rfl, rfl, by simp, fun _ low _ => List.getElem?_append_left low, Sees.then sees (Sees.more more), high, keys, values, mapped.seen (Sees.more more), all, there⟩

theorem gathered_put (depth : Nat) {id : Int} {value : Value} (state : State) (h : Gathering before m among state.objects) (is : Named before id value) :
    Calls (checking depth) (key% "set (Term, map<int, Term>, int) -> ø") [value, .object m.1, .int id] state (Right fun _ after => after.locals = state.locals ∧ Gathers before m (fun other => among other ∨ other = id) state after) := by
  obtain ⟨sees, high, keys, values, mapped, all, there_⟩ := h
  refine (terms_set depth value id state mapped).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
  obtain ⟨elsewhere, keys', values', mapped', entered⟩ := given
  have same : ∀ address, address ∉ [m.1, m.2.1, m.2.2.1, m.2.2.2] → after.objects[address]? = state.objects[address]? := fun address apart => elsewhere.same _ fun among => apart (.tail _ among)
  refine ⟨elsewhere.locals, elsewhere.globals, elsewhere.world, by rw [elsewhere.count]; exact Nat.le_refl _, fun address _ => same address, fun there seen => ?_, high, keys', values', mapped', fun place k v at_ gives => ?_, fun other is => entered.among _ (is.imp_left (there_ other))⟩
  · rw [same _ fun among => ?_]
    · exact sees there seen
    · have := high _ among; have := (List.getElem?_eq_some_iff.mp there).1; omega
  · rcases entered place k v at_ gives with ⟨at_, gives⟩ | ⟨rfl, rfl⟩
    · exact all _ _ _ at_ gives
    · exact is
rests_on gathered_put

theorem other_case {word wanted : String} (patterns : List Pattern) (fields : List Value) (apart : word ≠ wanted) : (Pattern.case wanted patterns).held (.case word fields) = none := by
  simp [Pattern.held, apart]
/-- A term is gathered when the map alone goes on, and has these names too. -/
def Gathered (before : List Object) (m : Nat × Nat × Nat × Nat) (x : Value) (names : Int → Prop) : Prop := ∀ depth (among : Int → Prop) (state : State), Gathering before m among state.objects →
  Calls (checking depth) (key% "constants_gathered (Term, map<int, Term>) -> ø") [x, .object m.1] state (Right fun _ after => after.locals = state.locals ∧ Gathers before m (fun id => among id ∨ names id) state after)
theorem parts_gathered {x : Value} (items : List (Value × (Int → Prop))) (each : ∀ item ∈ items, Gathered before m item.1 item.2) (word : String) (fields : List Value) (no : word ≠ case% "Constant") (no' : word ≠ case% "Projection")
    (reads : ∀ state : State, Sees before state.objects → state.part "shape" x = some (.case word fields))
    (parts : ∀ state : State, Sees before state.objects → Calls exported (key% "parts (Term) -> list<Term>") [x] state (Right fun value after => value = .object state.objects.length ∧ after = { state with objects := state.objects ++ [.list (items.map (·.1))] })) : Gathered before m x (fun id => ∃ item ∈ items, item.2 id) := by
  intro depth among state h
  have walks (value : Value) : Gives exported (key% "walked (list<Term>) -> list<Term>") [value] value := by word_does []
  have reads := fun locals => reads (State.mk locals state.globals state.objects state.world) h.1
  refine Calls.right (function := function% "constants_gathered (Term, map<int, Term>) -> ø") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [reads, no, no', Ne.symm no, Ne.symm no', other_case _ _ no, other_case _ _ no']
  onward parts _ (by exact h.1)
  rintro _ _ ⟨rfl, rfl⟩
  straight [↓(walks _).calls]
  have there : (state.objects ++ [Object.list (items.map (·.1))])[state.objects.length]? = some (.list (items.map (·.1))) := List.getElem?_concat_length
  have started := fun locals => h.beside (state := state) [Object.list (items.map (·.1))] locals
  have fresh : state.objects.length ∉ [m.1, m.2.1, m.2.2.1, m.2.2.2] := fun among => by
    obtain ⟨-, -, keys, values, ⟨a, b, c, ⟨_, _, d⟩, -⟩, -, -⟩ := h
    have a := (List.getElem?_eq_some_iff.mp a).1; have b := (List.getElem?_eq_some_iff.mp b).1; have c := (List.getElem?_eq_some_iff.mp c).1; have d := (List.getElem?_eq_some_iff.mp d).1
    simp at among; omega
  refine (term_list_count _ (by exact there) _).mpr ?_
  refine ⟨_, rfl, Meets.times (fun done now => now.read (variable% "held·" ∈ "constants_gathered (Term, map<int, Term>) -> ø") = some (.object state.objects.length) ∧ now.read (variable% "found" ∈ "constants_gathered (Term, map<int, Term>) -> ø") = some (.object m.1) ∧
    Gathers before m (fun id => among id ∨ ∃ place < done, ∃ item, items[place]? = some item ∧ item.2 id) state now ∧ now.objects[state.objects.length]? = some (.list (items.map (·.1)))) items.length (by simp) ?_ ⟨by reads, by reads, ⟨rfl, rfl, by simp [State.counting, State.write], fun address low _ => List.getElem?_append_left low, (started []).gathering.fewer (by simp)⟩, by simpa [State.counting, State.write] using there⟩ ?_⟩
  · rintro done ⟨locals, _, objects, _⟩ within ⟨held_is, found_is, so_far, listed⟩
    turning [held_is, found_is]
    onward term_list_item _ _ (by exact listed)
    rintro item _ ⟨rfl, -, is⟩
    have is := is (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega, List.getElem?_map, List.getElem?_eq_getElem within] at is
    obtain rfl : items[done].1 = item := by simpa using is
    turning [held_is, found_is]
    onward each _ (List.getElem_mem within) depth _ _ (by exact so_far.gathering)
    rintro _ ⟨_, _, _, _⟩ ⟨rfl, went⟩
    turning []
    refine ⟨⟨by reads [held_is], by reads [found_is], ⟨went.globals.trans so_far.globals, went.output.trans so_far.output, Nat.le_trans so_far.long went.long, fun address low apart => (went.same address (Nat.lt_of_lt_of_le low so_far.long) apart).trans (so_far.same address low apart), went.gathering.fewer ?_⟩,
      (went.same _ (List.getElem?_eq_some_iff.mp listed).1 fresh).trans listed⟩, by reads, by reads⟩
    rintro id (old | ⟨place, low, value, names_, given, names⟩)
    · exact .inl (.inl old)
    · by_cases last : place = done
      · subst last; rw [List.getElem?_eq_getElem within] at given; rw [Option.some.inj given]; exact .inr names
      · exact .inl (.inr ⟨place, by omega, (value, names_), given, names⟩)
  · rintro ⟨locals, _, _, _⟩ ⟨-, -, so_far, -⟩
    turning []
    refine ⟨so_far.globals, so_far.output, so_far.long, so_far.same, so_far.gathering.fewer ?_⟩
    rintro id (old | ⟨value, names_, among, names⟩)
    · exact .inl old
    · obtain ⟨place, within, is⟩ := List.mem_iff_getElem.mp among
      exact .inr ⟨place, within, (value, names_), by rw [List.getElem?_eq_getElem within, is], names⟩
rests_on parts_gathered

/-- The ids of the declarations a term names. -/
def Term.names (term : Term) (id : Int) : Prop := ∃ part ∈ term.named, part.1 = id
theorem Gathered.fewer {x : Value} (h : Gathered before m x among) (fewer : ∀ id, less id → among id) : Gathered before m x less := fun depth _ state start => (h depth _ state start).then fun outcome after given => by
  cases outcome <;> first | exact given.elim | trivial | exact ⟨given.1, { given.2 with gathering := given.2.gathering.fewer fun id is => is.imp_right (fewer id) }⟩
/-- Gathering a term's constants changes the map alone. -/
theorem gathered_is {term : Term} {x : Value} (hx : Held before term x) : Gathered before m x term.names := by
  have reads : ∀ {term x}, Held before term x → ∃ shape, Shaped before term shape ∧ ∀ state : State, Sees before state.objects → state.part "shape" x = some shape := fun {_ _} hx => by
    obtain ⟨address, shape, hash, rfl, there, shaped⟩ := Held.is.mp hx
    exact ⟨shape, shaped, fun state sees => by have := part_is (sees there (by nofun)) state "shape" rfl; rw [this]; rfl⟩
  induction term generalizing x with
  | constant id levels =>
    obtain ⟨shape, shaped, reads⟩ := reads hx
    have named : Named before id x := Named.is.mpr ⟨levels, hx⟩
    obtain ⟨_, _, rfl, _⟩ := shaped
    intro depth among state h
    have reads := fun locals => reads (State.mk locals state.globals state.objects state.world) h.1
    refine Calls.right (function := function% "constants_gathered (Term, map<int, Term>) -> ø") (by known) (by known) (by rfl) fun depth _ => ?_
    straight [reads]
    onward gathered_put depth _ (by exact h) named
    rintro _ ⟨_, _, _, _⟩ ⟨rfl, went⟩
    straight []
    exact ⟨went.globals, went.output, went.long, went.same, went.gathering.fewer fun id is => is.imp_right (by simp only [Term.names, Term.named, List.mem_singleton]; rintro ⟨_, rfl, rfl⟩; rfl)⟩
  | projection owner field of ih =>
    obtain ⟨shape, shaped, reads⟩ := reads hx
    obtain ⟨y, z, rfl, owned, hz⟩ := shaped
    intro depth among state h
    have reads := fun locals => reads (State.mk locals state.globals state.objects state.world) h.1
    refine Calls.right (function := function% "constants_gathered (Term, map<int, Term>) -> ø") (by known) (by known) (by rfl) fun depth _ => ?_
    straight [reads]
    onward named_id_of _ (by exact h.1) owned
    rintro _ _ ⟨rfl, rfl⟩
    straight []
    onward gathered_put depth _ (by exact h) owned
    rintro _ ⟨_, _, _, _⟩ ⟨rfl, went⟩
    straight []
    onward ih hz depth _ _ (by exact went.gathering)
    rintro _ ⟨_, _, _, _⟩ ⟨rfl, went'⟩
    straight []
    have both := went.then went'
    exact ⟨both.globals, both.output, both.long, both.same, both.gathering.fewer fun id is => is.imp .inl _root_.id⟩
  | apply a b ih jh | lambda a b ih jh | pi a b ih jh =>
    obtain ⟨shape, shaped, reads⟩ := reads hx
    first
      | obtain ⟨y, z, rfl, hy, hz⟩ := shaped
      | obtain ⟨_, y, z, rfl, hy, hz⟩ := shaped
    refine (parts_gathered [(y, a.names), (z, b.names)] (by simpa using ⟨ih hy, jh hz⟩) _ _ (by decide) (by decide) reads fun state sees => ?_).fewer (by simp [Term.names, Term.named, or_and_right, exists_or])
    have reads := fun locals => reads (State.mk locals state.globals state.objects state.world) sees
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [reads]
  | letIn a b c ih jh kh =>
    obtain ⟨shape, shaped, reads⟩ := reads hx
    obtain ⟨_, y, z, w, rfl, hy, hz, hw⟩ := shaped
    refine (parts_gathered [(y, a.names), (z, b.names), (w, c.names)] (by simpa using ⟨ih hy, jh hz, kh hw⟩) _ _ (by decide) (by decide) reads fun state sees => ?_).fewer (by simp [Term.names, Term.named, or_and_right, exists_or])
    have reads := fun locals => reads (State.mk locals state.globals state.objects state.world) sees
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [reads]
  | _ =>
    obtain ⟨shape, shaped, reads⟩ := reads hx
    first
      | (simp only [Shaped] at shaped; subst shaped)
      | obtain ⟨_, _, rfl, _⟩ := shaped
    refine (parts_gathered [] (by simp) _ _ (by decide) (by decide) reads fun state sees => ?_).fewer (by simp [Term.names, Term.named])
    have reads := fun locals => reads (State.mk locals state.globals state.objects state.world) sees
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [reads]
rests_on gathered_is
end Language.Kernel
