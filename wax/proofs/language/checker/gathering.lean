/- The constants a term holds, gathered in a map of its own. -/
import removing
import eliminating
import joined_lists
import growing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- What a call gives, said in other words. -/
theorem _root_.Language.Forms.Calls.rightly {program : Program} {key : String} {values : List Value} {state : State} {gives says : Value → State → Prop} {held : List (String × Value)} (h : Calls program key values state (Right gives) held)
    (so : ∀ value after, gives value after → says value after) : Calls program key values state (Right says) held := h.then (by rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | exact so _ after given)
/-- Objects as long whose first are these begin with these. -/
theorem begins {before objects : List Object} (long : before.length ≤ objects.length) (same : ∀ address, address < before.length → objects[address]? = before[address]?) : ∃ more, objects = before ++ more := by
  refine ⟨objects.drop before.length, List.ext_getElem? fun address => ?_⟩
  by_cases low : address < before.length
  · rw [List.getElem?_append_left low, same _ low]
  · rw [List.getElem?_append_right (by omega), List.getElem?_drop]; congr 1; omega
/-- A map made beside these objects holds such an entry for each of its ids, these ids among them. -/
def Gathering (kind : String) (entry : Int → Value → Prop) (before : List Object) (m : Nat × Nat × Nat × Nat) (among : Int → Prop) (objects : List Object) : Prop := Sees before objects ∧ (∀ address ∈ [m.1, m.2.1, m.2.2.1, m.2.2.2], before.length ≤ address) ∧ ∃ keys values, MapOf kind objects keys values m.1 m.2 ∧
  (∀ (place : Nat) id value, keys[place]? = some id → values[place]? = some value → entry id value) ∧ ∀ id, among id → id ∈ keys
/-- Only this map goes on, new objects beside the old. -/
structure Gathers (kind : String) (entry : Int → Value → Prop) (before : List Object) (m : Nat × Nat × Nat × Nat) (among : Int → Prop) (state after : State) : Prop where
  globals : after.globals = state.globals
  output : after.world = state.world
  long : state.objects.length ≤ after.objects.length
  same : ∀ address, address < state.objects.length → address ∉ [m.1, m.2.1, m.2.2.1, m.2.2.2] → after.objects[address]? = state.objects[address]?
  gathering : Gathering kind entry before m among after.objects
variable {kind : String} {entry : Int → Value → Prop} {before : List Object} {m : Nat × Nat × Nat × Nat} {among more_ less : Int → Prop}
theorem Gathers.then {state now after : State} (one : Gathers kind entry before m among state now) (two : Gathers kind entry before m more_ now after) : Gathers kind entry before m more_ state after :=
  ⟨two.globals.trans one.globals, two.output.trans one.output, Nat.le_trans one.long two.long, fun address low apart => (two.same address (Nat.lt_of_lt_of_le low one.long) apart).trans (one.same address low apart), two.gathering⟩
theorem Gathering.fewer {objects : List Object} (h : Gathering kind entry before m among objects) (fewer : ∀ id, less id → among id) : Gathering kind entry before m less objects :=
  let ⟨sees, high, keys, values, mapped, all, there⟩ := h; ⟨sees, high, keys, values, mapped, all, fun id is => there id (fewer id is)⟩
theorem Gathering.beside {state : State} (h : Gathering kind entry before m among state.objects) (more : List Object) (locals : List (String × Value)) : Gathers kind entry before m among state (State.mk locals state.globals (state.objects ++ more) state.world) :=
  let ⟨sees, high, keys, values, mapped, all, there⟩ := h
  ⟨rfl, rfl, by simp, fun _ low _ => List.getElem?_append_left low, Sees.then sees (Sees.more more), high, keys, values, mapped.seen (Sees.more more), all, there⟩

theorem other_case {word wanted : String} (patterns : List Pattern) (fields : List Value) (apart : word ≠ wanted) : (Pattern.case wanted patterns).held (.case word fields) = none := by
  simp [Pattern.held, apart]
/-- Of these entries the ones whose id is among these. -/
def OnlyAt (only : Int → Prop) (entry : Int → Value → Prop) (id : Int) (value : Value) : Prop := entry id value ∧ only id
syntax "gathers " ident str str term:max ident term:max str str : command
set_option hygiene false in
open Lean in
macro_rules
  | `(gathers $name $gathered $value $entry $put_is $guarded $one $two) => do
    let kind := Syntax.mkStrLit s!"map<int, {value.getString}>"
    let put := Syntax.mkStrLit s!"set ({value.getString}, map<int, {value.getString}>, int) -> ø"
    let named (part : String) := Lean.mkIdentFrom name (name.getId.appendAfter part)
    `(theorem $(named "_gathered_put") (depth : Nat) {only : Int → Prop} {id : Int} {value : Value} (state : State) (h : Gathering $kind (OnlyAt only ($entry before)) before m among state.objects) (is : $entry before id value) (one : only id) :
          Calls (checking depth) (key% $put) [value, .object m.1, .int id] state (Right fun _ after => after.locals = state.locals ∧ Gathers $kind (OnlyAt only ($entry before)) before m (fun other => among other ∨ other = id) state after) := by
        obtain ⟨sees, high, keys, values, mapped, all, there_⟩ := h
        refine ($put_is depth value id state mapped).then ?_
        rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
        obtain ⟨elsewhere, keys', values', mapped', entered⟩ := given
        have same : ∀ address, address ∉ [m.1, m.2.1, m.2.2.1, m.2.2.2] → after.objects[address]? = state.objects[address]? := fun address apart => elsewhere.same _ fun among => apart (.tail _ among)
        refine ⟨elsewhere.locals, elsewhere.globals, elsewhere.world, by rw [elsewhere.count]; exact Nat.le_refl _, fun address _ => same address, fun there seen => ?_, high, keys', values', mapped', fun place k v at_ gives => ?_, fun other is => entered.among _ (is.imp_left (there_ other))⟩
        · rw [same _ fun among => ?_]
          · exact sees there seen
          · have := high _ among; have := (List.getElem?_eq_some_iff.mp there).1; omega
        · rcases entered place k v at_ gives with ⟨at_, gives⟩ | ⟨rfl, rfl⟩
          · exact all _ _ _ at_ gives
          · exact ⟨is, one⟩
      /-- A term is gathered when the map alone goes on, and has these names too. -/
      def $(named "_gathered") (before : List Object) (m : Nat × Nat × Nat × Nat) (x : Value) (names : Int → Prop) : Prop := ∀ depth (among only : Int → Prop) (state : State), (∀ id, names id → only id) → Gathering $kind (OnlyAt only ($entry before)) before m among state.objects →
        Calls (checking depth) (key% $gathered) [x, .object m.1] state (Right fun _ after => after.locals = state.locals ∧ Gathers $kind (OnlyAt only ($entry before)) before m (fun id => among id ∨ names id) state after)
      theorem $(named "_parts_gathered") {x : Value} (items : List (Value × (Int → Prop))) (each : ∀ item ∈ items, $(named "_gathered") before m item.1 item.2) (word : String) (fields : List Value) (no : word ≠ case% $one) (no' : word ≠ case% $two)
          (reads : ∀ state : State, Sees before state.objects → state.part "shape" x = some (.case word fields))
          {free : Bool} (frees : ∀ state : State, Sees before state.objects → state.part "holds_free" x = some (.truth free)) (some_ : $guarded = true → free = true)
          (parts : ∀ state : State, Sees before state.objects → Calls exported (key% "parts (Term) -> list<Term>") [x] state (Right fun value after => value = .object state.objects.length ∧ after = { state with objects := state.objects ++ [.list (items.map (·.1))] })) : $(named "_gathered") before m x (fun id => ∃ item ∈ items, item.2 id) := by
        intro depth among only state fits h
        try obtain rfl := some_ rfl
        have frees := fun locals => frees (State.mk locals state.globals state.objects state.world) h.1
        have walks (value : Value) : Gives exported (key% "walked (list<Term>) -> list<Term>") [value] value := by word_does []
        have reads := fun locals => reads (State.mk locals state.globals state.objects state.world) h.1
        refine Calls.right (function := function% $gathered) (by known) (by known) (by rfl) fun depth _ => ?_
        straight [reads, frees, no, no', Ne.symm no, Ne.symm no', other_case _ _ no, other_case _ _ no']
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
        refine ⟨_, rfl, Meets.times (fun done now => now.read (variable% "held·" ∈ $gathered) = some (.object state.objects.length) ∧ now.read (variable% "found" ∈ $gathered) = some (.object m.1) ∧
          Gathers $kind (OnlyAt only ($entry before)) before m (fun id => among id ∨ ∃ place < done, ∃ item, items[place]? = some item ∧ item.2 id) state now ∧ now.objects[state.objects.length]? = some (.list (items.map (·.1)))) items.length (by simp) ?_ ⟨by reads, by reads, ⟨rfl, rfl, by simp [State.counting, State.write], fun address low _ => List.getElem?_append_left low, (started []).gathering.fewer (by simp)⟩, by simpa [State.counting, State.write] using there⟩ ?_⟩
        · rintro done ⟨locals, _, objects, _⟩ within ⟨held_is, found_is, so_far, listed⟩
          turning [held_is, found_is]
          onward term_list_item _ _ (by exact listed)
          rintro item _ ⟨rfl, -, is⟩
          have is := is (by omega)
          rw [show ((done : Int) + 1 - 1).toNat = done by omega, List.getElem?_map, List.getElem?_eq_getElem within] at is
          obtain rfl : items[done].1 = item := by simpa using is
          turning [held_is, found_is]
          onward each _ (List.getElem_mem within) depth _ only _ (fun id names => fits id ⟨_, List.getElem_mem within, names⟩) (by exact so_far.gathering)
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
            exact .inr ⟨place, within, (value, names_), by rw [List.getElem?_eq_getElem within, is], names⟩)
gathers constants "constants_gathered (Term, map<int, Term>) -> ø" "Term" Named terms_set false "Constant" "Projection"
gathers variables "variables_gathered (Term, map<int, bool>) -> ø" "bool" (fun _ _ value => value = .truth true) truths_set true "Free" "Free"
rests_on constants_parts_gathered

/-- The ids of the declarations a term names. -/
def Term.names (term : Term) (id : Int) : Prop := ∃ part ∈ term.named, part.1 = id
/-- The ids a term uses: of its constants, and of the types whose fields it takes. -/
def Term.uses : Term → Int → Prop
  | .constant id _, used => used = id
  | .apply a b, used | .lambda a b, used | .pi a b, used => a.uses used ∨ b.uses used
  | .letIn a b c, used => a.uses used ∨ b.uses used ∨ c.uses used
  | .projection owner _ of, used => used = owner ∨ of.uses used
  | _, _ => False
theorem Term.names.uses {term : Term} {id : Int} (h : term.names id) : term.uses id := by
  obtain ⟨part, among, rfl⟩ := h
  induction term <;> simp_all [Term.named, Term.uses] <;> grind
theorem constants_gathered.same {x : Value} (h : constants_gathered before m x among) (same : ∀ id, less id ↔ among id) : constants_gathered before m x less := fun depth _ only state fits start => (h depth _ only state (fun id is => fits id ((same id).mpr is)) start).then fun outcome after given => by
  cases outcome <;> first | exact given.elim | trivial | exact ⟨given.1, { given.2 with gathering := given.2.gathering.fewer fun id is => is.imp_right (same id).mp }⟩
theorem variables_gathered.same {x : Value} (h : variables_gathered before m x among) (same : ∀ id, less id ↔ among id) : variables_gathered before m x less := fun depth _ only state fits start => (h depth _ only state (fun id is => fits id ((same id).mpr is)) start).then fun outcome after given => by
  cases outcome <;> first | exact given.elim | trivial | exact ⟨given.1, { given.2 with gathering := given.2.gathering.fewer fun id is => is.imp_right (same id).mp }⟩
/-- What a held term's object says of it, whatever objects have come since. -/
theorem held_reads {term : Term} {x : Value} (hx : Held before term x) : ∃ shape, Shaped before term shape ∧ (∀ state : State, Sees before state.objects → state.part "shape" x = some shape) ∧
    ∀ state : State, Sees before state.objects → state.part "holds_free" x = some (.truth term.holdsFree) := by
  obtain ⟨address, shape, hash, rfl, there, shaped⟩ := Held.is.mp hx
  exact ⟨shape, shaped, fun state sees => by have := part_is (sees there (by nofun)) state "shape" rfl; rw [this]; rfl, fun state sees => by have := part_is (sees there (by nofun)) state "holds_free" rfl; rw [this]; rfl⟩
/-- Gathering a term's constants changes the map alone. -/
theorem gathered_is {term : Term} {x : Value} (hx : Held before term x) : constants_gathered before m x term.uses := by
  induction term generalizing x with
  | constant id levels =>
    obtain ⟨shape, shaped, reads, frees⟩ := held_reads hx
    have named : Named before id x := Named.is.mpr ⟨levels, hx⟩
    obtain ⟨_, _, rfl, _⟩ := shaped
    intro depth among only state fits h
    have reads := fun locals => reads (State.mk locals state.globals state.objects state.world) h.1
    refine Calls.right (function := function% "constants_gathered (Term, map<int, Term>) -> ø") (by known) (by known) (by rfl) fun depth _ => ?_
    straight [reads]
    onward constants_gathered_put depth _ (by exact h) named (fits id rfl)
    rintro _ ⟨_, _, _, _⟩ ⟨rfl, went⟩
    straight []
    exact ⟨went.globals, went.output, went.long, went.same, went.gathering.fewer fun id is => is.imp_right _root_.id⟩
  | projection owner field of ih =>
    obtain ⟨shape, shaped, reads, frees⟩ := held_reads hx
    obtain ⟨y, z, rfl, owned, hz⟩ := shaped
    intro depth among only state fits h
    have reads := fun locals => reads (State.mk locals state.globals state.objects state.world) h.1
    refine Calls.right (function := function% "constants_gathered (Term, map<int, Term>) -> ø") (by known) (by known) (by rfl) fun depth _ => ?_
    straight [reads]
    onward named_id_of _ (by exact h.1) owned
    rintro _ _ ⟨rfl, rfl⟩
    straight []
    onward constants_gathered_put depth _ (by exact h) owned (fits owner (.inl rfl))
    rintro _ ⟨_, _, _, _⟩ ⟨rfl, went⟩
    straight []
    onward ih hz depth _ only _ (fun id is => fits id (.inr is)) (by exact went.gathering)
    rintro _ ⟨_, _, _, _⟩ ⟨rfl, went'⟩
    straight []
    have both := went.then went'
    exact ⟨both.globals, both.output, both.long, both.same, both.gathering.fewer fun id is => is.elim (.inl ∘ .inl) (·.elim (.inl ∘ .inr) .inr)⟩
  | apply a b ih jh | lambda a b ih jh | pi a b ih jh =>
    obtain ⟨shape, shaped, reads, frees⟩ := held_reads hx
    first
      | obtain ⟨y, z, rfl, hy, hz⟩ := shaped
      | obtain ⟨_, y, z, rfl, hy, hz⟩ := shaped
    refine (constants_parts_gathered [(y, a.uses), (z, b.uses)] (by simpa using ⟨ih hy, jh hz⟩) _ _ (by decide) (by decide) reads frees (by nofun) fun state sees => ?_).same (by simp [Term.uses])
    have reads := fun locals => reads (State.mk locals state.globals state.objects state.world) sees
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [reads]
  | letIn a b c ih jh kh =>
    obtain ⟨shape, shaped, reads, frees⟩ := held_reads hx
    obtain ⟨_, y, z, w, rfl, hy, hz, hw⟩ := shaped
    refine (constants_parts_gathered [(y, a.uses), (z, b.uses), (w, c.uses)] (by simpa using ⟨ih hy, jh hz, kh hw⟩) _ _ (by decide) (by decide) reads frees (by nofun) fun state sees => ?_).same (by simp [Term.uses])
    have reads := fun locals => reads (State.mk locals state.globals state.objects state.world) sees
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [reads]
  | _ =>
    obtain ⟨shape, shaped, reads, frees⟩ := held_reads hx
    first
      | (simp only [Shaped] at shaped; subst shaped)
      | obtain ⟨_, _, rfl, _⟩ := shaped
    refine (constants_parts_gathered [] (by simp) _ _ (by decide) (by decide) reads frees (by nofun) fun state sees => ?_).same (by simp [Term.uses])
    have reads := fun locals => reads (State.mk locals state.globals state.objects state.world) sees
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [reads]
rests_on gathered_is

theorem frees_none {term : Term} (none : term.holdsFree = false) : term.frees = [] := by
  induction term <;> simp_all [Term.holdsFree, Term.frees]
/-- A term without free variables gathers none. -/
theorem variables_none {term : Term} {x : Value} (hx : Held before term x) (none : term.holdsFree = false) : variables_gathered before m x (· ∈ term.frees) := by
  obtain ⟨shape, shaped, reads, frees⟩ := held_reads hx
  intro depth among only state fits h
  have frees := fun locals => frees (State.mk locals state.globals state.objects state.world) h.1
  refine Calls.right (function := function% "variables_gathered (Term, map<int, bool>) -> ø") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [frees, none]
  exact ⟨rfl, rfl, Nat.le_refl _, fun _ _ _ => rfl, h.fewer (by simp [frees_none none])⟩
theorem variables_either {term : Term} {x : Value} (hx : Held before term x) (goes : term.holdsFree = true → variables_gathered before m x (· ∈ term.frees)) : variables_gathered before m x (· ∈ term.frees) := by
  rcases some_ : term.holdsFree
  · exact variables_none hx some_
  · exact goes some_
/-- Gathering a term's free variables changes the map alone. -/
theorem variables_gathered_is {term : Term} {x : Value} (hx : Held before term x) : variables_gathered before m x (· ∈ term.frees) := by
  induction term generalizing x with
  | free id =>
    obtain ⟨shape, shaped, reads, frees⟩ := held_reads hx
    simp only [Shaped] at shaped; subst shaped
    intro depth among only state fits h
    have reads := fun locals => reads (State.mk locals state.globals state.objects state.world) h.1
    have frees := fun locals => frees (State.mk locals state.globals state.objects state.world) h.1
    refine Calls.right (function := function% "variables_gathered (Term, map<int, bool>) -> ø") (by known) (by known) (by rfl) fun depth _ => ?_
    straight [reads, frees, Term.holdsFree]
    onward variables_gathered_put depth _ (by exact h) rfl (fits id (by simp [Term.frees]))
    rintro _ ⟨_, _, _, _⟩ ⟨rfl, went⟩
    straight []
    exact ⟨went.globals, went.output, went.long, went.same, went.gathering.fewer fun id is => is.imp_right (by simp [Term.frees])⟩
  | apply a b ih jh | lambda a b ih jh | pi a b ih jh =>
    refine variables_either hx fun some_ => ?_
    obtain ⟨shape, shaped, reads, frees⟩ := held_reads hx
    first
      | obtain ⟨y, z, rfl, hy, hz⟩ := shaped
      | obtain ⟨_, y, z, rfl, hy, hz⟩ := shaped
    refine (variables_parts_gathered [(y, (· ∈ a.frees)), (z, (· ∈ b.frees))] (by simpa using ⟨ih hy, jh hz⟩) _ _ (by decide) (by decide) reads frees (fun _ => some_) fun state sees => ?_).same (by simp [Term.frees, or_assoc])
    have reads := fun locals => reads (State.mk locals state.globals state.objects state.world) sees
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [reads]
  | projection owner field a ih =>
    refine variables_either hx fun some_ => ?_
    obtain ⟨shape, shaped, reads, frees⟩ := held_reads hx
    obtain ⟨_, y, rfl, _, hy⟩ := shaped
    refine (variables_parts_gathered [(y, (· ∈ a.frees))] (by simpa using ih hy) _ _ (by decide) (by decide) reads frees (fun _ => some_) fun state sees => ?_).same (by simp [Term.frees])
    have reads := fun locals => reads (State.mk locals state.globals state.objects state.world) sees
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [reads]
  | letIn a b c ih jh kh =>
    refine variables_either hx fun some_ => ?_
    obtain ⟨shape, shaped, reads, frees⟩ := held_reads hx
    obtain ⟨_, y, z, w, rfl, hy, hz, hw⟩ := shaped
    refine (variables_parts_gathered [(y, (· ∈ a.frees)), (z, (· ∈ b.frees)), (w, (· ∈ c.frees))] (by simpa using ⟨ih hy, jh hz, kh hw⟩) _ _ (by decide) (by decide) reads frees (fun _ => some_) fun state sees => ?_).same (by simp [Term.frees, or_assoc])
    have reads := fun locals => reads (State.mk locals state.globals state.objects state.world) sees
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [reads]
  | _ => exact variables_none hx rfl
rests_on variables_gathered_is
end Language.Kernel
