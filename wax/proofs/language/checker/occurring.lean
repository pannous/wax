/- Where a term is a type of the block: the kernel's `occurrence`. -/
import passing
import seeking
import matching
import eliminating
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site}

/-- The place of the block's type that this is, counted from 1, or 0. -/
def Occurs (frame : Frame) (term : Term) (state : State) (value : Value) (after : State) : Prop := ∃ more, after = { state with objects := state.objects ++ more } ∧
  (value = .int 0 ∨ ∃ place indices, value = .int ((place : Nat) + 1) ∧ frame.Names place indices term)
macro "occurs% " name:str : term => `(variable% $name ∈ "occurrence (BlockCheck, Term, text) -> int")
theorem occurrence_is (depth : Nat) {frame : Frame} {b : Nat} {fields : List (String × Value)} {term : Term} {x : Value} {name : String} (state : State)
    (there : state.objects[b]? = some (.record "BlockCheck" fields)) (checks : Checks s frame state.objects fields) (hx : Held state.objects term x) :
    Calls (checking depth) (key% "occurrence (BlockCheck, Term, text) -> int") [.object b, x, .text name] state (Right (Occurs frame term state)) := by
  obtain ⟨p, parameters_is, parameters⟩ := checks.parameters
  obtain ⟨q, types_is, types_⟩ := checks.types
  obtain ⟨r, indices_is, indices, rfl, indices_there⟩ := checks.indices
  have parts (more : List Object) := part_is (kept more there)
  have parts' := fun more name locals => parts more (State.mk locals state.globals (state.objects ++ more) state.world) name rfl
  have differs (one other : Int) : Gives exported (key% "!= (int, int) -> bool") [.int one, .int other] (.truth (one ≠ other)) := by word_does []
  refine Calls.right (function := function% "occurrence (BlockCheck, Term, text) -> int") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward head_is term x (State.mk _ _ _ _) (by exact fun there _ => there) (by exact hx)
  rintro h _ ⟨rfl, hh⟩
  straight [fun name locals => part_is there (State.mk locals state.globals state.objects state.world) name rfl, types_is]
  refine Calls.new (state := State.mk _ _ _ _) (place_among_is _ (by exact hh) (by exact types_)) ?_
  rintro _ more1 (⟨rfl, -⟩ | ⟨place, key, rfl, at_key, headed⟩)
  · straight [↓(same_ints _ _).calls]
    exact ⟨more1, rfl, .inl rfl⟩
  straight [↓(same_ints _ _).calls]
  refine ⟨fun no => absurd no (by omega), fun _ => ?_⟩
  onward arguments_is (seen := state.objects) term x (State.mk _ _ _ _) (by exact Sees.more more1) (by exact hx)
  rintro given _ ⟨items, ⟨more2, address, rfl, rfl, -, listed⟩, long, each⟩
  have all : AllHeld (state.objects ++ (more1 ++ more2)) term.arguments (.object address) :=
    ⟨address, items, rfl, by simpa using listed, long, fun place term' at_ => let ⟨item, is, held⟩ := each place term' at_; ⟨item, is, held.later _⟩⟩
  obtain ⟨m, eq⟩ : ∃ m, more1 ++ more2 = m := ⟨_, rfl⟩
  simp only [List.append_assoc, eq]; rw [eq] at all
  straight []
  refine (all.counts _ (by exact fun there _ => there) _).mpr ?_
  straight [parts' m, parameters_is]
  refine ((parameters.seen (Sees.more m)).held.counts _ (by exact fun there _ => there) _).mpr ?_
  straight [↓(below _ _).calls]
  refine ⟨fun few => ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun no => by omega⟩, fun enough => ?_⟩
  straight [parts' m, parameters_is]
  refine ((parameters.seen (Sees.more m)).held.counts _ (by exact fun there _ => there) _).mpr ?_
  straight []
  refine (ranged _ _ _ _).mpr ?_
  straight []
  have lone : Ranges (state.objects ++ m ++ [.record "Range" [("from", .int 1), ("last", .int frame.parameters.length)]]) (state.objects.length + m.length) 1 frame.parameters.length := by
    rw [← List.length_append]; exact List.getElem?_concat_length
  refine Calls.new (state := State.mk _ _ _ _) (range_list 1 frame.parameters.length frame.parameters.length (by omega) _ (state.objects.length + m.length) (by exact lone)) ?_
  rintro _ more3 ⟨places, rfl, placed⟩
  obtain ⟨m', eq'⟩ : ∃ m', m ++ ([.record "Range" [("from", .int 1), ("last", .int frame.parameters.length)]] ++ more3) = m' := ⟨_, rfl⟩
  have all : AllHeld (state.objects ++ m') term.arguments (.object address) := by rw [← eq', ← List.append_assoc]; exact all.later _
  simp only [List.append_assoc, eq'] at placed ⊢
  straight []
  have each : ∀ less, less < depth → ∀ (done : Nat) item (now : State), (ints 1 frame.parameters.length)[done]? = some item →
      (∃ more, now.objects = state.objects ++ m' ++ more ∧ ∀ at_ < done, ∀ key, frame.parameters[at_]? = some key → term.arguments[at_]? = some (.free key)) → now.globals = state.globals → now.world = state.world →
      Calls (checking less) (key% "λ (fn λ<list<Term>, BlockCheck>, int) -> bool" ∈ "occurrence (BlockCheck, Term, text) -> int") [item] now
        (Right (Tested (fun done objects => ∃ more, objects = state.objects ++ m' ++ more ∧ ∀ at_ < done, ∀ key, frame.parameters[at_]? = some key → term.arguments[at_]? = some (.free key)) done now))
        [(occurs% "given", .object address), (occurs% "b", .object b)] := by
    rintro less _ done item ⟨locals, _, _, _⟩ at_ ⟨more, rfl, before⟩ rfl rfl
    obtain ⟨low, rfl⟩ : done < frame.parameters.length ∧ item = .int (done + 1) := by
      obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at_
      simp only [ints, List.length_map, List.length_range, List.getElem_map, List.getElem_range] at inside is
      exact ⟨inside, by rw [← is, Int.add_comm]⟩
    simp only [List.append_assoc]
    simp only [↓calls_stay]; refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    onward (all.later more).item (done + 1) (by omega) _ (by rw [← List.append_assoc]; exact fun there _ => there)
    rintro one _ ⟨rfl, given, given_at, held⟩
    rw [show ((done : Int) + 1 - 1).toNat = done by omega] at given_at
    straight [parts' (m' ++ more), parameters_is]
    onward (parameters.seen (Sees.more (m' ++ more))).held.item (done + 1) (by omega) _ (by exact fun there _ => there)
    rintro other _ ⟨rfl, own, own_at, held'⟩
    rw [show ((done : Int) + 1 - 1).toNat = done by omega] at own_at
    straight []
    refine Calls.new (state := State.mk _ _ _ _) (same_is given own _ _ _ (by simpa using held) (by exact held')) ?_
    rintro _ more' ⟨yes, rfl, is, -⟩
    refine ⟨yes, _, rfl, rfl, more ++ more', by simp, fun place less key at_key => ?_⟩
    cases yes with
    | false => exact before place (by simpa using less) key at_key
    | true =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using less) with less | rfl
      · exact before place less key at_key
      · simp only [List.getElem?_map, at_key, Option.map_some, Option.some.injEq] at own_at
        rw [given_at, own_at, is rfl]
  onward all_ints (state := State.mk _ _ _ _) (items := ints 1 frame.parameters.length)
    (kept := fun done objects => ∃ more, objects = state.objects ++ m' ++ more ∧ ∀ at_ < done, ∀ key, frame.parameters[at_]? = some key → term.arguments[at_]? = some (.free key))
    (fun _ _ ⟨more, is, _⟩ => is ▸ kept _ placed) (fun less low done item now at_ is globals_ world_ => each less low done item now at_ is globals_ world_) ⟨[], by simp, by omega⟩
  rintro _ _ ⟨yes, done, objects, rfl, rfl, ⟨more4, rfl, same⟩, whole⟩
  straight [↓(inverted _).calls]
  refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun is => ?_⟩
  obtain rfl : yes = true := by simpa using is
  have same := whole rfl ▸ same
  simp only [ints, List.length_map, List.length_range] at same
  obtain ⟨n, eq''⟩ : ∃ n, m' ++ more4 = n := ⟨_, rfl⟩
  have all : AllHeld (state.objects ++ n) term.arguments (.object address) := by rw [← eq'', ← List.append_assoc]; exact all.later _
  simp only [List.append_assoc, eq'']
  straight []
  refine (all.counts _ (by exact fun there _ => there) _).mpr ?_
  straight [parts' n, parameters_is]
  refine ((parameters.seen (Sees.more n)).held.counts _ (by exact fun there _ => there) _).mpr ?_
  straight [parts' n, indices_is]
  onward int_list_item (place + 1) _ (by exact kept n indices_there)
  rintro item _ ⟨rfl, -, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((place : Int) + 1 - 1).toNat = place by omega] at item_at
  obtain ⟨count, at_count, rfl⟩ : ∃ count, frame.indices[place]? = some count ∧ Value.int (count : Nat) = item := by simpa using item_at
  straight [↓(added _ _).calls, ↓(differs _ _).calls]
  refine ⟨fun no => ⟨fun _ => ⟨n, rfl, .inl rfl⟩, fun yes => absurd yes no⟩, fun long' => ?_⟩
  straight [parts' n, parameters_is]
  refine ((parameters.seen (Sees.more n)).held.counts _ (by exact fun there _ => there) _).mpr ?_
  straight []
  refine Calls.new (state := State.mk _ _ _ _) (dropped_is (list := .object address) frame.parameters.length (by exact all) (by omega)) ?_
  rintro _ more5 ⟨dropped, items', rfl, there', long'', each'⟩
  obtain ⟨n', eq3⟩ : ∃ n', n ++ more5 = n' := ⟨_, rfl⟩
  simp only [List.append_assoc, eq3] at there' each' ⊢
  straight []
  have each : ∀ less, less < depth → ∀ (done : Nat) item (now : State), items'[done]? = some item →
      (∃ more, now.objects = state.objects ++ n' ++ more ∧ ∀ at_ < done, ∀ index, (term.arguments.drop frame.parameters.length)[at_]? = some index → index.Without frame.types) → now.globals = state.globals → now.world = state.world →
      Calls (checking less) (key% "λ (fn λ<BlockCheck>, Term) -> bool" ∈ "occurrence (BlockCheck, Term, text) -> int") [item] now
        (Right (Sought (fun done objects => ∃ more, objects = state.objects ++ n' ++ more ∧ ∀ at_ < done, ∀ index, (term.arguments.drop frame.parameters.length)[at_]? = some index → index.Without frame.types)
          (fun _ objects => ∃ more, objects = state.objects ++ n' ++ more) done now)) [(occurs% "b", .object b)] := by
    rintro less _ done item ⟨locals, _, _, _⟩ at_ ⟨more, rfl, before⟩ rfl rfl
    have inside := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨item', is', held⟩ := each' done _ (List.getElem?_eq_getElem (by rw [← long'']; exact inside))
    cases at_.symm.trans is'
    simp only [List.append_assoc]
    refine Calls.right (function := _) (by known) (by known) (by rfl) fun less' _ => ?_
    straight [parts' (n' ++ more), types_is]
    ending holds_is less' (State.mk _ _ _ _) (by simpa using held.later more) (by exact types_.seen (Sees.more (n' ++ more)))
    rintro _ _ ⟨yes, more', rfl, rfl, without⟩
    refine ⟨yes, _, rfl, rfl, ?_⟩
    cases yes with
    | true => exact ⟨more ++ more', by simp⟩
    | false =>
      refine ⟨more ++ more', by simp, fun place less index at_index => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | rfl
      · exact before place less index at_index
      · rw [List.getElem?_eq_getElem (by rw [← long'']; exact inside)] at at_index
        cases at_index; simpa using without rfl
  onward term_list_find (state := State.mk _ _ _ _) (items := items') _ _ (fun _ _ ⟨more, is, _⟩ => is ▸ kept _ there') (fun less low done item now at_ is globals_ world_ => each less low done item now at_ is globals_ world_) ⟨[], by simp, by omega⟩
  rintro _ _ ⟨yes, objects, rfl, rfl, is⟩
  cases yes with
  | true =>
    obtain ⟨_, _, more6, rfl⟩ := is
    straight []
    exact ⟨n' ++ more6, by simp, .inl rfl⟩
  | false =>
    obtain ⟨more6, rfl, none⟩ := is
    straight []
    refine ⟨n' ++ more6, by simp, .inr ⟨place, term.arguments.drop frame.parameters.length, rfl, ⟨key, at_key, ?_⟩, ?_, ?_⟩⟩
    · have : term.arguments = frame.parameters.map .free ++ term.arguments.drop frame.parameters.length := by
        conv => lhs; rw [← List.take_append_drop frame.parameters.length term.arguments]
        congr 1
        refine List.ext_getElem? fun at_ => ?_
        rcases Nat.lt_or_ge at_ frame.parameters.length with low | high
        · rw [List.getElem?_take_of_lt low, same at_ low _ (List.getElem?_eq_getElem low)]; simp [low]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simpa using high)]
      rw [← this, ← headed, term.taken_apart]
    · rw [at_count]; simp; omega
    · intro index among
      obtain ⟨at_, low, rfl⟩ := List.mem_iff_getElem.mp among
      exact none at_ (by omega) _ (List.getElem?_eq_getElem low)
rests_on occurrence_is
end Language.Kernel
