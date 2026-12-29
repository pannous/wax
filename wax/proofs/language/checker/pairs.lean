/- Whether the checker's memory has two terms as a pair. -/
import entering
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
/-- A yes or a no, new objects beside the old; the yes means so much. -/
def Yes (means : Prop) (state : State) (value : Value) (after : State) : Prop := ∃ yes more, value = .truth yes ∧ after = { state with objects := state.objects ++ more } ∧ (yes = true → means)
macro "searching% " name:str : term => `(variable% $name ∈ "index_where (list<Kept>, (Kept) -> bool) -> position")
theorem any_pair {means : Prop} {list : Nat} {items : List Value} {test : String} {held : List (String × Value)} (state : State) (listed : state.objects[list]? = some (.list items))
    (each : ∀ item ∈ items, ∀ (more : List Object) (locals : List (String × Value)), Calls exported test [item] (State.mk locals state.globals (state.objects ++ more) state.world) (Right (Yes means (State.mk locals state.globals (state.objects ++ more) state.world))) held) :
    Calls exported (key% "any (list<Kept>, (Kept) -> bool) -> bool") [.object list, .function test held] state (Right (Yes means state)) := by
  have searched (locals : List (String × Value)) : Calls exported (key% "index_where (list<Kept>, (Kept) -> bool) -> position") [.object list, .function test held] (State.mk locals state.globals state.objects state.world)
      (Right fun value after => ∃ (found : Int) (more : List Object), value = .int found ∧ after = State.mk locals state.globals (state.objects ++ more) state.world ∧ (found > 0 → means)) := by
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    refine Meets.loop (fun rest now => ∃ done : Nat, rest + done = items.length ∧ now.read (searching% "at") = some (.int done) ∧ now.read (searching% "xs") = some (.object list) ∧ now.read (searching% "fits") = some (.function test held) ∧
      now.globals = state.globals ∧ now.world = state.world ∧ ∃ more, now.objects = state.objects ++ more) ?_ items.length _ ⟨0, by omega, by reads, by reads, by reads, rfl, rfl, [], by simp⟩
    rintro rest ⟨locals, _, _, _⟩ ⟨done, whole, at_is, xs_is, fits_is, rfl, rfl, more, rfl⟩
    have listed := kept more listed
    have counts := fun locals post => pair_list_count (State.mk locals state.globals (state.objects ++ more) state.world) listed post
    turning [at_is, xs_is, fits_is, ↓counts, ↓(below _ _).calls, ↓(added _ _).calls]
    intro inside
    onward pair_list_item _ _ (by exact listed)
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
  exact ⟨_, more, rfl, rfl, by simpa using is⟩
/-- A yes of `kept_pair` means that the pair was put in as a good one. -/
theorem kept_pair_is (depth : Nat) {own : Nat → Bool} {good : Term → Term → Prop} {memory map : Nat} {places : Nat × Nat × Nat} {a b : Term} {x y : Value} (state : State)
    (is : Remembers own state.objects good memory map places) (old : ∀ address, own address = true → address < state.objects.length) (hx : Held (hide own state.objects) a x) (hy : Held (hide own state.objects) b y) :
    Calls (checking depth) (key% "kept_pair (Memory, Term, Term) -> bool") [.object memory, x, y] state
      (Right (Yes (good a b) state)) := by
  obtain ⟨at_memory, ⟨keys, values, mapped, all⟩, -, -, -⟩ := is
  obtain ⟨hash, hashed⟩ := (hx.seen hide_sees).hashed
  have hash_is := fun (now : State) (still : now.objects = state.objects) => hashed [] now (by simpa using still)
  have memory_is := part_is (hide_sees at_memory (by nofun))
  have finds {list : Nat} {items : List Value} (more : List Object) (locals : List (String × Value)) (listed : (state.objects ++ more)[list]? = some (.list items))
      (each : ∀ item ∈ items, ∃ of result, Keeps (hide own state.objects) of result item ∧ good of result) :
      Calls exported (key% "any (list<Kept>, (Kept) -> bool) -> bool") [.object list, .function (key% "λ (fn λ<Term, Term>, Kept) -> bool") [(variable% "a" ∈ "kept_pair (Memory, Term, Term) -> bool", x), (variable% "b" ∈ "kept_pair (Memory, Term, Term) -> bool", y)]]
        (State.mk locals state.globals (state.objects ++ more) state.world) (Right (Yes (good a b) (State.mk locals state.globals (state.objects ++ more) state.world))) := by
    refine any_pair _ listed fun item is others locals => ?_
    obtain ⟨of, result, keeps, well⟩ := each _ is
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    have sees : Sees (hide own state.objects) (hide own (state.objects ++ more ++ others)) := by rw [List.append_assoc]; exact hide_grows old _
    obtain ⟨pair, u, v, rfl, pair_there, hu, hv⟩ := keeps.seen sees
    have pair_is := part_is (hide_sees pair_there (by nofun))
    straight [pair_is, List.lookup]
    have alike := fun locals => same_apart (State.mk locals state.globals (state.objects ++ more ++ others) state.world) hu (hx.seen sees) fun address is => by have := old _ is; simp; omega
    onward alike _
    rintro _ _ ⟨yes, new, rfl, rfl, is⟩
    have pair_is := part_is (kept new (hide_sees pair_there (by nofun)))
    straight [pair_is, List.lookup]
    refine ⟨fun yes_is => ?_, fun no => ⟨false, new, rfl, rfl, nofun⟩⟩
    have further : Sees (hide own state.objects) (hide own (state.objects ++ more ++ others ++ new)) := by simp only [List.append_assoc]; exact hide_grows old _
    obtain ⟨_, _, _, pair_same, there', -, hv'⟩ := keeps.seen further
    cases pair_same
    have there := kept new (hide_sees pair_there (by nofun))
    rw [hide_sees there' (by nofun)] at there
    cases there
    refine (same_apart _ hv' (hy.seen further) (fun address is => by have := old _ is; simp; omega)).ends_so ?_
    rintro _ _ ⟨yes, more', rfl, rfl, is'⟩
    exact ⟨yes, new ++ more', rfl, by simp only [List.append_assoc], fun yes => is yes_is ▸ is' yes ▸ well⟩
  refine Calls.right (function := function% "kept_pair (Memory, Term, Term) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [memory_is, hash_is, List.lookup]
  onward keeps_get _ _ _ mapped
  rintro found after ⟨rfl, found_is⟩
  straight []
  rcases found_is with rfl | ⟨_, -, found_is⟩
  · straight [↓present_nothing.calls]
    onward finds [.list []] _ (items := []) (by simp) (by simp)
    rintro _ _ ⟨yes, more, rfl, rfl, means⟩
    straight []
    exact ⟨yes, _, rfl, by simp only [List.append_assoc]; rfl, means⟩
  · obtain ⟨list, items, rfl, listed, each⟩ := all _ (List.mem_of_getElem? found_is)
    straight [↓(present_object _).calls]
    have finds := fun locals => finds [] locals (by rw [List.append_nil]; exact hide_sees listed (by nofun)) each
    simp only [List.append_nil] at finds
    onward finds _
    rintro _ _ ⟨yes, more, rfl, rfl, means⟩
    straight []
    exact ⟨yes, more, rfl, rfl, means⟩
rests_on kept_pair_is
end Language.Kernel
