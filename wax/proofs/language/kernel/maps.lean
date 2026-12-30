/- Lists made of ranges and of other lists by a function, in the machine's words alone. -/
import addition
namespace Language.Kernel.Runtime
open Language.Forms
set_option maxRecDepth 100000
def numbers (all : List Int) : List Value := all.map .int
/-- So many whole numbers from the first on. -/
def onward (first : Int) (count : Nat) : List Int := (List.range count).map fun (place : Nat) => first + place
theorem onward_more {first : Int} {count : Nat} : numbers (onward first (count + 1)) = numbers (onward first count) ++ [.int (first + count)] := by simp [numbers, onward, List.range_succ]
/-- What stands before each round of a loop that fills one new list: what it reads, and the list so far. -/
def Filling (reads : List (String × Value)) (items : Nat → List Value) (state : State) (done : Nat) (now : State) : Prop :=
  (∀ pair ∈ reads, now.read pair.1 = some pair.2) ∧ now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ++ [.list (items done)]
/-- The numbers of a range, as a list. -/
theorem range_listed {first last : Int} {count range : Nat} {state : State} (there : state.objects[range]? = some (.record "Range" [("from", .int first), ("last", .int last)]))
    (is : last = first + count - 1) (few : count < 2 ^ 30) (low : -2 ^ 60 ≤ first) (high : first < 2 ^ 60) :
    Calls inWords (key% "list (Range) -> list<int>") [.object range] state (New state (Fresh state.objects.length (numbers (onward first count)))) := by
  have walked (state : State) (post : Post) : Calls inWords (key% "walked (Range) -> Range") [.object range] state post ↔ post (.value (.object range)) state := by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    limbs_do []
  have counted (now : State) (there : now.objects[range]? = some (.record "Range" [("from", .int first), ("last", .int last)])) (post : Post) : Calls inWords (key% "# (Range) -> int") [.object range] now post ↔ post (.value (.int count)) now := by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    by_cases none_ : last < first <;> limbs_do [State.part, Object.fields, there, none_] <;> omega
  have item (now : State) (there : now.objects[range]? = some (.record "Range" [("from", .int first), ("last", .int last)])) (place : Nat) (within : place < count) (post : Post) : Calls inWords (key% "# (Range, int) -> int") [.object range, .int (place + 1)] now post ↔ post (.value (.int (first + place))) now := by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    limbs_do [State.part, Object.fields, there]
    omega
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  limbs_do [↓walked, ↓counted, kept [.list []] there]
  refine Meets.count (Filling [(variable% "held·" ∈ "list (Range) -> list<int>", .object range), (variable% "out" ∈ "list (Range) -> list<int>", .object state.objects.length)] (fun done => numbers (onward first done)) state) count rfl (by omega) ?_ ?_ ?_
  · rintro done now within ⟨reads, globals, world, objects⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at reads
    obtain ⟨held_is, out_is⟩ := reads
    have record : now.objects[range]? = some (.record "Range" [("from", .int first), ("last", .int last)]) := by rw [objects]; exact kept _ there
    have list : now.objects[state.objects.length]? = some (.list (numbers (onward first done))) := by rw [objects]; simp
    have item := fun now there post => item now there done within post
    have added := fun item before there post => add_words (address := state.objects.length) (items := numbers (onward first done)) (by simp [numbers, onward]; omega) item before there post
    limbs_do [held_is, out_is, ↓item, ↓added, record, list]
    refine ⟨⟨?_, globals, world, by rw [objects, List.set_append_right _ _ (Nat.le_refl _)]; simp [onward_more]⟩, by reads, by reads⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by reads [held_is], by reads [out_is]⟩
  · refine ⟨?_, rfl, rfl, rfl⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by reads [State.counting], by reads [State.counting]⟩
  · rintro now ⟨reads, globals, world, objects⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at reads
    limbs_do [reads.2]
    exact ⟨_, [_], rfl, by rw [globals, world, objects], _, rfl, Nat.le_refl _, by rw [objects]; simp⟩
/-- A list of numbers made from another by a function that changes nothing. -/
theorem mapped {items : List Int} {address : Nat} {state : State} {key : String} {held : List (String × Value)} (result : Int → Int) (there : state.objects[address]? = some (.list (numbers items)))
    (few : items.length < 2 ^ 30) (said : ∀ item ∈ items, inWord item = true)
    (gives : ∀ item ∈ items, ∀ more now post, now.objects = state.objects ++ more → (Calls inWords key [.int item] now post held ↔ post (.value (.int (result item))) now)) :
    Calls inWords (key% "map (list<int>, (int) -> int) -> list<int>") [.object address, .function key held] state (New state (Fresh state.objects.length (numbers (items.map result)))) := by
  have walked (state : State) (post : Post) : Calls inWords (key% "walked (list<int>) -> list<int>") [.object address] state post ↔ post (.value (.object address)) state := by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    limbs_do []
  have length : (numbers items).length = items.length := by simp [numbers]
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  limbs_do [↓walked, ↓count_words (items := numbers items) (by omega), kept [.list []] there]
  refine Meets.count (Filling [(variable% "held·" ∈ "map (list<int>, (int) -> int) -> list<int>", .object address), (variable% "f" ∈ "map (list<int>, (int) -> int) -> list<int>", .function key held), (variable% "out" ∈ "map (list<int>, (int) -> int) -> list<int>", .object state.objects.length)] (fun done => numbers ((items.take done).map result)) state) items.length (by rw [length]) (by omega) ?_ ?_ ?_
  · rintro done now within ⟨reads, globals, world, objects⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at reads
    obtain ⟨held_is, f_is, out_is⟩ := reads
    have read : now.objects[address]? = some (.list (numbers items)) := by rw [objects]; exact kept _ there
    have list : now.objects[state.objects.length]? = some (.list (numbers ((items.take done).map result))) := by rw [objects]; simp
    have here : (numbers items)[done]? = some (.int items[done]) := by simp [numbers, List.getElem?_eq_getElem within]
    have item := fun now there post => item_words (address := address) here (by omega) (said _ (List.getElem_mem within)) now there post
    have given := fun before post (same : before.objects = now.objects) => gives _ (List.getElem_mem within) [.list (numbers ((items.take done).map result))] before post (same.trans objects)
    have added := fun item before there post => add_words (address := state.objects.length) (items := numbers ((items.take done).map result)) (by simp [numbers]; omega) item before there post
    limbs_do [held_is, f_is, out_is, ↓item, read]
    refine ⟨key, held, ⟨rfl, rfl⟩, (given _ _ (by simp [written_objects])).mpr ?_⟩
    limbs_do [out_is, ↓added, list]
    refine ⟨⟨?_, globals, world, by rw [objects, List.set_append_right _ _ (Nat.le_refl _)]; simp [numbers, List.take_add_one, List.getElem?_eq_getElem within]⟩, by reads, by reads⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by reads [held_is], by reads [f_is], by reads [out_is]⟩
  · refine ⟨?_, rfl, rfl, by simp [numbers]; rfl⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by reads [State.counting], by reads [State.counting], by reads [State.counting]⟩
  · rintro now ⟨reads, globals, world, objects⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at reads
    limbs_do [reads.2.2]
    exact ⟨_, [_], rfl, by rw [globals, world, objects], _, rfl, Nat.le_refl _, by rw [objects]; simp⟩
end Language.Kernel.Runtime
