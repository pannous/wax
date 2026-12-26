/- A list copied, and one list after another. -/
import remembering
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- How many items `copy` takes at most. -/
def COPIED : Nat := 4611686018427387904
theorem last_place : Gives exported (key% "LAST_INT () -> int") [] (.int 4611686018427387903) := by
  have bits : Gives exported (key% "SMALL_BITS () -> int") [] (.int 62) := by word_does []
  have shift : of_word "i64.shl" [.int 1, .int 62] = .value (.bare 4611686018427387904) := by rfl
  have take : of_word "i64.sub" [.bare 4611686018427387904, .int 1] = .value (.int 4611686018427387903) := by rfl
  have number : of_word "int.reinterpret_i64" [.int 4611686018427387903] = .value (.int 4611686018427387903) := by rfl
  have word : of_word "int.reinterpret_i64" [.bare 4611686018427387904] = .value (.bare 4611686018427387904) := by rfl
  have shifted : Gives exported (key% "word_shifted (int, int) -> int") [.int 1, .int 62] (.bare 4611686018427387904) := by
    intro state; refine Calls.of_does (function := _) (by rfl) (by rfl) ?_; body_does [shift, word]
  have whole : Gives exported (key% "SMALL_WORD () -> int") [] (.bare 4611686018427387904) := by word_does [↓bits.calls, ↓shifted.calls]
  have less : Gives exported (key% "word_difference (int, int) -> int") [.bare 4611686018427387904, .int 1] (.int 4611686018427387903) := by
    intro state; refine Calls.of_does (function := _) (by rfl) (by rfl) ?_; body_does [take, number]
  word_does [↓whole.calls, ↓less.calls]
theorem range_makes (first last : Int) (state : State) (post : Post) : Calls exported (key% "Range (int, int) -> Range") [.int first, .int last] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Range" [("from", .int first), ("last", .int last)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  body_does

/-- A new list of these items, other new objects before it. -/
def Joined (state : State) (items : List Value) (value : Value) (after : State) : Prop :=
  ∃ more address, after = { state with objects := state.objects ++ more } ∧ value = .object address ∧ state.objects.length ≤ address ∧ after.objects[address]? = some (.list items)

theorem slice_operates {objects : List Object} {address : Nat} {items : List Value} {locals globals : List (String × Value)} {world : Host.World} {count : Int} (there : objects[address]? = some (.list items)) (low : 0 ≤ count) (fits : count ≤ items.length) :
    exported.operate (State.mk locals globals objects world) "list_slice" [.object address, .int 0, .int count] = (State.mk locals globals (objects ++ [.list (items.take count.toNat)]) world, .value (.object objects.length)) := by
  simp [operates_all, State.operate, State.items, there, low, fits, State.made]
theorem Joined.new {state : State} (items : List Value) : Joined state items (.object state.objects.length) { state with objects := state.objects ++ [.list items] } := ⟨_, _, rfl, rfl, Nat.le_refl _, by simp⟩

syntax "list_joined " ident str : command
set_option hygiene false in
open Lean in
macro_rules
  | `(list_joined $name $item) => do
    let of := item.getString
    let slice_end := Syntax.mkStrLit s!"slice_end (list<{of}>, Range) -> int"
    let slice := Syntax.mkStrLit s!"slice (list<{of}>, Range) -> list<{of}>"
    let copy := Syntax.mkStrLit s!"copy (list<{of}>) -> list<{of}>"
    let walked := Syntax.mkStrLit s!"walked (list<{of}>) -> list<{of}>"
    let plus := Syntax.mkStrLit s!"+ (list<{of}>, list<{of}>) -> list<{of}>"
    let named (part : String) := Lean.mkIdentFrom name (name.getId.appendAfter part)
    `(theorem $(named "_copy") {address : Nat} {items : List Value} (state : State) (there : state.objects[address]? = some (.list items)) :
          Calls exported (key% $copy) [.object address] state (Right fun value after => Joined state (items.take COPIED) value after) := by
        have walks (value : Value) : Gives exported (key% $walked) [value] value := by word_does []
        have ends (now : State) (range : Nat) (at_ : now.objects[address]? = some (.list items)) (is : now.objects[range]? = some (.record "Range" [("from", .int 0), ("last", .int 4611686018427387903)])) (post : Post) :
            Calls exported (key% $slice_end) [.object address, .object range] now post ↔ post (.value (.int (min COPIED items.length : Nat))) now := by
          have counts := fun locals post => $(named "_count") (State.mk locals now.globals now.objects now.world) at_ post
          refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
          straight [part_is is, ↓counts, ↓(below _ _).calls, ↓(added _ _).calls, List.lookup, COPIED]
          omega
        have slices (now : State) (range : Nat) (at_ : now.objects[address]? = some (.list items)) (is : now.objects[range]? = some (.record "Range" [("from", .int 0), ("last", .int 4611686018427387903)])) :
            Calls exported (key% $slice) [.object address, .object range] now (Right fun value after => value = .object now.objects.length ∧ after = { now with objects := now.objects ++ [.list (items.take COPIED)] }) := by
          have ends := fun locals post => ends (State.mk locals now.globals now.objects now.world) range at_ is post
          refine Calls.plainly (function := _) (by rfl) (by rfl) ?_
          straight [part_is is, List.lookup, ↓ends, ↓(subtracted _ _).calls, slice_operates at_ (Int.natCast_nonneg _) (Int.ofNat_le.mpr (Nat.min_le_right _ _))]
        refine Calls.plainly (function := _) (by rfl) (by rfl) ?_
        straight [↓last_place.calls]
        refine (range_makes _ _ _ _).mpr ?_
        straight []
        refine Calls.ends_so (slices _ _ (by exact kept _ there) (by simp)) ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact ⟨_, _, by simp only [List.append_assoc]; rfl, rfl, by simp, by simp⟩
      theorem $(named "_joined") {a b : Nat} {items others : List Value} (state : State) (there : state.objects[a]? = some (.list items)) (beside : state.objects[b]? = some (.list others)) :
          Calls exported (key% $plus) [.object a, .object b] state (Right fun value after => Joined state (items.take COPIED ++ others) value after) := by
        have walks (value : Value) : Gives exported (key% $walked) [value] value := by word_does []
        refine Calls.plainly (function := _) (by rfl) (by rfl) ?_
        straight []
        onward $(named "_copy") _ (by exact there)
        rintro _ _ ⟨more, out, rfl, rfl, high, listed⟩
        have beside := kept more beside
        straight [↓(walks _).calls]
        refine ($(named "_count") _ (by exact beside) _).mpr ?_
        refine ⟨_, rfl, Meets.each (fun done now => now.read (variable% "out" ∈ $plus) = some (.object out) ∧ now.read (variable% "held·" ∈ $plus) = some (.object b) ∧ now.globals = state.globals ∧ now.world = state.world ∧
          ∃ more, now.objects = state.objects ++ more ∧ now.objects[out]? = some (.list (items.take COPIED ++ others.take done))) others.length rfl ?_ ⟨by reads, by reads, rfl, rfl, more, rfl, by show (state.objects ++ more)[out]? = _; simpa using listed⟩ ?_⟩
        · rintro done ⟨locals, _, _, _⟩ within ⟨out_is, held_is, rfl, rfl, more, rfl, listed⟩
          turning [out_is, held_is]
          onward $(named "_item") _ _ (by exact kept _ ‹state.objects[b]? = some (.list others)›)
          rintro item _ ⟨rfl, -, is⟩
          have is := is (by omega)
          rw [show ((done : Int) + 1 - 1).toNat = done by omega] at is
          turning [out_is, held_is]
          onward $(named "_add") _ _ (by exact listed)
          rintro _ _ rfl
          turning [read_made, write_made, State.listed]
          have inside := (List.getElem?_eq_some_iff.mp listed).1
          refine ⟨⟨out_is, held_is, ⟨_, List.set_append_right _ _ high⟩, ?_⟩, rfl⟩
          rw [List.getElem?_set_self (by simpa using inside), List.take_add_one, is, List.append_assoc]; rfl
        · rintro ⟨locals, _, _, _⟩ ⟨out_is, held_is, rfl, rfl, more, rfl, listed⟩
          turning [out_is]
          exact ⟨more, out, rfl, rfl, high, by simpa using listed⟩)
list_joined pair_list "Kept"
rests_on pair_list_joined
end Language.Kernel
