/- What the type of equality is compared with: a type like `enum Equal(T: Sort(u), a: T): T -> Prop { refl: Equal(T, a, a) }`, alone in its block, of one level parameter and two parameters, with the one case that makes a value equal to itself. -/
import new_lists
import tells
import leveled
import hashes
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- `(T: Sort(u)) -> (a: T) -> equality(T, a, a)`. -/
def Term.reflexive (level : Level) (equality : Term) : Term := .pi (.sort level) (.pi (.bound 0) (equality.applied [.bound 1, .bound 0, .bound 0]))
/-- `(T: Sort(u)) -> (a: T) -> (b: T) -> Prop`. -/
def Term.relating (level : Level) : Term := .pi (.sort level) (.pi (.bound 0) (.pi (.bound 1) (.sort .zero)))
/-- The block's one type is an equality: what its one case makes is that a value is itself. -/
def Block.Equates (block : Block) (key : Int) : Prop := ∃ u family case, block.levels = [u] ∧ block.parameters = 2 ∧ block.families = [family] ∧ family.cases = [case] ∧ case.type = Term.reflexive (.parameter u) (.constant key [.parameter u])

/-! ### The two types it is compared with -/

theorem prop_kept {state : State} {value : Value} (is : state.globals.lookup (shared% "PROP () -> Term" ∈ "PROP () -> Term") = some value) (locals : List (String × Value)) (objects : List Object) (post : Post) :
    Calls exported (key% "PROP () -> Term") [] (State.mk locals state.globals objects state.world) post ↔ post (.value value) (State.mk locals state.globals objects state.world) := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  straight [is]
theorem relating_told (level : Level) {state : State} {value : Value} (is : state.globals.lookup (shared% "PROP () -> Term" ∈ "PROP () -> Term") = some value) (prop : Held state.objects (.sort .zero) value) :
    Makes (key% "equal_header (Level) -> Term") [level.held] state (Term.relating level) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  refine (universe_made level (State.mk _ _ _ _)).new fun a more1 ha => ?_
  body_does
  refine (bound_made 0 (State.mk _ _ _ _)).new fun b more2 hb => ?_
  body_does
  refine (bound_made 1 (State.mk _ _ _ _)).new fun c more3 hc => ?_
  body_does
  refine (prop_kept is _ _ _).mpr ?_
  body_does
  refine (pi_made "b" (State.mk _ _ _ _) hc (((prop.later _).later _).later _)).new fun d more4 hd => ?_
  body_does
  refine (pi_made "a" (State.mk _ _ _ _) ((hb.later _).later _) hd).new fun e more5 he => ?_
  body_does
  refine (pi_made "T" (State.mk _ _ _ _) ((((ha.later _).later _).later _).later _) he).new fun f more6 hf => ?_
  body_does
  exact ⟨_, more1 ++ more2 ++ more3 ++ more4 ++ more5 ++ more6, rfl, by simp only [List.append_assoc], hf⟩
theorem reflexive_told (level : Level) {equality : Term} {x : Value} {state : State} (hx : Held state.objects equality x) :
    Makes (key% "refl_type (Level, Term) -> Term") [level.held, x] state (Term.reflexive level equality) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  refine (bound_made 1 (State.mk _ _ _ _)).new fun a more1 ha => ?_
  body_does
  refine (bound_made 0 (State.mk _ _ _ _)).new fun b more2 hb => ?_
  body_does
  refine (bound_made 0 (State.mk _ _ _ _)).new fun c more3 hc => ?_
  body_does
  have listed : AllHeld (state.objects ++ more1 ++ more2 ++ more3 ++ [.list [a, b, c]]) [.bound 1, .bound 0, .bound 0] (.object (state.objects.length + more1.length + more2.length + more3.length)) := by
    refine ⟨_, [a, b, c], rfl, by rw [← List.length_append, ← List.length_append, ← List.length_append]; simp only [List.getElem?_concat_length], rfl, fun place term is => ?_⟩
    match place with
    | 0 => cases is; exact ⟨a, rfl, ((ha.later _).later _).later _⟩
    | 1 => cases is; exact ⟨b, rfl, (hb.later _).later _⟩
    | 2 => cases is; exact ⟨c, rfl, hc.later _⟩
    | place + 3 => simp at is
  refine (apply_all_is (State.mk _ _ _ _) ((((hx.later _).later _).later _).later _) listed).new fun d more4 hd => ?_
  body_does
  refine (universe_made level (State.mk _ _ _ _)).new fun e more5 he => ?_
  body_does
  refine (bound_made 0 (State.mk _ _ _ _)).new fun f more6 hf => ?_
  body_does
  refine (pi_made "a" (State.mk _ _ _ _) hf ((hd.later _).later _)).new fun g more7 hg => ?_
  body_does
  refine (pi_made "T" (State.mk _ _ _ _) ((he.later _).later _) hg).new fun h more8 hh => ?_
  body_does
  exact ⟨_, more1 ++ more2 ++ more3 ++ [.list [a, b, c]] ++ more4 ++ more5 ++ more6 ++ more7 ++ more8, rfl, by simp only [List.append_assoc], hh⟩
/-- The constant at other levels. -/
theorem at_levels_told {id : Int} {levels others : List Level} {x l : Value} {state : State} (hx : Held state.objects (.constant id others) x) (hl : Items state.objects (levels.map Level.held) l) :
    Makes (key% "at_levels (Term, list<Level>) -> Term") [x, l] state (.constant id levels) := by
  obtain ⟨shape, ⟨name, list, rfl, -⟩, reads⟩ := hx.sight (fun is _ => is)
  have named : ∀ locals post, Calls exported (key% "constant_name (Term) -> text") [x] (State.mk locals state.globals state.objects state.world) post ↔ post (.value (.text name)) (State.mk locals state.globals state.objects state.world) := fun locals post => by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    straight [reads]
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does [↓id_is (Named.is.mpr ⟨_, hx⟩), ↓named]
  refine (constant_made id name (State.mk _ _ _ _) (by exact hl)).new fun value more is => ?_
  body_does
  exact ⟨_, more, rfl, rfl, is⟩

/-! ### Two lists of terms alike -/

theorem pairwise_same {left right : List Term} {x y : Value} (state : State) (hx : AllHeld state.objects left x) (hy : AllHeld state.objects right y) :
    Calls exported (key% "pairwise (list<Term>, list<Term>, (Term, Term) -> bool) -> bool") [x, y, .function (key% "same (Term, Term) -> bool") []] state (New state (Says (left = right) True)) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does [↓count_is hx, ↓count_is hy, ↓(same_ints _ _).calls, ↓(added _ _).calls, ↓(subtracted _ _).calls]
  refine ⟨fun long => ?_, fun other => ?_⟩
  · refine (range_made _ _ _ _).mpr ?_
    body_does
    refine (range_list 1 left.length left.length (by omega) (State.mk _ _ _ _) _ (by simp [Ranges])).new ?_
    rintro list more held
    body_does
    refine (all_is (fun place => left[place]? = right[place]?) (State.mk _ _ _ _) held ?_).new ?_
    · intro place item there
      simp only [ints, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.length_range, List.getElem_range] at there
      obtain ⟨_, ⟨inside, rfl⟩, rfl⟩ := there
      have inside' : place < right.length := by omega
      refine ⟨_, _, rfl, fun after more objects => Calls.of_does (function := _) (by known) (by rfl) ?_⟩
      have hx' : AllHeld after.objects left x := by rw [objects]; exact ((hx.later _).later _).later _
      have hy' : AllHeld after.objects right y := by rw [objects]; exact ((hy.later _).later _).later _
      rw [Int.add_comm]
      body_does
      refine (item_is (state := State.mk _ _ _ _) (by exact hx') place left[place] (List.getElem?_eq_getElem inside)).new fun u more1 hu => ?_
      body_does
      refine (item_is (state := State.mk _ _ _ _) (by exact hy'.later _) place right[place] (List.getElem?_eq_getElem inside')).new fun v more2 hv => ?_
      body_does
      refine ⟨_, _, ⟨rfl, rfl⟩, (same_is _ _ _ _ (State.mk _ _ _ _) (by exact hu.later _) (by exact hv)).new fun w more3 => ?_⟩
      rintro ⟨truth, rfl, is, -⟩
      body_does
      exact ⟨_, more1 ++ more2 ++ more3, rfl, by simp only [List.append_assoc], truth, rfl, fun yes => by rw [List.getElem?_eq_getElem inside, List.getElem?_eq_getElem inside', is yes], by simp⟩
    · rintro value new ⟨truth, rfl, is, _⟩
      body_does
      refine ⟨_, _, rfl, by simp only [List.append_assoc]; rfl, truth, rfl, fun yes => List.ext_getElem? fun place => ?_, fun _ => trivial⟩
      have is := is yes place
      simp only [ints, List.length_map, List.length_range] at is
      by_cases inside : place < left.length
      · exact is inside
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · exact ⟨_, [], rfl, by simp, false, rfl, by simp, by simp⟩
rests_on relating_told
rests_on reflexive_told
rests_on at_levels_told
rests_on pairwise_same
end Language.Kernel
