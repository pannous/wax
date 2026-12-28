/- The cases of a declared block's types as constants at the block's own levels: `standing_cases` in `making`. -/
import supposed_lists
import minors
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)}

/-- Each type of the block has an id of its own. -/
def Block.Apart (block : Block) : Prop := ∀ (place : Nat) family, block.families[place]? = some family → family.id ≠ 0 ∧ ∀ before < place, ∀ other, block.families[before]? = some other → other.id ≠ family.id
/-- Its cases at these levels, type for type. -/
def Family.standing (levels : List Level) (family : Family) : List Term := family.cases.map fun case => .constant case.id levels

/-- The places from 1 to a count, as a list, their range just made. -/
theorem places_listed {objects : List Object} (h : Beside world types s held objects) (count : Nat) (locals globals : List (String × Value)) (world' : Host.World) :
    Calls exported (key% "list (Range) -> list<int>") [.object objects.length] (State.mk locals globals (objects ++ [.record "Range" [("from", .int 1), ("last", .int count)]]) world') (Right fun value after => ∃ types' objects' list, after = State.mk locals globals objects' world' ∧
      Since world types (s.by held) objects types' objects' ∧ Beside world types' s held objects' ∧ value = .object list ∧ ((s.by held).seen objects')[list]? = some (.list (ints 1 count))) := by
  have made := h.makes [.record "Range" [("from", .int 1), ("last", .int count)]]
  have ranges := h.stands.sees_new (more := [.record "Range" [("from", .int 1), ("last", .int count)]]) (object := .record "Range" [("from", .int 1), ("last", .int count)]) (Nat.le_refl _) (by simp)
  refine (Beside.goes (state := State.mk locals globals _ world') (by exact made.2) fun places stands sees => stands.makes (range_list 1 count count (by omega) (State.hiding _ (State.mk locals globals _ world')) objects.length (sees ranges (by nofun))) fun sees is => is.seen sees).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
  obtain ⟨types1, objects1, rfl, since1, h1, list, rfl, there⟩ := given
  exact ⟨types1, objects1, list, rfl, made.1.then since1, h1, rfl, there⟩

list_maps cases_stood term_list "Term" terms_list "list<Term>"
list_maps places_stood int_list "int" term_list "Term"
macro "standing_λ% " : term => `(key% "λ (fn λ<InductiveBlock, InductiveFacts>, Term) -> list<Term>" ∈ "making (Environment, InductiveFacts) -> Making")
/-- The cases of one type of the block. -/
theorem type_cases_goes {block : Block} {levels : List Level} {place : Nat} {family : Family} {value x : Value} {D : Nat} {l p T : Value} {state : State} (h : Beside world types s held state.objects) (says : Blocks ((s.by held).seen state.objects) block value) (apart : block.Apart)
    (at_ : block.families[place]? = some family) (hx : Held ((s.by held).seen state.objects) (.constant family.id levels) x) (block_there : ((s.by held).seen state.objects)[D]? = some (.record "InductiveBlock" [("levels", l), ("parameters", p), ("types", T)]))
    (families : Each ((s.by held).seen state.objects) (Familied ((s.by held).seen state.objects)) block.families T) :
    Calls exported standing_λ% [x] state (ComesBeside world types s held state fun _ objects made => AllHeld objects (family.standing levels) made) [(variable% "declared" ∈ "making (Environment, InductiveFacts) -> Making", .object D), (variable% "facts" ∈ "making (Environment, InductiveFacts) -> Making", value)] := by
  obtain ⟨real, first⟩ := apart place family at_
  have own := fun locals => own_place_is (state := State.mk locals state.globals state.objects state.world) (by exact hide_sees) says at_ rfl first real (Named.is.mpr ⟨levels, hx⟩)
  obtain ⟨list, items, rfl, listed, -, each⟩ := families.item
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is (hide_sees block_there (by nofun)), List.lookup]
  onward own _
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  onward family_list_item (place + 1) (State.mk _ _ _ _) (by exact hide_sees listed (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((place : Int) + 1 - 1).toNat = place by omega] at item_at
  obtain ⟨_, at', address, name, type, cases_, rfl, there, -, cases_there⟩ := each _ _ item_at
  cases at_.symm.trans at'
  obtain ⟨list2, items2, rfl, listed2, long2, -⟩ := cases_there
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  refine (written_list_count _ (by exact hide_sees listed2 (by nofun)) _).mpr ?_
  straight []
  refine (range_makes _ _ _ _).mpr ?_
  straight []
  onward places_listed h items2.length _ _ _
  rintro _ _ ⟨types1, objects1, P, rfl, since1, h1, rfl, places_there⟩
  straight []
  refine Calls.go (places_stood (depth := 0) (Itemwise family.cases fun case objects value => Held objects (.constant case.id levels) value) (Itemwise.lasts fun sees is => is.seen sees) (state := State.mk _ _ _ _) (by exact h1) (by exact places_there) (by intro place item at_; simp at at_) ?_) (by easily) ?_
  · rintro out results item types2 ⟨locals, _, _, _⟩ item_at h2 rfl rfl ⟨more, rfl⟩ sees told
    have few : results.length < family.cases.length := by have := (List.getElem?_eq_some_iff.mp item_at).1; simp [ints] at this; omega
    obtain rfl : item = .int (results.length + 1) := by
      obtain ⟨_, is⟩ := List.getElem?_eq_some_iff.mp item_at; rw [← is]; simp [ints]; omega
    have case_is := List.getElem?_eq_getElem few
    generalize family.cases[results.length] = case at case_is
    have onto : Sees ((s.by held).seen state.objects) ((s.by ((out, .list results) :: held)).seen _) := Sees.then since1.sees sees
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    ending Beside.goes (state := State.mk _ _ _ _) (by exact h2) fun places stands sees' => block_case_at (levels := levels) (by exact stands) (says.seen (Sees.then onto sees')) at_ rfl case_is first real (hx.seen (Sees.then onto sees'))
    rintro value _ ⟨types3, objects3, rfl, since3, h3, held3⟩
    exact ⟨types3, objects3, rfl, since3, h3, told.next (fun sees is => is.seen sees) since3.sees case_is held3⟩
  · rintro value _ ⟨types2, objects2, rfl, since2, h2, out, results, rfl, there2, long, told⟩
    have made : Each _ (Held ((s.by held).seen objects2)) (family.standing levels) (.object out) := told.each (fun case : Case => Term.constant case.id levels) there2 (by simp [ints] at long; omega) fun _ _ is => is
    exact ⟨types2, objects2, rfl, since1.then since2, h2, made⟩
rests_on type_cases_goes
/-- The cases of each, in the list `making` goes on to extend. -/
theorem standing_cases_goes {block : Block} {levels : List Level} {value list : Value} {D : Nat} {l p T : Value} {state : State} (h : Beside world types s held state.objects) (says : Blocks ((s.by held).seen state.objects) block value) (apart : block.Apart)
    (constants : AllHeld ((s.by held).seen state.objects) (block.families.map fun family => .constant family.id levels) list) (block_there : ((s.by held).seen state.objects)[D]? = some (.record "InductiveBlock" [("levels", l), ("parameters", p), ("types", T)]))
    (families : Each ((s.by held).seen state.objects) (Familied ((s.by held).seen state.objects)) block.families T) :
    Calls exported (key% "map (list<Term>, (Term) -> list<Term>) -> list<list<Term>>") [list, .function standing_λ% [(variable% "declared" ∈ "making (Environment, InductiveFacts) -> Making", .object D), (variable% "facts" ∈ "making (Environment, InductiveFacts) -> Making", value)]] state
      (Right fun value after => ∃ types' objects' out items, value = .object out ∧ after = { state with objects := objects' } ∧ Since world types (s.by held) state.objects types' objects' ∧ Beside world types' s ((out, .list items) :: held) objects' ∧ items.length = block.families.length ∧
        Sees ((s.by held).seen state.objects) ((s.by ((out, .list items) :: held)).seen objects') ∧ ∀ (place : Nat) family, block.families[place]? = some family → ∃ item, items[place]? = some item ∧ AllHeld ((s.by ((out, .list items) :: held)).seen objects') (family.standing levels) item) := by
  obtain ⟨list, items, rfl, listed, long, each⟩ := constants
  refine Calls.then (cases_stood_kept (depth := 0) (fun results types objects => Itemwise block.families (fun family objects value => AllHeld objects (family.standing levels) value) results types objects ∧ Sees ((s.by held).seen state.objects) objects)
    (fun later sees told => ⟨Itemwise.lasts (fun sees is => is.seen sees) later sees told.1, Sees.then told.2 sees⟩) (state := state) (by exact h) (by exact listed) ⟨by intro place item at_; simp at at_, fun there _ => there⟩ ?_) ?_
  · rintro out results item types1 now item_at h1 globals_ world_ ⟨more, rfl⟩ sees told
    have few : results.length < block.families.length := by have := (List.getElem?_eq_some_iff.mp item_at).1; simp at long; omega
    have family_is := List.getElem?_eq_getElem few
    generalize block.families[results.length] = family at family_is
    obtain ⟨_, at_other, hx⟩ := each results.length (.constant family.id levels) (by simp [family_is])
    cases item_at.symm.trans at_other
    exact (type_cases_goes h1 (says.seen sees) apart family_is (hx.seen sees) (sees block_there (by nofun)) (families.seen sees fun _ _ is => is.seen sees)).beside_so fun _ _ value _ sees' is => ⟨told.1.next (fun sees is => is.seen sees) sees' family_is is, Sees.then told.2 sees'⟩
  · rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
    obtain ⟨types1, objects1, out, results, rfl, rfl, since1, h1, long1, told, sees1⟩ := given
    refine ⟨types1, objects1, out, results, rfl, rfl, since1, h1, by simp at long; omega, sees1, fun place family is => ?_⟩
    have low : place < results.length := by have := (List.getElem?_eq_some_iff.mp is).1; simp at long; omega
    obtain ⟨other, is', held_⟩ := told place _ (List.getElem?_eq_getElem low)
    cases is.symm.trans is'
    exact ⟨_, List.getElem?_eq_getElem low, held_⟩
rests_on standing_cases_goes
end Language.Kernel
