/- Checks 2 to 4 of every case of every type of a block. -/
import cased
import given_types
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site}

theorem Frame.Case.later {frame : Frame} {before after : Hypotheses} {place : Nat} {type : Term} {found : CaseFound} (h : frame.Case world before place type found) (more : Later before after) : frame.Case world after place type found := by
  obtain ⟨⟨level, ranks⟩, ⟨rest_, entered, rest, made, indices, takes, opens, apart, count, same, names, all⟩, counts, low⟩ := h
  exact ⟨⟨level, ranks.later more⟩, ⟨rest_, entered, rest, made, indices, takes.later more, opens.later more, apart, count, same.later more, names, fun at_ key field is =>
    let ⟨level, ranks, low, holds, tells⟩ := all at_ key field is; ⟨level, ranks.later more, low, holds.later more, tells⟩⟩, counts, low⟩

/-- What a map finds of each item so far, where the list it makes says it. -/
def Found {α β : Type} (all : List α) (holds : Nat → α → β → List Term → List Object → Value → Prop) (results : List Value) (types : List Term) (objects : List Object) : Prop :=
  ∃ found : List β, found.length = results.length ∧ ∀ (place : Nat) facts, found[place]? = some facts → ∃ value one, results[place]? = some value ∧ all[place]? = some one ∧ holds place one facts types objects value
section
variable {α β : Type} {all : List α} {holds : Nat → α → β → List Term → List Object → Value → Prop}
theorem Found.lasts (later : ∀ {place one facts types types' objects objects' value}, Later (typedBy types) (typedBy types') → Sees objects objects' → holds place one facts types objects value → holds place one facts types' objects' value) : Lasting (Found all holds) :=
  fun more sees ⟨found, long, each⟩ => ⟨found, long, fun place facts at_ => let ⟨value, one, is, is', held⟩ := each place facts at_; ⟨value, one, is, is', later more sees held⟩⟩
theorem Found.next (lasts : Lasting (Found all holds)) {results : List Value} {types types' : List Term} {objects objects' : List Object} {value : Value} {one : α} {facts : β} (h : Found all holds results types objects) (more : Later (typedBy types) (typedBy types')) (sees : Sees objects objects')
    (at_ : all[results.length]? = some one) (is : holds results.length one facts types' objects' value) : Found all holds (results ++ [value]) types' objects' := by
  obtain ⟨found, long, each⟩ := lasts more sees h
  refine ⟨found ++ [facts], by simp [long], fun place other at_other => ?_⟩
  rcases Nat.lt_or_ge place found.length with low | high
  · rw [List.getElem?_append_left low] at at_other
    obtain ⟨value, one, is, is', held⟩ := each place other at_other
    exact ⟨value, one, by rw [List.getElem?_append_left (by omega)]; exact is, is', held⟩
  · have low := (List.getElem?_eq_some_iff.mp at_other).1
    obtain rfl : place = found.length := by simp at low; omega
    obtain rfl : facts = other := by simpa using at_other
    exact ⟨value, one, by simp [long], by rw [long]; exact at_, by rw [long]; exact is⟩
end

macro "each_checked% " : term => `(key% "λ (fn λ<BlockCheck, int>, WrittenCase) -> CaseFacts")
macro "type_checked% " : term => `(key% "λ (fn λ<Unnested, BlockCheck>, int) -> list<CaseFacts>")
macro "check% " name:str : term => `(variable% $name ∈ "inductive_checked (Environment, InductiveBlock, list<Term>) -> InductiveFacts")
/-- What is found of a case at its place in its type, and of a type's cases at its place in the block. -/
def CaseHolds (world : World) (frame : Frame) (place : Nat) (_ : Nat) (case : Term) (found : CaseFound) (types : List Term) (objects : List Object) (value : Value) : Prop := FindsCase objects found value ∧ frame.Case world (typedBy types) place case found
def TypeHolds (world : World) (frame : Frame) (place : Nat) (type : WrittenType) (found : List CaseFound) (types : List Term) (objects : List Object) (value : Value) : Prop :=
  Each objects (FindsCase objects) found value ∧ found.length = type.cases.length ∧ ∀ (at_ : Nat) case facts, type.cases[at_]? = some case → found[at_]? = some facts → frame.Case world (typedBy types) place case facts
theorem CaseHolds.later {frame : Frame} {place at_ : Nat} {case : Term} {found : CaseFound} {types types' : List Term} {objects objects' : List Object} {value : Value} (more : Later (typedBy types) (typedBy types')) (sees : Sees objects objects') (h : CaseHolds world frame place at_ case found types objects value) :
    CaseHolds world frame place at_ case found types' objects' value := ⟨h.1.seen sees, h.2.later more⟩
theorem TypeHolds.later {frame : Frame} {place : Nat} {type : WrittenType} {found : List CaseFound} {types types' : List Term} {objects objects' : List Object} {value : Value} (more : Later (typedBy types) (typedBy types')) (sees : Sees objects objects') (h : TypeHolds world frame place type found types objects value) :
    TypeHolds world frame place type found types' objects' value := ⟨h.1.seen sees fun _ _ is => is.seen sees, h.2.1, fun at_ case facts is is' => (h.2.2 at_ case facts is is').later more⟩
/-- The cases of the type at one place. -/
theorem type_checked_goes (depth : Nat) (less : Below world depth) {frame : Frame} {b q of : Nat} {fields unnested : List (String × Value)} {held : List (Nat × Object)} {block : WrittenBlock} {type : WrittenType} {w : Value} {state : State}
    (h : Beside world types s held state.objects) (at_ : (b, .record "BlockCheck" fields) ∈ held) (shares : state.globals = s.shared) (checks : Checks s frame ((s.by held).seen state.objects) fields)
    (block_is : fields.lookup "block" = some w) (plain_there : ((s.by held).seen state.objects)[q]? = some (.record "Unnested" unnested)) (plain_is : unnested.lookup "block" = some w) (written : Writes ((s.by held).seen state.objects) block w)
    (type_at : block.types[of]? = some type) (known : ∀ key ∈ frame.parameters, ∃ type, typedBy types key = some type) (apart : frame.parameters.Nodup) (fits : ∀ case ∈ type.cases, Fit world types 0 case) :
    Calls (checking depth) type_checked% [.int (of + 1)] state (ComesBeside world types s held state fun types' objects value => ∃ found, TypeHolds world frame of type found types' objects value) [(check% "plain", .object q), (check% "b", .object b)] := by
  obtain ⟨_, _, _, rfl, block_there, _, family_items, rfl, families_there, -, families_each⟩ := id written
  obtain ⟨item, item_is, address, name, x, _, rfl, there, hx, list, items, rfl, listed, long, each⟩ := families_each of type type_at
  refine Calls.right (function := function% "λ (fn λ<Unnested, BlockCheck>, int) -> list<CaseFacts>") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [fun name locals => part_is (hide_sees plain_there (by nofun)) (State.mk locals state.globals state.objects state.world) name rfl, plain_is, fun name locals => part_is (hide_sees block_there (by nofun)) (State.mk locals state.globals state.objects state.world) name rfl, List.lookup]
  onward written_family_list_item _ (State.mk _ _ _ _) (by exact hide_sees families_there (by nofun))
  rintro _ _ ⟨rfl, -, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((of : Int) + 1 - 1).toNat = of by omega] at item_at
  cases item_is.symm.trans item_at
  straight [fun name locals => part_is (hide_sees there (by nofun)) (State.mk locals state.globals state.objects state.world) name rfl, List.lookup]
  refine (cases_checked (depth := depth) (state := State.mk _ _ _ _) (Found type.cases (CaseHolds world frame of)) (Found.lasts (holds := CaseHolds world frame of) CaseHolds.later) (by exact h) (by exact listed) ⟨[], rfl, by simp⟩ ?_).ends_so ?_
  · rintro less_ low out results item types1 ⟨locals, _, _, _⟩ at_item h1 rfl rfl grown sees told
    have few : results.length < type.cases.length := by have := (List.getElem?_eq_some_iff.mp at_item).1; omega
    have case_is := List.getElem?_eq_getElem few
    generalize type.cases[results.length] = case at case_is
    obtain ⟨other, at_other, writes⟩ := each results.length _ case_is
    cases at_item.symm.trans at_other
    have extends_ : Later (typedBy types) (typedBy types1) := by obtain ⟨_, rfl⟩ := grown; exact typedBy_later _ _
    have fits := fits case (List.mem_of_getElem? case_is)
    refine Calls.right (function := function% "λ (fn λ<BlockCheck, int>, WrittenCase) -> CaseFacts") (by known) (by known) (by rfl) fun depth' _ => ?_
    straight []
    ending case_checked_goes depth' (less.under (by omega)) (state := State.mk _ _ _ _) h1 (List.mem_cons_of_mem _ at_) (by exact shares) (by exact checks.seen sees) block_is (by exact written.seen sees) (fun key is => let ⟨type, is⟩ := known key is; ⟨type, extends_ is⟩) apart (by exact writes.seen sees) (by obtain ⟨_, rfl⟩ := grown; exact fits.later _)
    rintro value _ ⟨types2, objects2, rfl, since2, h2, found, finds, right⟩
    exact ⟨types2, objects2, rfl, since2, h2, told.next (Found.lasts (holds := CaseHolds world frame of) CaseHolds.later) since2.extends since2.sees case_is ⟨finds, right⟩⟩
  · rintro value _ ⟨types1, objects1, rfl, since1, h1, out, results, rfl, out_there, count, found, long', each'⟩
    refine ⟨types1, objects1, rfl, since1, h1, found, ⟨out, results, rfl, out_there, long'.symm, fun place one is => ?_⟩, by omega, fun place case facts is is' => ?_⟩
    · obtain ⟨value, _, at_value, -, held, -⟩ := each' place one is; exact ⟨value, at_value, held⟩
    · obtain ⟨value, other, -, at_other, -, right⟩ := each' place facts is'
      cases is.symm.trans at_other; exact right
rests_on type_checked_goes
/-- What is found of every type of a block. -/
def BlockHolds (world : World) (frame : Frame) (block : WrittenBlock) (found : List (List CaseFound)) (hypotheses : Hypotheses) : Prop :=
  found.length = block.types.length ∧ ∀ (place : Nat) type cases, block.types[place]? = some type → found[place]? = some cases → cases.length = type.cases.length ∧
    ∀ (at_ : Nat) case facts, type.cases[at_]? = some case → cases[at_]? = some facts → frame.Case world hypotheses place case facts
/-- The cases of every type. -/
theorem types_checked_goes (depth : Nat) (less : Below world depth) {frame : Frame} {b q list : Nat} {fields unnested : List (String × Value)} {held : List (Nat × Object)} {block : WrittenBlock} {w : Value} {state : State}
    (h : Beside world types s held state.objects) (at_ : (b, .record "BlockCheck" fields) ∈ held) (shares : state.globals = s.shared) (checks : Checks s frame ((s.by held).seen state.objects) fields)
    (block_is : fields.lookup "block" = some w) (plain_there : ((s.by held).seen state.objects)[q]? = some (.record "Unnested" unnested)) (plain_is : unnested.lookup "block" = some w) (written : Writes ((s.by held).seen state.objects) block w)
    (known : ∀ key ∈ frame.parameters, ∃ type, typedBy types key = some type) (apart : frame.parameters.Nodup) (listed : ((s.by held).seen state.objects)[list]? = some (.list (ints 1 block.types.length))) (fits : ∀ type ∈ block.types, ∀ case ∈ type.cases, Fit world types 0 case) :
    Calls (checking depth) (key% "map (list<int>, (int) -> list<CaseFacts>) -> list<list<CaseFacts>>") [.object list, .function type_checked% [(check% "plain", .object q), (check% "b", .object b)]] state
      (ComesBeside world types s held state fun types' objects value => ∃ found, Each objects (Each objects (FindsCase objects)) found value ∧ BlockHolds world frame block found (typedBy types')) := by
  have long : (ints 1 block.types.length).length = block.types.length := by simp [ints]
  refine (families_checked (depth := depth) (Found block.types (TypeHolds world frame)) (Found.lasts (holds := TypeHolds world frame) TypeHolds.later) h listed ⟨[], rfl, by simp⟩ ?_).beside_so ?_
  · intro less_ low out results item types1 now at_item h1 globals_ world_ grown sees told
    have few : results.length < block.types.length := by have := (List.getElem?_eq_some_iff.mp at_item).1; omega
    have type_is := List.getElem?_eq_getElem few
    generalize block.types[results.length] = type at type_is
    obtain rfl : Value.int (results.length + 1) = item := by
      simp only [ints, List.getElem?_map, List.getElem?_range few, Option.map_some, Option.some.injEq] at at_item
      rw [← at_item, Int.add_comm]
    have extends_ : Later (typedBy types) (typedBy types1) := by obtain ⟨_, rfl⟩ := grown; exact typedBy_later _ _
    have fits := fits type (List.mem_of_getElem? type_is)
    refine (type_checked_goes less_ (less.under (by omega)) h1 (List.mem_cons_of_mem _ at_) (globals_.trans shares) (checks.seen sees) block_is (sees plain_there (by nofun)) plain_is (written.seen sees) type_is (fun key is => let ⟨type, is⟩ := known key is; ⟨type, extends_ is⟩) apart
      fun case is => by obtain ⟨_, rfl⟩ := grown; exact (fits case is).later _).beside_so fun types2 objects2 value more2 sees2 is => ?_
    obtain ⟨found, holds⟩ := is
    exact told.next (Found.lasts (holds := TypeHolds world frame) TypeHolds.later) more2 sees2 type_is holds
  · rintro types1 objects1 value - - ⟨out, results, rfl, out_there, count, found, long_, each_⟩
    refine ⟨found, ⟨out, results, rfl, out_there, long_.symm, fun place one is => ?_⟩, by omega, fun place type cases_ is is' => ?_⟩
    · obtain ⟨value, _, at_value, -, held, -⟩ := each_ place one is; exact ⟨value, at_value, held⟩
    · obtain ⟨value, other, -, at_other, -, right⟩ := each_ place cases_ is'
      cases is.symm.trans at_other; exact right
rests_on types_checked_goes
end Language.Kernel
