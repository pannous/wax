/- The types a block is written with: those of its types and of their cases, what each of its declarations rests on. -/
import block_names
import depending
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {own : Nat → Bool}

macro "written_λ% " name:str : term => `(key% $name ∈ "types_written (InductiveBlock) -> list<Term>")
list_news written_cases_typed case_list "WrittenCase" term_list "Term"
list_flattens types_joined written_family_list "BlockType" term_list "Term"

/-- The type of a type, then those of its cases. -/
def WrittenType.terms (type : WrittenType) : List Term := type.type :: type.cases
/-- Those of all types of a block. -/
def WrittenBlock.terms (block : WrittenBlock) : List Term := block.types.flatMap (·.terms)

/-- One type's. -/
theorem type_terms {type : WrittenType} {value : Value} {now : State} (old : Old own now.objects) (writes : WritesType (hide own now.objects) type value) :
    Calls exported (written_λ% "λ (fn λ, BlockType) -> list<Term>") [value] now (Adds own now fun objects value => ∃ group, Items objects group value ∧ Conveys objects type.terms group) [] := by
  obtain ⟨locals, globals, objects, output⟩ := now
  obtain ⟨address, name, x, _, rfl, there, held, c, cases_, rfl, listed, long, each⟩ := writes
  have part := fun name locals more => part_is (kept more (hide_sees there (by nofun))) (State.mk locals globals (objects ++ more) output) name rfl
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [fun name locals => part_is (hide_sees there (by nofun)) (State.mk locals globals objects output) name rfl, part, List.lookup]
  have grown : Sees (hide own objects) (hide own (objects ++ [Object.list [x]])) := hide_grows (own := own) old _
  onward written_cases_typed (own := own) (state := State.mk _ _ _ _) (by exact old.more) (fun place objects value => ∃ case, type.cases[place]? = some case ∧ Held objects case value) (fun sees ⟨case, is, held⟩ => ⟨case, is, held.seen sees⟩) (by exact kept _ (hide_sees listed (by nofun))) (by
    intro place item is now own' _ _ _ sees
    have low : place < type.cases.length := by rw [← long]; exact (List.getElem?_eq_some_iff.mp is).1
    obtain ⟨other, is', address, name, y, rfl, case_there, held⟩ := each place _ (List.getElem?_eq_getElem low)
    cases is.symm.trans is'
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is (hide_sees (sees (grown case_there (by nofun)) (by nofun)) (by nofun)), List.lookup]
    exact ⟨_, List.getElem?_eq_getElem low, (held.seen grown).seen sees⟩)
  rintro _ _ ⟨more, rfl, out, results, rfl, out_there, count, told⟩
  straight []
  ending term_list_joined (State.mk _ _ _ _) (a := objects.length) (items := [x]) (by show (objects ++ [Object.list [x]] ++ more)[objects.length]? = _; simp) (by exact hide_sees out_there (by nofun))
  rintro _ _ ⟨more', w, rfl, rfl, high, joined⟩
  have free : own w = false := by
    cases is : own w
    · rfl
    · have before := old _ is; simp only [List.length_append, List.length_cons, List.length_nil] at high before; have : w < objects.length := before; omega
  have last : Sees (hide own (objects ++ [Object.list [x]] ++ more)) (hide own (objects ++ [Object.list [x]] ++ more ++ more')) := hide_grows (own := own) old.more.more _
  have here := (held.seen grown).seen (hide_grows (own := own) old.more more)
  refine ⟨[.list [x]] ++ more ++ more', by simp, x :: results, ⟨w, rfl, shown_at (by simpa using joined) free⟩, fun item among => ?_, fun term among => ?_⟩
  · rcases List.mem_cons.mp among with rfl | among
    · exact ⟨_, List.mem_cons_self, by simpa using here.seen last⟩
    · obtain ⟨place, is⟩ := List.getElem?_of_mem among
      obtain ⟨case, case_is, held⟩ := told place _ is
      exact ⟨case, List.mem_cons_of_mem _ (List.mem_of_getElem? case_is), by simpa using held.seen last⟩
  · rcases List.mem_cons.mp among with rfl | among
    · exact ⟨_, List.mem_cons_self, by simpa using here.seen last⟩
    · obtain ⟨place, is⟩ := List.getElem?_of_mem among
      have low : place < results.length := by rw [count, long]; exact (List.getElem?_eq_some_iff.mp is).1
      obtain ⟨case, case_is, held⟩ := told place _ (List.getElem?_eq_getElem low)
      cases is.symm.trans case_is
      exact ⟨_, List.mem_cons_of_mem _ (List.getElem_mem low), by simpa using held.seen last⟩
rests_on type_terms

/-- All of them. -/
theorem types_written_told {written : WrittenBlock} {w : Value} {state : State} (old : Old own state.objects) (writes : Writes (hide own state.objects) written w) :
    Calls exported (key% "types_written (InductiveBlock) -> list<Term>") [w] state (Adds own state fun objects value => ∃ given, Items objects given value ∧ Conveys objects written.terms given) := by
  obtain ⟨locals, globals, objects, output⟩ := state
  obtain ⟨address, levels, _, rfl, there, list, items, rfl, listed, long, each⟩ := writes
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  ending types_joined (own := own) (state := State.mk _ _ _ _) (by exact old) (fun place objects group => ∀ type, written.types[place]? = some type → Conveys objects type.terms group) (fun sees told type is => (told type is).seen sees) (by exact hide_sees listed (by nofun)) (by
    intro place item is now own' _ _ old' sees
    have type_is := List.getElem?_eq_getElem (show place < written.types.length by rw [← long]; exact (List.getElem?_eq_some_iff.mp is).1)
    obtain ⟨other, is', writes⟩ := each place _ type_is
    cases is.symm.trans is'
    refine (type_terms old' (writes.seen sees)).rightly ?_
    rintro value _ ⟨more, rfl, group, items, telling⟩
    exact ⟨more, rfl, _, items, fun type is => by cases type_is.symm.trans is; exact telling⟩)
  rintro value _ ⟨more, rfl, out, groups, rfl, there, count, told⟩
  refine ⟨more, rfl, groups.flatten, ⟨out, rfl, there⟩, fun item among => ?_, fun term among => ?_⟩
  · obtain ⟨group, among, inside⟩ := List.mem_flatten.mp among
    obtain ⟨place, is⟩ := List.getElem?_of_mem among
    have type_is := List.getElem?_eq_getElem (show place < written.types.length by rw [← long, ← count]; exact (List.getElem?_eq_some_iff.mp is).1)
    obtain ⟨term, term_in, held⟩ := (told place _ is _ type_is).1 item inside
    exact ⟨term, List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? type_is, term_in⟩, held⟩
  · obtain ⟨type, among, inside⟩ := List.mem_flatMap.mp among
    obtain ⟨place, is⟩ := List.getElem?_of_mem among
    have low : place < groups.length := by rw [count, long]; exact (List.getElem?_eq_some_iff.mp is).1
    obtain ⟨item, item_in, held⟩ := (told place _ (List.getElem?_eq_getElem low) _ is).2 term inside
    exact ⟨item, List.mem_flatten.mpr ⟨_, List.getElem_mem low, item_in⟩, held⟩
rests_on types_written_told
end Language.Kernel
