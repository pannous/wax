/- A block's cases closed over its variables, and the types that were added with the constants for them: what the block's facts keep. -/
import replacing
import enclosing
import turned_back
import expanding
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)}

theorem zipped_firsts (keys : List Int) (constants : List Term) : (keys.zip constants).map (fun one => Term.free one.1) = (keys.map Term.free).take constants.length := by
  induction keys generalizing constants with
  | nil => simp
  | cons key rest ih => cases constants <;> simp [ih]
/-- The variables of a block's types, each of its header. -/
def WrittenBlock.entered (block : WrittenBlock) (keys : List Int) : List (Int × Term) := keys.zip (block.types.map (·.type))
theorem WrittenBlock.entered_keys {block : WrittenBlock} {keys : List Int} (long : keys.length = block.types.length) : (block.entered keys).map (·.1) = keys := by simp [entered, List.map_fst_zip, long]
theorem WrittenBlock.entered_at {block : WrittenBlock} {keys : List Int} {one : Int × Term} (among : one ∈ block.entered keys) : ∃ (place : Nat) (type : WrittenType), keys[place]? = some one.1 ∧ block.types[place]? = some type ∧ one.2 = type.type := by
  obtain ⟨place, is⟩ := List.getElem?_of_mem among
  obtain ⟨key, header, a, b, rfl⟩ : ∃ key header, keys[place]? = some key ∧ (block.types.map (·.type))[place]? = some header ∧ (key, header) = one := by
    exact ⟨one.1, one.2, (List.getElem?_zip_eq_some.mp is).1, (List.getElem?_zip_eq_some.mp is).2, rfl⟩
  obtain ⟨type, at_, rfl⟩ := by simpa using b
  exact ⟨place, type, a, at_, rfl⟩
macro "over% " name:str : term => `(variable% $name ∈ "over_types (Checker, Term, list<Term>, InductiveBlock) -> Term")
/-- `over_types`. -/
theorem over_types_goes {block : WrittenBlock} {keys : List Int} {body : Term} {x l w : Value} {state : State} (h : Beside world types s held state.objects) (hx : Held ((s.by held).seen state.objects) body x) (varies : Variables ((s.by held).seen state.objects) keys l)
    (writes : Writes ((s.by held).seen state.objects) block w) (long : keys.length = block.types.length) (apart : keys.Nodup) (known : ∀ key ∈ keys, ∃ type, typedBy types key = some type) :
    Calls exported (key% "over_types (Checker, Term, list<Term>, InductiveBlock) -> Term") [.object s.checker, x, l, w] state (ComesBeside world types s held state fun _ objects value => Held objects (Term.over false (block.entered keys) body) value) := by
  have keys_are := WrittenBlock.entered_keys long
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  ending closed_typed_goes (function := false) (entered := block.entered keys) (state := State.mk _ _ _ _) (by exact h) (by exact hx) (by rw [keys_are]; exact varies) (fun one among => known _ (keys_are ▸ List.mem_map_of_mem among)) (by
    rintro one among v types1 places ⟨locals, _, _, _⟩ stands rfl rfl grown sees hv
    obtain ⟨place, type, key_at, type_at, header⟩ := WrittenBlock.entered_at among
    obtain ⟨address, levels, _, rfl, there, families, items, rfl, families_there, count, each⟩ := writes
    obtain ⟨item, item_is, family, name, y, cases_, rfl, family_there, hy, -⟩ := each place type type_at
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [fun name locals => part_is (hide_sees (sees there (by nofun)) (by nofun)) (State.mk locals state.globals _ state.world) name rfl, List.lookup]
    onward Stands.makes (state := State.mk _ _ _ _) (by exact stands) (place_among_is _ (by exact hv.held) (by exact varies.seen sees)) (fun _ is => is)
    rintro found _ ⟨types2, objects2, rfl, since2, found_is⟩
    obtain rfl : found = .int (place + 1) := by
      rcases found_is with ⟨-, no⟩ | ⟨other, key, rfl, other_at, same⟩
      · exact absurd (List.mem_of_getElem? key_at) (no _ hv)
      · cases same
        obtain rfl := (List.getElem?_inj (List.getElem?_eq_some_iff.mp other_at).1 apart).mp (other_at.trans key_at.symm)
        rfl
    straight []
    onward family_list_item (place + 1) (State.mk _ _ _ _) (by exact hide_sees ((Sees.then sees since2.sees) families_there (by nofun)) (by nofun))
    rintro item' _ ⟨rfl, -, at_⟩
    have at_ := at_ (by omega)
    rw [show ((place : Int) + 1 - 1).toNat = place by omega] at at_
    cases at_.symm.trans item_is
    straight [fun name locals => part_is (hide_sees ((Sees.then sees since2.sees) family_there (by nofun)) (by nofun)) (State.mk locals state.globals _ state.world) name rfl, List.lookup]
    exact ⟨⟨types2, since2⟩, by rw [header]; exact hy.seen (Sees.then sees since2.sees)⟩)
  rintro value _ ⟨types1, objects1, rfl, since1, h1, is⟩
  exact ⟨types1, objects1, rfl, since1, h1, is⟩
rests_on over_types_goes

macro "judged% " name:str : term => `(variable% $name ∈ "inductive_checked (Environment, InductiveBlock, list<Term>) -> InductiveFacts")
/-- The plain block's cases closed over its variables. -/
theorem plain_closed_goes {block : WrittenBlock} {keys : List Int} {q : Nat} {unnested : List (String × Value)} {l w : Value} {state : State} (h : Beside world types s held state.objects) (plain_there : ((s.by held).seen state.objects)[q]? = some (.record "Unnested" unnested))
    (types_is : unnested.lookup "types" = some l) (block_is : unnested.lookup "block" = some w) (varies : Variables ((s.by held).seen state.objects) keys l) (writes : Writes ((s.by held).seen state.objects) block w) (long : keys.length = block.types.length) (apart : keys.Nodup)
    (known : ∀ key ∈ keys, ∃ type, typedBy types key = some type) :
    Calls exported (key% "cases_mapped (InductiveBlock, (Term) -> Term) -> InductiveBlock") [w, .function (key% "λ (fn λ<Checker, Unnested>, Term) -> Term" ∈ "inductive_checked (Environment, InductiveBlock, list<Term>) -> InductiveFacts") [(judged% "c", .object s.checker), (judged% "plain", .object q)]] state
      (ComesBeside world types s held state fun _ objects value => Writes objects (block.turned (Term.over false (block.entered keys))) value ∧ ∀ levels, Levelled ((s.by held).seen state.objects) levels w → Levelled objects levels value) :=
  cases_mapped_goes (g := Term.over false (block.entered keys)) h writes (by
    rintro type - case - x types' news ⟨locals, _, _, _⟩ h' rfl rfl grown sees hx
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [fun name locals => part_is (hide_sees (sees plain_there (by nofun)) (by nofun)) (State.mk locals state.globals _ state.world) name rfl, types_is, block_is]
    ending over_types_goes (state := State.mk _ _ _ _) (by exact h') (by exact hx) (by exact varies.seen sees) (by exact writes.seen sees) long apart (fun key among => let ⟨type, is⟩ := known key among; ⟨type, by obtain ⟨_, rfl⟩ := grown; exact typedBy_later _ _ is⟩)
    rintro value _ ⟨types1, objects1, rfl, since1, h1, is⟩
    exact ⟨types1, objects1, rfl, since1, h1, is⟩)
rests_on plain_closed_goes

list_maps terms_turned term_list "Term" term_list "Term"
/-- The types that were added, as functions of the block's parameters, over its constants. -/
theorem nested_turned_goes {written : WrittenBlock} {nested constants : List Term} {keys : List Int} {q : Nat} {unnested : List (String × Value)} {l w n c : Value} {state : State} (h : Beside world types s held state.objects) (plain_there : ((s.by held).seen state.objects)[q]? = some (.record "Unnested" unnested))
    (types_is : unnested.lookup "types" = some l) (varies : Variables ((s.by held).seen state.objects) keys l) (writes : Writes ((s.by held).seen state.objects) written w) (hn : AllHeld ((s.by held).seen state.objects) nested n) (hc : AllHeld ((s.by held).seen state.objects) constants c)
    (whole : ∀ one ∈ nested, one.loose = 0) (closed : ∀ one ∈ constants, one.loose = 0) (long : constants.length = written.types.length) (enough : written.types.length ≤ keys.length) :
    Calls exported (key% "map (list<Term>, (Term) -> Term) -> list<Term>") [n, .function (key% "λ (fn λ<Unnested, InductiveBlock, list<Term>>, Term) -> Term" ∈ "inductive_checked (Environment, InductiveBlock, list<Term>) -> InductiveFacts") [(judged% "plain", .object q), (judged% "written", w), (judged% "constants", c)]] state
      (ComesBeside world types s held state fun _ objects value => AllHeld objects (nested.map (Term.instead (keys.zip constants))) value) := by
  obtain ⟨list, items, rfl, listed, count, each⟩ := hn
  refine Calls.then (terms_turned (depth := 0) (Itemwise nested fun one objects value => Held objects (one.instead (keys.zip constants)) value) (Itemwise.lasts fun sees is => is.seen sees) (state := state) h (by exact listed) (by intro place item at_; simp at at_) ?_) ?_
  · rintro out results item types1 ⟨locals, _, _, _⟩ at_ h1 rfl rfl grown sees told
    have few : results.length < nested.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
    have one_is := List.getElem?_eq_getElem few
    obtain ⟨other, at_other, hx⟩ := each _ _ one_is
    cases at_.symm.trans at_other
    obtain ⟨address, levels, _, rfl, there, families, family_items, rfl, families_there, family_count, -⟩ := writes
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [fun name locals => part_is (hide_sees (sees plain_there (by nofun)) (by nofun)) (State.mk locals state.globals _ state.world) name rfl, fun name locals => part_is (hide_sees (sees there (by nofun)) (by nofun)) (State.mk locals state.globals _ state.world) name rfl, types_is, List.lookup]
    refine (family_list_count _ (by exact hide_sees (sees families_there (by nofun)) (by nofun)) _).mpr ?_
    straight []
    onward Beside.goes (state := State.mk _ _ _ _) (by exact h1) fun places stands sees' => first_comes (terms := keys.map .free) family_items.length stands (by simpa [family_count] using enough) (by exact (varies.seen (Sees.then sees sees')).held)
    rintro _ _ ⟨types2, objects2, rfl, since2, h2, taken, taken_is, first⟩
    obtain rfl : taken = written.types.length := by omega
    straight []
    have zipped : (keys.zip constants).map (fun one => Term.free one.1) = (keys.map Term.free).take written.types.length := by
      rw [← long]; exact zipped_firsts keys constants
    have beside : (keys.zip constants).map (·.2) = constants := by rw [List.map_snd_zip]; omega
    have seen2 : Sees _ _ := Sees.then sees since2.sees
    ending Beside.makes_term (state := State.mk _ _ _ _) (by exact h2) fun {seen} sees' => instead_of_is (standing := keys.zip constants) seen ((hx.seen seen2).seen sees') (whole _ (List.getElem_mem few)) (fun one among => closed _ (List.of_mem_zip among).2) (by rw [zipped]; exact first.seen sees') (by rw [beside]; exact (hc.seen seen2).seen sees')
    rintro value _ ⟨types3, objects3, rfl, since3, h3, is⟩
    have since := since2.then since3
    exact ⟨types3, objects3, rfl, since, h3, Itemwise.next (holds := fun one objects value => Held objects (Term.instead (keys.zip constants) one) value) (fun sees is => is.seen sees) told since.sees one_is is⟩
  · rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
    obtain ⟨types1, objects1, rfl, since1, h1, out, results, rfl, there, count', told⟩ := given
    exact ⟨types1, objects1, rfl, since1, h1, Itemwise.each _ told there (by omega) fun _ _ is => is⟩
rests_on nested_turned_goes
end Language.Kernel
