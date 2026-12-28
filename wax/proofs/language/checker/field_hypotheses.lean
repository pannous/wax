/- The hypothesis a recursor gives for a field that holds a type of its block, as the kernel makes it. -/
import uncovering
import computing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)} {m : Making} {block : WrittenBlock} {counts : List Nat} {anywhere : Bool} {r : Nat} {fields : List (String × Value)}

/-- What is left of a list without its first ones, of a shorter list nothing. -/
theorem dropped_any {terms : List Term} {list : Value} {state : State} (count : Nat) (all : AllHeld state.objects terms list) :
    Calls exported (key% "drop (list<Term>, int) -> list<Term>") [list, .int count] state (New state (AllHeld · (terms.drop count))) := by
  by_cases within : count ≤ terms.length
  · exact dropped_is count all within
  have counted := count_is all
  have least (a b : Int) : Gives exported (key% "min (int, int) -> int") [.int a, .int b] (.int (min a b)) := by
    word_does [↓(below _ _).calls]
    constructor <;> intro h <;> omega
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  refine (counted _ (by rfl) _).mpr ?_
  body_does [↓(least _ _).calls, Int.min_eq_right (show (terms.length : Int) ≤ count by omega)]
  refine (counted _ (by rfl) _).mpr ?_
  body_does [↓(subtracted _ _).calls]
  refine (ranged _ _ _ _).mpr ?_
  body_does
  refine Calls.new (cut_is (terms := terms) (from_ := terms.length) (last := terms.length - 1) (all.later _) (by simp [Int.min_eq_right (show (terms.length : Int) ≤ count by omega)]) 0 (by omega) (by omega)) ?_
  intro value more is
  body_does
  rw [List.take_zero] at is
  rw [List.drop_eq_nil_of_le (by omega)]
  exact ⟨_, _, rfl, by simp only [List.append_assoc]; rfl, is⟩
/-- Where among these a term stands, counted from 1, or 0. -/
def Among (among : List Term) (term : Term) (_ : List Object) (value : Value) : Prop := value = .int 0 ∨ ∃ place : Nat, value = .int (1 + place) ∧ among[place]? = some term
theorem placed_among_is {term : Term} {among : List Term} {x list : Value} (state : State) (hx : Held state.objects term x) (hl : AllHeld state.objects among list) :
    Calls exported (key% "place_among (Term, list<Term>) -> int") [x, list] state (New state (Among among term)) := by
  obtain ⟨address, items, rfl, there, long, each⟩ := hl
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  refine Calls.new (term_places (fun place => among[place]? = some term) (fun _ => True) (State.mk _ _ _ _) ⟨address, rfl, there⟩ ?_) ?_
  · intro done item at_
    obtain ⟨own, given⟩ : ∃ own, among[done]? = some own := ⟨_, List.getElem?_eq_getElem (long ▸ (List.getElem?_eq_some_iff.mp at_).1)⟩
    obtain ⟨_, is, hown⟩ := each done own given
    rw [at_] at is; cases is
    refine ⟨_, _, rfl, fun after more objects => Calls.of_does (function := _) (by known) (by rfl) ?_⟩
    body_does
    obtain ⟨_, _, _, _⟩ := after; subst objects
    refine Calls.new (same_is own term _ _ (State.mk _ _ _ _) (by exact hown.later more) (by exact hx.later more)) ?_
    rintro value new ⟨yes, rfl, is, -⟩
    body_does
    exact ⟨_, new, rfl, rfl, yes, rfl, fun y => by rw [given, is y], fun _ => trivial⟩
  · rintro value more (⟨rfl, -⟩ | ⟨place, rfl, _, is⟩)
    · body_does
      exact ⟨_, more, rfl, rfl, .inl rfl⟩
    · body_does
      exact ⟨_, more, rfl, rfl, .inr ⟨place, by rw [Int.add_comm], is⟩⟩
rests_on placed_among_is
theorem placed_among_goes {term : Term} {among : List Term} {x list : Value} {state : State} (h : Beside world types s held state.objects) (hx : Held ((s.by held).seen state.objects) term x) (hl : AllHeld ((s.by held).seen state.objects) among list) :
    Calls exported (key% "place_among (Term, list<Term>) -> int") [x, list] state (ComesBeside world types s held state fun _ objects value => Among among term objects value) :=
  h.goes fun places stands sees => stands.makes (placed_among_is (state.hiding (s.with places).own) (hx.seen sees) (hl.seen sees)) fun _ held => held
/-- A list has no item at 0. -/
theorem local_list_none {address : Nat} {items : List Value} (state : State) (there : state.objects[address]? = some (.list items)) :
    Calls exported (key% "# (list<Local>, int) -> Local") [.object address, .int 0] state (Right fun _ _ => False) := by
  have counts := fun locals post => local_list_count (State.mk locals state.globals state.objects state.world) there post
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  straight [↓(below _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls, ↓counts, item_operates there]
  exact ⟨by simp [noItem], by simp [noItem, called], trivial⟩
/-- There is no motive at 0. -/
theorem motive_applied_never {i x q : Value} {state : State} (h : Beside world types s held state.objects) (r_in : (r, .record "Making" fields) ∈ held) (q_is : fields.lookup "motives" = some q)
    (bounds : Each ((s.by held).seen state.objects) (Binding ((s.by held).seen state.objects)) m.motives q) :
    Calls exported (key% "motive_applied (Making, int, list<Term>, Term) -> Term") [.object r, .int 0, i, x] state (Right fun _ _ => False) := by
  obtain ⟨list, items, rfl, there, -⟩ := bounds
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is (h.is r_in), q_is]
  refine Calls.go (local_list_none (State.mk _ _ _ _) (by exact hide_sees there (by nofun))) (by easily) ?_
  rintro _ _ bad; exact bad.elim

/-- A hypothesis read of the kernel's record of it. -/
def InductionHeld (objects : List Object) (one : Induction) (value : Value) : Prop := ∃ address b i f h, value = .object address ∧
  objects[address]? = some (.record "Induction" [("binders", b), ("of", .int (1 + one.of)), ("indices", i), ("field", f), ("hypothesis", h)]) ∧
  Each objects (Binding objects) one.binders b ∧ AllHeld objects one.indices i ∧ Varies objects one.field f ∧ Binding objects one.hypothesis h
theorem InductionHeld.seen {objects others : List Object} {one : Induction} {value : Value} (sees : Sees objects others) (h : InductionHeld objects one value) : InductionHeld others one value := by
  obtain ⟨address, b, i, f, v, rfl, there, hb, hi, hf, hv⟩ := h
  exact ⟨address, b, i, f, v, rfl, sees there (by nofun), hb.seen sees fun _ _ is => is.seen sees, hi.seen sees, hf.seen sees, hv.seen sees⟩
/-- The hypothesis for this field: its type gone into, and what is to be shown of what it gives, with a variable of its own. -/
def InductionMade (world : World) (types : List Term) (m : Making) (field : Int × Term) (types' : List Term) (one : Induction) : Prop :=
  ∃ types1 rest given, Later (typedBy types) (typedBy types1) ∧ Later (typedBy types1) (typedBy types') ∧ one.field = field.1 ∧ Uncovers world (typedBy types1) field.2 one.binders rest ∧ (one.binders.map (·.1)).Nodup ∧
    (∀ binder ∈ one.binders, typedBy types binder.1 = none ∧ typedBy types1 binder.1 = some binder.2) ∧ one.of < m.types.length ∧ rest = (m.types.getD one.of (.bound 0)).applied given ∧ one.indices = given.drop m.parameters.length ∧
    typedBy types1 one.hypothesis.1 = none ∧ typedBy types' one.hypothesis.1 = some one.hypothesis.2 ∧
    one.hypothesis.2 = Term.over false one.binders (m.motive one.of one.indices ((Term.free one.field).applied (variables_of one.binders))) ∧ Fit world types' 0 (.free one.hypothesis.1) ∧
    (∀ index ∈ one.indices, Fit world types1 0 index) ∧ ∀ some_, Closed (typedBy types1) some_ → Inside some_ field.2 → Stays some_ one.binders rest
theorem induction_made' (a b c d e : Value) (state : State) (post : Post) : Calls exported (key% "Induction (list<Local>, int, list<Term>, Term, Local) -> Induction") [a, b, c, d, e] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Induction" [("binders", a), ("of", b), ("indices", c), ("field", d), ("hypothesis", e)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does

/-- `induction_made`. -/
theorem induction_made_goes {depth : Nat} (less : Below world depth) {field : Int × Term} {x q : Value} {state : State} (h : Beside world types s held state.objects) (globals : state.globals = s.shared) (r_in : (r, .record "Making" fields) ∈ held)
    (shares : Shares world types s m block counts anywhere ((s.by held).seen state.objects) fields) (q_is : fields.lookup "motives" = some q)
    (motives : Each ((s.by held).seen state.objects) (Binding ((s.by held).seen state.objects)) m.motives q) (motives_fit : ∀ one ∈ m.motives, Fit world types 0 (.free one.1))
    (bound : Binding ((s.by held).seen state.objects) field x) (typed : typedBy types field.1 = some field.2) :
    Calls (checking depth) (key% "induction_made (Making, Local) -> Induction") [.object r, x] state (ComesBeside world types s held state fun types' objects value => ∃ one, InductionMade world types m field types' one ∧ InductionHeld objects one value) := by
  have named : ∃ name, Gives exported (key% "INDUCTION () -> text") [] (.text name) := ⟨"induction", by word_does []⟩
  obtain ⟨name, named⟩ := named
  obtain ⟨-, c_is, -, ⟨t, t_is, standing⟩, ⟨p, p_is, bounds⟩, -, known, fits, -⟩ := id shares
  obtain ⟨f_, binder, d, v, rfl, there, hd, varies⟩ := id bound
  refine Calls.right (function := function% "induction_made (Making, Local) -> Induction") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is (h.is r_in), c_is, part_is (hide_sees there (by nofun)), List.lookup]
  onward judged_goes depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact h) (by exact globals) (by exact hd) (h.stands.checking.supposed_fits typed)
  rintro _ _ ⟨types1, objects1, rfl, since1, h1, entered, rest, address, l, y, rfl, opened, uncovers, apart_, news, rest_fits, binds, hrest, stays⟩
  have parts := Term.heads rest rest_fits
  straight [part_is (hide_sees opened (by nofun)), List.lookup]
  onward head_is rest y (State.mk _ _ _ _) hide_sees hrest
  rintro w _ ⟨rfl, hw⟩
  straight [part_is (h1.is r_in), t_is]
  onward placed_among_goes (state := State.mk _ _ _ _) (by exact h1) (by exact hw) (by exact standing.seen since1.sees)
  rintro o _ ⟨types2, objects2, rfl, since2, h2, found⟩
  have sees2 : Sees ((s.by held).seen state.objects) ((s.by held).seen objects2) := Sees.then since1.sees since2.sees
  straight [part_is (hide_sees (since2.sees opened (by nofun)) (by nofun)), List.lookup]
  onward h2.goes (state := State.mk _ _ _ _) fun places stands sees => arguments_comes stands ((hrest.seen since2.sees).seen sees)
  rintro a _ ⟨types3, objects3, rfl, since3, h3, ha⟩
  have sees3 : Sees ((s.by held).seen state.objects) ((s.by held).seen objects3) := Sees.then sees2 since3.sees
  obtain ⟨p', items, rfl, p_there, long, -⟩ := id bounds
  straight [part_is (h3.is r_in), p_is]
  refine (local_list_count _ (by exact hide_sees (sees3 p_there (by nofun)) (by nofun)) _).mpr ?_
  rw [long]
  straight []
  onward h3.goes (state := State.mk _ _ _ _) fun places stands sees => stands.makes (dropped_any (state := (State.mk _ _ _ _).hiding (s.with places).own) m.parameters.length (ha.seen sees)) fun sees held => held.seen sees
  rintro i _ ⟨types4, objects4, rfl, since4, h4, hi⟩
  have sees4 : Sees ((s.by held).seen state.objects) ((s.by held).seen objects4) := Sees.then sees3 since4.sees
  have since24 := since2.then (since3.then since4)
  straight [part_is (hide_sees (since24.sees opened (by nofun)) (by nofun)), part_is (hide_sees (sees4 there (by nofun)) (by nofun)), List.lookup]
  onward variables_goes (state := State.mk _ _ _ _) (by exact h4) (by exact binds.seen since24.sees fun _ _ is => is.seen since24.sees)
  rintro vs _ ⟨types5, objects5, rfl, since5, h5, hvs, -⟩
  straight []
  onward Beside.makes_term (state := State.mk _ _ _ _) (by exact h5) fun {seen} sees => apply_all_is seen ((varies.held.seen (Sees.then sees4 since5.sees)).seen sees) (hvs.seen sees)
  rintro b _ ⟨types6, objects6, rfl, since6, h6, hb⟩
  have since46 := since5.then since6
  have since26 := since24.then since46
  have sees6 : Sees ((s.by held).seen state.objects) ((s.by held).seen objects6) := Sees.then sees4 since46.sees
  straight []
  rcases found with rfl | ⟨place, rfl, at_⟩
  · refine Calls.go (motive_applied_never (m := m) (state := State.mk _ _ _ _) (by exact h6) (by exact r_in) q_is (by exact motives.seen sees6 fun _ _ is => is.seen sees6)) (by easily) ?_
    rintro _ _ bad; exact bad.elim
  onward motive_applied_goes (m := m) (state := State.mk _ _ _ _) (by exact h6) (by exact r_in) q_is (by exact motives.seen sees6 fun _ _ is => is.seen sees6) (by exact hi.seen since46.sees) (by exact hb)
  rintro z _ ⟨types7, objects7, rfl, since7, h7, low, hz⟩
  have since27 := since26.then since7
  straight [part_is (hide_sees (since27.sees opened (by nofun)) (by nofun)), List.lookup]
  onward pis_goes (state := State.mk _ _ _ _) (by exact h7) (by exact hz) (by exact binds.seen since27.sees fun _ _ is => is.seen since27.sees)
  rintro type _ ⟨types8, objects8, rfl, since8, h8, htype⟩
  have since28 := since27.then since8
  have since18 := since1.then since28
  have body_fits : Fit world types8 0 (m.motive place (rest.arguments.drop m.parameters.length) ((Term.free field.1).applied (variables_of entered))) := by
    refine Fit.applied (fun value among => ?_) (variables_fit (fun one among => since18.fits (motives_fit one among)) _ (by
      have low' : place < (variables_of m.motives).length := by simpa [variables_of] using low
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem low']; exact List.getElem_mem low'))
    rcases List.mem_append.mp among with among | among
    · exact since28.fits (parts.2 value (List.mem_of_mem_drop among))
    · obtain rfl := List.mem_singleton.mp among
      exact Fit.applied (variables_fit fun one among => ⟨_, since28.extends (news one among).2⟩) ⟨_, since18.extends typed⟩
  have type_fits := Fit.over (function := false) (entered := entered) (fun one among => h8.stands.checking.supposed_fits (id := one.1) (since28.extends (news one among).2)) body_fits
  straight [part_is (h8.is r_in), c_is, ↓named.calls, part_is (hide_sees (since28.sees opened (by nofun)) (by nofun)), part_is (hide_sees ((Sees.then since18.sees fun there _ => there) there (by nofun)) (by nofun)), List.lookup]
  onward Beside.enters_local name (state := State.mk _ _ _ _) (by exact h8) (by exact htype) type_fits
  rintro value _ ⟨types9, objects9, rfl, since9, h9, key, new, bound9, free9, known9, -⟩
  have since29 := since28.then since9
  have sees9 : Sees ((s.by held).seen state.objects) ((s.by held).seen objects9) := Sees.then since18.sees since9.sees
  have since49 := since46.then (since7.then (since8.then since9))
  straight [↓induction_made']
  obtain ⟨since10, h10⟩ := h9.makes [.record "Induction" [("binders", l), ("of", .int (1 + place)), ("indices", i), ("field", v), ("hypothesis", value)]]
  have placed : place < m.types.length := (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨types9, since18.then (since9.then since10), h10, ⟨entered, place, rest.arguments.drop m.parameters.length, field.1, (key, _)⟩, ⟨types1, rest, rest.arguments, since1.extends, since29.extends, rfl, uncovers, apart_, news, placed, ?_, rfl, since28.before new, known9, rfl, free9, fun value among => parts.2 value (List.mem_of_mem_drop among), stays⟩,
    _, l, i, v, value, rfl, h9.stands.sees_new (Nat.le_refl _) (by simp), binds.seen (since29.then since10).sees fun _ _ is => is.seen (since29.then since10).sees, hi.seen (since49.then since10).sees, varies.seen (Sees.then sees9 since10.sees), bound9.seen since10.sees⟩
  rw [List.getD_eq_getElem?_getD, at_, Option.getD_some, Term.taken_apart]
rests_on induction_made_goes
end Language.Kernel
