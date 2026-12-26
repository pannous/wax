/- How the checker's own functions are followed, call by call; the operations on lists that change, and on machine words. -/
import followed
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ### Lists that change -/

/-- The state with this list at a place that held another. -/
def _root_.Language.Forms.State.listed (state : State) (address : Nat) (items : List Value) : State := { state with objects := state.objects.set address (.list items) }
/-- An item of a list, wherever it was asked for. -/
def Item (items : List Value) (at_ : Int) (value : Value) : Prop := value ∈ items ∧ (0 < at_ → items[(at_ - 1).toNat]? = some value)

theorem at_least (a b : Int) : Gives exported (key% ">= (int, int) -> bool") [.int a, .int b] (.truth (decide (a ≥ b))) := by word_does []
theorem differ (a b : Int) : Gives exported (key% "!= (int, int) -> bool") [.int a, .int b] (.truth (decide (a ≠ b))) := by word_does []
theorem position (n : Int) (low : 0 ≤ n) : Gives exported (key% "position_of_index (int) -> int") [.int n] (.int (n + 1)) := by
  have : ¬ n < 0 := by omega
  word_does [↓(below _ _).calls, ↓(added _ _).calls, this]

section
variable {locals globals : List (String × Value)} {objects : List Object} {world : Host.World} {address : Nat} {items : List Value}
theorem count_operates (there : objects[address]? = some (.list items)) : exported.operate (State.mk locals globals objects world) "list_count" [.object address] = (State.mk locals globals objects world, .value (.int items.length)) := by
  simp [operates_all, State.operate, State.items, there]
theorem item_operates {place : Int} (there : objects[address]? = some (.list items)) : exported.operate (State.mk locals globals objects world) "list_item" [.object address, .int place] =
    (State.mk locals globals objects world, if place < 0 then noItem else (items[place.toNat]?.map Outcome.value).getD noItem) := by simp [operates_all, State.operate, State.items, there]
theorem set_operates {place : Int} {value : Value} (there : objects[address]? = some (.list items)) : exported.operate (State.mk locals globals objects world) "list_set" [.object address, .int place, value] =
    if ¬ (0 ≤ place ∧ place < items.length) then (State.mk locals globals objects world, noItem) else (State.mk locals globals (objects.set address (.list (items.set place.toNat value))) world, .value .nothing) := by
  simp [operates_all, State.operate, State.items, there]
theorem add_operates {value : Value} (there : objects[address]? = some (.list items)) : exported.operate (State.mk locals globals objects world) "list_add" [.object address, value] = (State.mk locals globals (objects.set address (.list (items ++ [value]))) world, .value .nothing) := by
  simp [operates_all, State.operate, State.items, there]
theorem pop_operates (there : objects[address]? = some (.list items)) : exported.operate (State.mk locals globals objects world) "list_pop" [.object address] =
    match items.getLast? with | some last => (State.mk locals globals (objects.set address (.list items.dropLast)) world, .value last) | none => (State.mk locals globals objects world, noneLeft) := by
  simp [operates_all, State.operate, State.items, there]; rfl
theorem less_operates {a b : Int} (state : State) : exported.operate state "int.lt" [.int a, .int b] = (state, .value (.truth (decide (a < b)))) := rfl
theorem more_operates {a b : Int} (state : State) : exported.operate state "int.add" [.int a, .int b] = (state, .value (.int (a + b))) := rfl
theorem optional_int {n : Int} (state : State) : exported.operate state "optional_value" [.int n] = (state, .value (.int n)) := rfl
theorem optional_object {address : Nat} (state : State) : exported.operate state "optional_value" [.object address] = (state, .value (.object address)) := rfl
theorem operates_alike (depth : Nat) : (checking depth).operate = exported.operate := rfl
/-- What is asked of an item taken. -/
theorem item_right {place : Int} {found : Option Value} {gives : Value → State → Prop} {state : State} (is : ∀ value, 0 ≤ place → found = some value → gives value state) :
    ¬ (if place < 0 then noItem else (found.map Outcome.value).getD noItem) = .deeper ∧ ¬ called (if place < 0 then noItem else (found.map Outcome.value).getD noItem) = .deeper ∧
      Right gives (called (if place < 0 then noItem else (found.map Outcome.value).getD noItem)) state := by
  split
  · exact ⟨by simp [noItem], by simp [noItem, called], trivial⟩
  · cases found with
    | none => exact ⟨by simp [noItem], by simp [noItem, called], trivial⟩
    | some value => exact ⟨by simp, by simp [called], is value (by omega) rfl⟩
end

theorem refuses_only {depth : Nat} {key : String} : (checking depth).refuses key = (key == key% "refused (text, text) -> never" || (key == key% "raise (text) -> never" || false)) := by
  simp [Program.refuses, refusing, Program.followed]; rfl
theorem calls_alike {program : Program} {key : String} {values values' : List Value} {state state' : State} (post : Post) (held : List (String × Value)) (one : values = values') (two : state = state') :
    Calls program key values state post held = Calls program key values' state' post held := by rw [one, two]
theorem meets_alike {program : Program} {form : Form} {state state' : State} (post : Post) (one : state = state') : Meets program form state post = Meets program form state' post := by rw [one]
open Lean Meta Simp in
/-- A call of a function that ends is one in the program itself; what comes after a call that is not known is left as it is until the call is. -/
simproc ↓calls_stay (Calls _ _ _ _ _ _) := fun call => do
  let call := call.consumeMData
  if call.isHeadBetaTarget then return .visit { expr := call.headBeta }
  let parts := call.getAppArgs
  unless parts.size == 6 do throwError "odd {parts.size} {repr call}"
  if let .lit (.strVal key) := parts[1]! then
    if parts[0]!.isAppOf ``checking && !endless.contains key then
      let other := mkExpectedPropHint (← mkEqRefl (mkConst ``false)) (← mkEq (← mkAppM ``List.contains #[mkConst ``endless, mkStrLit key]) (mkConst ``false))
      let proof ← mkAppOptM ``ends_as_before #[parts[0]!.getArg! 0, mkStrLit key, parts[2]!, parts[3]!, parts[4]!, parts[5]!, other]
      let some (_, there) := (← inferType proof).iff? | return .continue
      return .visit { expr := there, proof? := ← mkPropExt proof }
  let values ← simp parts[2]!
  let state ← simp parts[3]!
  return .done { expr := mkAppN call.getAppFn ((parts.set! 2 values.expr).set! 3 state.expr), proof? := ← mkAppOptM ``calls_alike #[parts[0]!, parts[1]!, none, none, none, none, parts[4]!, parts[5]!, ← values.getProof, ← state.getProof] }
open Lean Meta Simp in
simproc ↓meets_stay (Meets _ _ _ _) := fun call => do
  let call := call.consumeMData
  if call.isHeadBetaTarget then return .visit { expr := call.headBeta }
  let parts := call.getAppArgs
  let state ← simp parts[2]!
  return .done { expr := mkAppN call.getAppFn (parts.set! 2 state.expr), proof? := ← mkAppOptM ``meets_alike #[parts[0]!, parts[1]!, none, none, parts[3]!, ← state.getProof] }

theorem on_ending {gives : Value → State → Prop} {locals : List (String × Value)} {value : Value} {state : State} : Ending gives locals (.value value) state ↔ gives value { state with locals } := .rfl
theorem on_ending_given {gives : Value → State → Prop} {locals : List (String × Value)} {value : Value} {state : State} : Ending gives locals (.given value) state ↔ gives value { state with locals } := .rfl
/-- After such a call the run goes on with what is known of its value. -/
theorem _root_.Language.Forms.Calls.go {program : Program} {key : String} {values : List Value} {state : State} {gives : Value → State → Prop} {next : Value → State → Prop} {post : Post} {held : List (String × Value)}
    (h : Calls program key values state (Right gives) held) (easy : post.easy) (goes : ∀ value after, gives value after → next value after) : Calls program key values state (.onValue next post) held := by
  refine h.then fun outcome after is => ?_
  cases outcome <;> first | exact goes _ _ is | exact easy _ _ trivial | exact is.elim
/-- A function that ends, from its body, where only its value counts. -/
theorem _root_.Language.Forms.Calls.plainly {program : Program} {key : String} {function : Function} {values : List Value} {state : State} {gives : Value → State → Prop} {held : List (String × Value)}
    (known : program.function key = some function) (fits : function.parameters.length = values.length)
    (h : does program function.body { state with locals := held ++ function.parameters.zip values } (Ending gives state.locals)) (whole : program.reach = none := by rfl) : Calls program key values state (Right gives) held := by
  refine Calls.of_does known fits (whole := whole) ?_
  have same : (fun outcome after => called outcome ≠ .deeper ∧ Right gives (called outcome) { after with locals := state.locals }) = Ending gives state.locals := by
    funext outcome after; cases outcome <;> simp [called, Right, Ending]
  rw [same]; exact h
/-- Such a call as a body's last. -/
theorem _root_.Language.Forms.Calls.ends_so {program : Program} {key : String} {values : List Value} {state : State} {gives gives' : Value → State → Prop} {locals held : List (String × Value)}
    (h : Calls program key values state (Right gives) held) (goes : ∀ value after, gives value after → gives' value { after with locals }) : Calls program key values state (Ending gives' locals) held := by
  refine h.then fun outcome after is => ?_
  cases outcome <;> first | exact goes _ _ is | trivial | exact is.elim
/-- A loop of the followed checker: what its rounds keep holds when it is over, which it need not be. -/
theorem Meets.turns {depth : Nat} {condition body : Form} {post : Post} (kept : State → Prop)
    (round : ∀ state, kept state → does (checking depth) condition state (.onValue (fun value state => Chooses (does (checking depth) body state (Rounds kept post)) (post (.value .nothing) state) value) post)) :
    ∀ state, kept state → Meets (checking depth) (.loop condition body) state post := Meets.whenever kept round
/-- A counted loop of the followed checker, as `Meets.each` for the program. -/
theorem Meets.times {depth : Nat} {key : String} {body : Form} {state : State} {post : Post} {limit : Int} (held : Nat → State → Prop) (count : Nat) (is : limit = count)
    (round : ∀ (done : Nat) now, done < count → held done now → does (checking depth) body (now.write key (.int (done + 1))) (Round (fun after => held (done + 1) after ∧ after.read key = some (.int (done + 1)) ∧ after.read (limitOf key) = now.read (limitOf key)) post))
    (start : held 0 (state.counting key count)) (ends : ∀ now, held count now → post (.value .nothing) now) :
    (checking depth).counts limit ∧ Meets (checking depth) (counted key body) (state.counting key limit) post := by
  subst is
  refine ⟨⟨by simp only [leastLimit]; omega, nofun⟩, Meets.counts held count ?_ ?_ round start ends⟩
  · intro done now _ at_ limit; round_does [operates_alike, less_operates, at_, limit]
  · intro done now post _ at_ goes
    round_does [operates_alike, more_operates, at_]
    exact Eq.mp (congrArg _ (on_value_same _).symm) goes
/-- Failures are allowed here. -/
macro "easily" : tactic => `(tactic| repeat first | exact Ending.easy _ _ | exact Right.easy _ | refine Post.onValue_easy ?_ | refine Rounds.easy ?_)
/-- Goes past a call by what it gives. -/
macro "onward " call:term : tactic => `(tactic| (refine Calls.go $call ?_ ?_; · easily))

/-- Computes what a body of the checker does down to its calls and its lists' operations. -/
syntax "straight" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| straight [$more,*]) => `(tactic| simp [if_does, ↓first_case, ↓first_any, ↓first_name, ↓on_value, ↓on_given, ↓on_raised, ↓there, ↓chooses, ↓does, ↓doesAll, State.read, State.write, hold_done, hold_next, refuses_none, refuses_never, refuses_only, operates_alike, optional_int, optional_object, ↓calls_stay, ↓meets_stay, ↓on_ending, ↓on_ending_given, String.reduceBEq, Bool.or_false, Bool.false_eq_true, ↓reduceIte, held_case, held_name, held_any, all_held, none_held, replaced, last, called_value, called_given, called_raised, look_here, look_past, -List.append_assoc, $more,*])

/-- `write_objects` for conditions: a proof by computation alone would not be taken for one. -/
theorem objects_still {state : State} {key : String} {value : Value} : (state.write key value).objects = state.objects := by cases state; rfl
/-- The same for a round of a loop, its variables known by what is read of them. -/
syntax "turning" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| turning [$more,*]) => `(tactic| simp [if_does, ↓first_case, ↓first_any, ↓first_name, ↓on_value, ↓on_given, ↓on_raised, ↓on_rounds, ↓on_rounds_given, ↓on_rounds_raised, ↓on_round, ↓on_round_given, ↓there, ↓chooses, ↓does, ↓doesAll, read_write, objects_still, write_globals, write_output, hold_done, hold_next, refuses_none, refuses_never, refuses_only, operates_alike, optional_int, optional_object, ↓calls_stay, ↓meets_stay, ↓on_ending, ↓on_ending_given, String.reduceBEq, Bool.or_false, Bool.false_eq_true, ↓reduceIte, held_case, held_name, held_any, all_held, none_held, last, called_value, called_given, called_raised, -List.append_assoc, $more,*])

syntax "list_words " ident str : command
open Lean in
macro_rules
  | `(list_words $name $item) => do
    let of := item.getString
    let count := Syntax.mkStrLit s!"# (list<{of}>) -> int"
    let taken := Syntax.mkStrLit s!"# (list<{of}>, int) -> {of}"
    let add := Syntax.mkStrLit s!"add (list<{of}>, {of}) -> ø"
    let named (part : String) := Lean.mkIdentFrom name (name.getId.appendAfter part)
    `(theorem $(named "_count") {address : Nat} {items : List Value} (state : State) (there : state.objects[address]? = some (.list items)) (post : Post) :
          Calls exported (key% $count) [.object address] state post ↔ post (.value (.int items.length)) state := by
        refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
        straight [count_operates there]
      theorem $(named "_item") {address : Nat} {items : List Value} (at_ : Int) (state : State) (there : state.objects[address]? = some (.list items)) :
          Calls exported (key% $taken) [.object address, .int at_] state (Right fun value after => after = state ∧ Item items at_ value) := by
        have counts := fun locals post => $(named "_count") (State.mk locals state.globals state.objects state.world) there post
        refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
        straight [↓(below _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls, ↓counts, item_operates there]
        refine ⟨fun low => item_right fun value inside is => ⟨rfl, List.mem_of_getElem? is, fun high => by omega⟩, fun high => item_right fun value inside is => ⟨rfl, List.mem_of_getElem? is, fun _ => ?_⟩⟩
        rwa [show (at_ - 1).toNat = at_.toNat - 1 by omega]
      theorem $(named "_add") {address : Nat} {items : List Value} (value : Value) (state : State) (there : state.objects[address]? = some (.list items)) :
          Calls exported (key% $add) [.object address, value] state (Right fun _ after => after = state.listed address (items ++ [value])) := by
        refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
        straight [add_operates there, State.listed, Right])
syntax "list_set " ident str : command
open Lean in
macro_rules
  | `(list_set $name $item) => do
    let of := item.getString
    let count := Syntax.mkStrLit s!"# (list<{of}>) -> int"
    let set := Syntax.mkStrLit s!"set ({of}, list<{of}>, int) -> ø"
    let named (part : String) := Lean.mkIdentFrom name (name.getId.appendAfter part)
    `(theorem $(named "_set") {address : Nat} {items : List Value} (value : Value) (at_ : Int) (state : State) (there : state.objects[address]? = some (.list items)) :
          Calls exported (key% $set) [value, .object address, .int at_] state (Right fun result after => ∃ place, (0 < at_ → place = (at_ - 1).toNat) ∧ after = state.listed address (items.set place value)) := by
        have counts := fun locals post => $(named "_count") (State.mk locals state.globals state.objects state.world) there post
        refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
        straight [↓(below _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls, ↓counts, set_operates there]
        constructor <;> (intro; split <;> simp [noItem, called, Right, State.listed]) <;> exact ⟨_, by omega, rfl⟩)
list_words int_list "int"
list_words bool_list "bool"
list_words term_list "Term"
list_words places_list "list<int>"
list_words kept_list "list<Kept>"
list_words pair_list "Kept"
list_words binder_list "Hypothesis"
list_words checked_list "Checked"
list_set int_list "int"
list_set bool_list "bool"
list_set term_list "Term"
list_set places_list "list<int>"
list_set kept_list "list<Kept>"
/-- The last item taken off a list. -/
theorem int_list_pop {address : Nat} {items : List Value} (state : State) (there : state.objects[address]? = some (.list items)) :
    Calls exported (key% "pop (list<int>) -> int") [.object address] state (Right fun _ after => after = state.listed address items.dropLast) := by
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  straight [pop_operates there]
  cases items.getLast? <;> simp [noneLeft, called, Right, State.listed]

/-! ### Words -/
/-- A number: an int, or a machine's word past the ints it holds in one, with which only words are asked. -/
def Whole (value : Value) : Prop := ∃ n, value = .int n ∨ value = .bare n
theorem Whole.int (n : Int) : Whole (.int n) := ⟨n, .inl rfl⟩
/-- An operation on words gives a word or nothing is said of it. -/
def Words (outcome : Outcome) : Prop := (∃ value, outcome = .value value ∧ Whole value) ∨ ∃ why, outcome = .stuck why
theorem worded_words (name : String) (values : List Value) : Words (worded name values) := by
  unfold worded; split
  · split
    · refine .inl ⟨_, rfl, ?_⟩
      unfold ofWord; split
      · exact ⟨_, .inl rfl⟩
      · exact ⟨_, .inr rfl⟩
    · exact .inr ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩
theorem Whole.reinterpreted {value : Value} (is : Whole value) (state : State) : state.operate "int.reinterpret_i64" [value] = (state, .value value) := by obtain ⟨n, rfl | rfl⟩ := is <;> rfl
syntax "word_whole " ident str str : command
macro_rules
  | `(word_whole $name $key $row) => `(
    theorem $name (a b : Value) (state : State) : Calls exported (key% $key) [a, b] state (Right fun value after => after = state ∧ Whole value) := by
      refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
      straight []
      have there : exported.operate = State.operate := rfl
      have does_ : ∀ state : State, state.operate $row [a, b] = (state, worded $row [a, b]) := fun state => rfl
      simp only [there, does_]
      rcases worded_words $row [a, b] with ⟨value, is, whole⟩ | ⟨why, is⟩ <;> rw [is]
      · simp [on_value, whole.reinterpreted, called, Right, whole]
      · simp [Post.onValue, called, Right])
word_whole product_whole "word_product (int, int) -> int" "i64.mul"
word_whole and_whole "word_and (int, int) -> int" "i64.and"
word_whole xor_whole "word_xor (int, int) -> int" "i64.xor"
word_whole shift_whole "word_unsigned_shifted (int, int) -> int" "i64.shr_u"
/-- An operation on ints given a word that is none: nothing is said of the run, so any claim of its value holds. -/
theorem below_bare {n : Int} {b : Value} {gives : Value → State → Prop} (state : State) : Calls exported (key% "< (int, int) -> bool") [.bare n, b] state (Right gives) := by
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  body_does [of_word, worded, called, Right, wordRows]
theorem added_bare {n : Int} {b : Value} {gives : Value → State → Prop} (state : State) : Calls exported (key% "+ (int, int) -> int") [.bare n, b] state (Right gives) := by
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  body_does [of_word, worded, called, Right, wordRows]
theorem position_whole {at_ : Value} (whole : Whole at_) (state : State) : Calls exported (key% "position_of_index (int) -> int") [at_] state (Right fun value after => after = state ∧ ∃ n, value = .int n) := by
  refine Calls.plainly (function := _) (by rfl) (by rfl) ?_
  obtain ⟨n, rfl | rfl⟩ := whole
  · straight [↓(below _ _).calls, ↓(added _ _).calls]
  · straight []
    onward below_bare (gives := fun _ _ => False) _
    exact fun _ _ no => no.elim
theorem next_whole {at_ : Value} (whole : Whole at_) (state : State) : Calls exported (key% "+ (int, int) -> int") [at_, .int 1] state (Right fun value after => after = state ∧ ∃ n, value = .int n) := by
  obtain ⟨n, rfl | rfl⟩ := whole
  · rw [(added _ _).calls]; exact ⟨rfl, _, rfl⟩
  · exact added_bare _
theorem folded_whole {n : Value} (whole : Whole n) (count : Int) (state : State) : Calls exported (key% "high_folded (int, int) -> int") [n, .int count] state (Right fun value after => after = state ∧ Whole value) := by
  refine Calls.plainly (function := _) (by rfl) (by rfl) ?_
  straight []
  onward shift_whole _ _ _
  rintro shift _ ⟨rfl, _⟩
  straight []
  exact (xor_whole _ _ _).ends_so fun _ _ ⟨is, whole⟩ => ⟨by rw [is], whole⟩
theorem slot_whole (n size : Int) (state : State) : Calls exported (key% "slot_of (int, int) -> int") [.int n, .int size] state (Right fun value after => after = state ∧ Whole value) := by
  have spread : Gives exported (key% "SLOT_SPREAD () -> int") [] (.int 2654435769) := by word_does []
  have fold : Gives exported (key% "SLOT_FOLD () -> int") [] (.int 16) := by word_does []
  refine Calls.plainly (function := _) (by rfl) (by rfl) ?_
  straight [↓spread.calls]
  onward product_whole _ _ _
  rintro product _ ⟨rfl, whole⟩
  straight [↓fold.calls]
  onward folded_whole whole _ _
  rintro folded _ ⟨rfl, whole⟩
  straight [↓(subtracted _ _).calls]
  exact (and_whole _ _ _).ends_so fun _ _ ⟨is, whole⟩ => ⟨by rw [is], whole⟩
end Language.Kernel
