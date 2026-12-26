/- The kernel's terms as trees, what the values are that hold them, and the functions that make a term. -/
import framed
import named
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000

/-! ### Terms -/

/-- A term of the calculus. A binder's and a constant's name help show it and are no part of it; a projection's structure is its declaration's id,
    for the kernel reads its levels off the value's type. -/
inductive Term where
  | bound (index : Nat)
  | free (id : Int)
  | sort (level : Level)
  | constant (id : Int) (levels : List Level)
  | apply (function argument : Term)
  | lambda (domain body : Term)
  | pi (domain body : Term)
  | letIn (type value body : Term)
  | numeral (value : Int)
  | large (limbs : List Int)
  | quoted (value : String)
  | projection (owner : Int) (field : Int) (of : Term)
deriving DecidableEq, Repr

def Level.isOpen : Level → Bool
  | .zero => false
  | .successor of => of.isOpen
  | .max left right | .imax left right => left.isOpen || right.isOpen
  | .parameter _ => true
/-- How many binders around it a term's loose variables reach. -/
def Term.loose : Term → Nat
  | .bound index => index + 1
  | .apply function argument => max function.loose argument.loose
  | .lambda domain body | .pi domain body => max domain.loose (body.loose - 1)
  | .letIn type value body => max (max type.loose value.loose) (body.loose - 1)
  | .projection _ _ of => of.loose
  | _ => 0
def Term.holdsFree : Term → Bool
  | .free _ => true
  | .apply a b | .lambda a b | .pi a b => a.holdsFree || b.holdsFree
  | .letIn a b c => a.holdsFree || b.holdsFree || c.holdsFree
  | .projection _ _ of => of.holdsFree
  | _ => false
def Term.holdsParameter : Term → Bool
  | .sort level => level.isOpen
  | .constant _ levels => levels.any Level.isOpen
  | .apply a b | .lambda a b | .pi a b => a.holdsParameter || b.holdsParameter
  | .letIn a b c => a.holdsParameter || b.holdsParameter || c.holdsParameter
  | .projection _ _ of => of.holdsParameter
  | _ => false

/-- The object of wax's class Term with this shape that keeps what is true of the term. -/
def Term.object (term : Term) (shape : Value) (hash : Int) : Object :=
  .record "Term" [("shape", shape), ("hash", .int hash), ("loose", .int term.loose), ("holds_free", .truth term.holdsFree), ("holds_parameter", .truth term.holdsParameter)]

/-- Among these objects the value of wax is a constant of this id, at some levels. -/
def Named (objects : List Object) (id : Int) (value : Value) : Prop := ∃ address name list hash, ∃ levels : List Level, value = .object address ∧
  objects[address]? = some (.record "Term" [("shape", .case (case% "Constant") [.text name, .object list, .int id]), ("hash", .int hash), ("loose", .int 0), ("holds_free", .truth false), ("holds_parameter", .truth (levels.any Level.isOpen))]) ∧
  objects[list]? = some (.list (levels.map Level.held))
/-- Among these objects the value of wax is this term. -/
def Held (objects : List Object) (term : Term) (value : Value) : Prop :=
  ∃ address shape hash, value = .object address ∧ objects[address]? = some (term.object shape hash) ∧ match term with
    | .bound index => shape = .case (case% "Bound") [.int index]
    | .free id => shape = .case (case% "Free") [.int id]
    | .sort level => shape = .case (case% "Sort") [level.held]
    | .constant id levels => ∃ name list, shape = .case (case% "Constant") [.text name, .object list, .int id] ∧ objects[list]? = some (.list (levels.map Level.held))
    | .apply function argument => ∃ x y, shape = .case (case% "Apply") [x, y] ∧ Held objects function x ∧ Held objects argument y
    | .lambda domain body => ∃ binder x y, shape = .case (case% "Lambda") [.text binder, x, y] ∧ Held objects domain x ∧ Held objects body y
    | .pi domain body => ∃ binder x y, shape = .case (case% "Pi") [.text binder, x, y] ∧ Held objects domain x ∧ Held objects body y
    | .letIn type value body => ∃ binder x y z, shape = .case (case% "LetIn") [.text binder, x, y, z] ∧ Held objects type x ∧ Held objects value y ∧ Held objects body z
    | .numeral value => shape = .case (case% "Numeral") [.int value]
    | .large limbs => ∃ number list, shape = .case (case% "Large") [.object number] ∧ objects[number]? = some (.record "Magnitude" [("limbs", .object list)]) ∧ objects[list]? = some (.list (limbs.map .int))
    | .quoted value => shape = .case (case% "Quoted") [.text value]
    | .projection owner field of => ∃ x y, shape = .case (case% "Projection") [x, .int field, y] ∧ Named objects owner x ∧ Held objects of y

/-- What a shape says of the term: its kind and its parts. -/
def Shaped (objects : List Object) (term : Term) (shape : Value) : Prop := match term with
  | .bound index => shape = .case (case% "Bound") [.int index]
  | .free id => shape = .case (case% "Free") [.int id]
  | .sort level => shape = .case (case% "Sort") [level.held]
  | .constant id levels => ∃ name list, shape = .case (case% "Constant") [.text name, .object list, .int id] ∧ objects[list]? = some (.list (levels.map Level.held))
  | .apply function argument => ∃ x y, shape = .case (case% "Apply") [x, y] ∧ Held objects function x ∧ Held objects argument y
  | .lambda domain body => ∃ binder x y, shape = .case (case% "Lambda") [.text binder, x, y] ∧ Held objects domain x ∧ Held objects body y
  | .pi domain body => ∃ binder x y, shape = .case (case% "Pi") [.text binder, x, y] ∧ Held objects domain x ∧ Held objects body y
  | .letIn type value body => ∃ binder x y z, shape = .case (case% "LetIn") [.text binder, x, y, z] ∧ Held objects type x ∧ Held objects value y ∧ Held objects body z
  | .numeral value => shape = .case (case% "Numeral") [.int value]
  | .large limbs => ∃ number list, shape = .case (case% "Large") [.object number] ∧ objects[number]? = some (.record "Magnitude" [("limbs", .object list)]) ∧ objects[list]? = some (.list (limbs.map .int))
  | .quoted value => shape = .case (case% "Quoted") [.text value]
  | .projection owner field of => ∃ x y, shape = .case (case% "Projection") [x, .int field, y] ∧ Named objects owner x ∧ Held objects of y
theorem Held.is {objects : List Object} {term : Term} {value : Value} : Held objects term value ↔
    ∃ address shape hash, value = .object address ∧ objects[address]? = some (term.object shape hash) ∧ Shaped objects term shape := by
  cases term <;> exact .rfl

theorem Named.is {objects : List Object} {id : Int} {value : Value} : Named objects id value ↔ ∃ levels, Held objects (.constant id levels) value :=
  ⟨fun ⟨a, name, list, hash, levels, is, there, listed⟩ => ⟨levels, a, _, hash, is, there, name, list, rfl, listed⟩, fun ⟨levels, a, _, hash, is, there, name, list, shape, listed⟩ => ⟨a, name, list, hash, levels, is, shape ▸ there, listed⟩⟩

theorem kept {objects : List Object} (more : List Object) {address : Nat} {object : Object} (there : objects[address]? = some object) : (objects ++ more)[address]? = some object := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1]; exact there
theorem Named.seen {objects others : List Object} {id : Int} {value : Value} (sees : Sees objects others) (h : Named objects id value) : Named others id value := by
  obtain ⟨a, name, list, hash, levels, rfl, there, listed⟩ := h; exact ⟨a, name, list, hash, levels, rfl, sees there (by nofun), sees listed (by nofun)⟩
/-- What a term is it is among all objects that have the same where these show one. -/
theorem Held.seen {objects others : List Object} {term : Term} {value : Value} (sees : Sees objects others) (h : Held objects term value) : Held others term value := by
  induction term generalizing value with
  | bound | free | sort | numeral | quoted => obtain ⟨a, s, n, rfl, there, h⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun), h⟩
  | constant => obtain ⟨a, s, n, rfl, there, name, list, h, items⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun), name, list, h, sees items (by nofun)⟩
  | large => obtain ⟨a, s, n, rfl, there, number, list, h, limbs, items⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun), number, list, h, sees limbs (by nofun), sees items (by nofun)⟩
  | projection _ _ _ ih => obtain ⟨a, s, n, rfl, there, x, y, h, hx, hy⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun), x, y, h, hx.seen sees, ih hy⟩
  | apply _ _ ih jh => obtain ⟨a, s, n, rfl, there, x, y, h, hx, hy⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun), x, y, h, ih hx, jh hy⟩
  | lambda _ _ ih jh | pi _ _ ih jh => obtain ⟨a, s, n, rfl, there, b, x, y, h, hx, hy⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun), b, x, y, h, ih hx, jh hy⟩
  | letIn _ _ _ ih jh kh => obtain ⟨a, s, n, rfl, there, b, x, y, z, h, hx, hy, hz⟩ := Held.is.mp h; exact Held.is.mpr ⟨a, s, n, rfl, sees there (by nofun), b, x, y, z, h, ih hx, jh hy, kh hz⟩
theorem Shaped.seen {objects others : List Object} {term : Term} {shape : Value} (sees : Sees objects others) (h : Shaped objects term shape) : Shaped others term shape := by
  cases term with
  | bound | free | sort | numeral | quoted => exact h
  | constant => obtain ⟨name, list, h, items⟩ := h; exact ⟨name, list, h, sees items (by nofun)⟩
  | large => obtain ⟨number, list, h, limbs, items⟩ := h; exact ⟨number, list, h, sees limbs (by nofun), sees items (by nofun)⟩
  | apply | projection => obtain ⟨x, y, h, hx, hy⟩ := h; exact ⟨x, y, h, hx.seen sees, hy.seen sees⟩
  | lambda | pi => obtain ⟨b, x, y, h, hx, hy⟩ := h; exact ⟨b, x, y, h, hx.seen sees, hy.seen sees⟩
  | letIn => obtain ⟨b, x, y, z, h, hx, hy, hz⟩ := h; exact ⟨b, x, y, z, h, hx.seen sees, hy.seen sees, hz.seen sees⟩
/-- What a term is stays so when objects are added. -/
theorem Held.later {objects : List Object} {term : Term} {value : Value} (more : List Object) (h : Held objects term value) : Held (objects ++ more) term value := h.seen (Sees.more more)
theorem Named.later {objects : List Object} {id : Int} {value : Value} (more : List Object) (h : Named objects id value) : Named (objects ++ more) id value := h.seen (Sees.more more)
theorem Shaped.later {objects : List Object} {term : Term} {shape : Value} (more : List Object) (h : Shaped objects term shape) : Shaped (objects ++ more) term shape := h.seen (Sees.more more)

/-! ### Words on ints -/
theorem _root_.Language.Forms.Calls.then {program : Program} {key : String} {values : List Value} {state : State} {post post' : Post} {held : List (String × Value)}
    (h : Calls program key values state post held) (goes : ∀ outcome after, post outcome after → post' outcome after) : Calls program key values state post' held := by
  refine h.imp id fun ⟨function, after, outcome, known, fits, ends, ended, holds⟩ => ?_
  exact ⟨function, after, outcome, known, fits, ends, ended, goes _ _ holds⟩

/-- A short word of the program that changes nothing, computed from its body. -/
macro "word_does" " [" more:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (intro state; refine Calls.of_does (function := _) (by rfl) (by rfl) ?_; body_does [$more,*]))

theorem added (a b : Int) : Gives exported (key% "+ (int, int) -> int") [.int a, .int b] (.int (a + b)) := by word_does []
theorem subtracted (a b : Int) : Gives exported (key% "- (int, int) -> int") [.int a, .int b] (.int (a - b)) := by word_does []
theorem multiplied (a b : Int) : Gives exported (key% "* (int, int) -> int") [.int a, .int b] (.int (a * b)) := by word_does []
theorem anded (a b : Int) : Gives exported (key% "& (int, int) -> int") [.int a, .int b] (.int (bitsAnd a b)) := by word_does []
theorem xored (a b : Int) : Gives exported (key% "xor (int, int) -> int") [.int a, .int b] (.int (bitsXor a b)) := by word_does []
theorem same_ints (a b : Int) : Gives exported (key% "== (int, int) -> bool") [.int a, .int b] (.truth (a = b)) := by word_does []
theorem below (a b : Int) : Gives exported (key% "< (int, int) -> bool") [.int a, .int b] (.truth (a < b)) := by word_does []
theorem above (a b : Int) : Gives exported (key% "> (int, int) -> bool") [.int a, .int b] (.truth (a > b)) := by word_does []
theorem at_most (a b : Int) : Gives exported (key% "<= (int, int) -> bool") [.int a, .int b] (.truth (a ≤ b)) := by word_does []
theorem inverted (a : Bool) : Gives exported (key% "not (bool) -> bool") [.truth a] (.truth !a) := by word_does []
theorem larger (a b : Int) : Gives exported (key% "max (int, int) -> int") [.int a, .int b] (.int (max a b)) := by
  word_does [↓(above _ _).calls]
  constructor <;> intro h <;> omega
def hashMask : Int := 1073741823
theorem hash_mask : Gives exported (key% "HASH_MASK () -> int") [] (.int hashMask) := by
  have bits : Gives exported (key% "HASH_BITS () -> int") [] (.int 30) := by word_does []
  have shifted : Gives exported (key% "<< (int, int) -> int") [.int 1, .int 30] (.int 1073741824) := by word_does [Language.Forms.shifted]
  word_does [↓bits.calls, ↓shifted.calls, ↓(subtracted _ _).calls, hashMask]
theorem hash_factor : Gives exported (key% "HASH_FACTOR () -> int" ∈ "mixed (int, int) -> int") [] (.int 16777619) := by word_does []
def mixed (hash more : Int) : Int := bitsAnd (bitsAnd (bitsXor hash more) hashMask * 16777619) hashMask
theorem mixes (a b : Int) : Gives exported (key% "mixed (int, int) -> int") [.int a, .int b] (.int (mixed a b)) := by
  word_does [↓(xored _ _).calls, ↓(anded _ _).calls, ↓(multiplied _ _).calls, ↓hash_mask.calls, ↓hash_factor.calls, mixed]

/-! ### The makers of terms -/

/-- An ending with a value that holds among the objects, new ones beside the old, and nothing else changed. -/
def New (state : State) (holds : List Object → Value → Prop) : Post := fun outcome after =>
  ∃ value more, outcome = .value value ∧ after = { state with objects := state.objects ++ more } ∧ holds after.objects value
abbrev Makes (key : String) (values : List Value) (state : State) (term : Term) : Prop := Calls exported key values state (New state (Held · term))
theorem New.same {state : State} {holds : List Object → Value → Prop} {value : Value} (h : holds state.objects value) : New state holds (.value value) state := ⟨value, [], rfl, by simp, by simpa using h⟩

/-- A call that gives something new asks for no hidden object: beside whatever stands in their places it gives the same. -/
theorem _root_.Language.Forms.Calls.among {program : Program} {key : String} {values : List Value} {state : State} {holds : List Object → Value → Prop} {places : Nat → Bool} {held : List (String × Value)}
    (h : Calls program key values (state.hiding places) (New (state.hiding places) holds) held) (seen : ∀ {objects others value}, Sees objects others → holds objects value → holds others value)
    (old : ∀ address, places address = true → address < state.objects.length) (room : program.room = .endless := by rfl) (whole : program.reach = none := by rfl) :
    Calls program key values state (New state fun objects => holds (hide places objects)) held := by
  have beside := h.beside (under := fun address => state.objects[address]?.getD .hidden) (by rintro _ _ ⟨_, _, rfl, _⟩; trivial) room whole
  rw [State.hiding_filled] at beside
  refine beside.then ?_
  rintro _ _ ⟨inner, rfl, value, more, rfl, rfl, is⟩
  have back := congrArg State.objects (State.hiding_filled places state)
  have all : (State.filled (fun address => state.objects[address]?.getD .hidden) { state.hiding places with objects := (state.hiding places).objects ++ more }).objects =
      state.objects ++ more.mapIdx fun place object => object.or (state.objects[place + state.objects.length]?.getD .hidden) := by
    simp only [State.filled] at back ⊢
    rw [List.mapIdx_append, back]
    simp [State.hiding, hide]
  refine ⟨value, _, rfl, congrArg (fun objects => { state with objects }) all, seen (fun {address object} there shown => ?_) is⟩
  rw [all]
  dsimp only at there
  simp only [hide, List.getElem?_mapIdx]
  by_cases low : address < state.objects.length
  · rw [List.getElem?_append_left (by simpa [State.hiding, hide] using low)] at there
    rw [List.getElem?_append_left low]
    simpa only [State.hiding, hide, List.getElem?_mapIdx] using there
  · have high : state.objects.length ≤ address := Nat.le_of_not_lt low
    rw [List.getElem?_append_right (by simpa [State.hiding, hide] using high)] at there
    rw [List.getElem?_append_right high]
    simp only [State.hiding, hide, List.length_mapIdx] at there
    have : ¬ places address = true := fun is => low (old _ is)
    simp only [List.getElem?_mapIdx, there, Option.map_some, this]
    cases object <;> first | rfl | exact absurd rfl shown

/-- Goes on after a call that gives something new. -/
theorem _root_.Language.Forms.Calls.new {key : String} {values : List Value} {state : State} {holds : List Object → Value → Prop} {post : Post} {program : Program} {held : List (String × Value)} (h : Calls program key values state (New state holds) held)
    (goes : ∀ value more, holds (state.objects ++ more) value → post (.value value) { state with objects := state.objects ++ more }) : Calls program key values state post held := by
  refine h.then ?_
  rintro _ _ ⟨value, more, rfl, rfl, is⟩
  exact goes value more is

/-- The maker every other maker ends with: the new object is the term its shape says, where its three facts are the term's. -/
theorem made (term : Term) {shape : Value} {hash loose : Int} {free parameter : Bool} {state : State}
    (reach : loose = term.loose) (free_is : free = term.holdsFree) (open_is : parameter = term.holdsParameter) (shaped : Shaped state.objects term shape) :
    Makes (key% "Term (Shape, int, int, bool, bool) -> Term") [shape, .int hash, .int loose, .truth free, .truth parameter] state term := by
  subst reach free_is open_is
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  body_does
  exact ⟨_, _, rfl, rfl, Held.is.mpr ⟨_, _, _, rfl, by simp [Term.object]; rfl, shaped.later _⟩⟩
/-- Each way through the choices a body makes. -/
macro "each_way" : tactic => `(tactic| repeat' (first | apply And.intro | intro _))
/-- Ends a maker by the call it ends with. -/
macro "makes " made:term : tactic => `(tactic| (refine Calls.new $made ?_; intro value more is; body_does; exact ⟨_, _, rfl, rfl, is⟩))

/-- What the kernel reads of a term. -/
theorem Held.parts {objects : List Object} {term : Term} {value : Value} (h : Held objects term value) : ∃ hash, ∀ state : State, state.objects = objects →
    state.part "hash" value = some (.int hash) ∧ state.part "loose" value = some (.int term.loose) ∧ state.part "holds_free" value = some (.truth term.holdsFree) ∧
      state.part "holds_parameter" value = some (.truth term.holdsParameter) := by
  obtain ⟨_, _, hash, rfl, there, _⟩ := Held.is.mp h
  refine ⟨hash, fun state same => ?_⟩
  subst same
  simp [State.part, there, Term.object, Object.fields, List.lookup]

theorem bound_made (index : Nat) (state : State) : Makes (key% "bound (int) -> Term") [.int index] state (.bound index) := by
  have tag : Gives exported (key% "BOUND_HASH () -> int") [] (.int 11) := by word_does []
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  body_does [↓tag.calls, ↓(mixes _ _).calls, ↓(added _ _).calls]
  makes made (.bound index) rfl rfl rfl rfl

theorem apply_made {function argument : Term} {x y : Value} (state : State) (hx : Held state.objects function x) (hy : Held state.objects argument y) :
    Makes (key% "apply (Term, Term) -> Term") [x, y] state (.apply function argument) := by
  have tag : Gives exported (key% "APPLY_HASH () -> int") [] (.int 15) := by word_does []
  obtain ⟨_, hx'⟩ := hx.parts
  obtain ⟨_, hy'⟩ := hy.parts
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  body_does [↓tag.calls, ↓(mixes _ _).calls, ↓(larger _ _).calls, hx', hy']
  refine ⟨fun a => ⟨fun b => ?_, fun b => ?_⟩, fun a => ⟨fun b => ?_, fun b => ?_⟩⟩ <;>
    makes made (.apply function argument) (by simp [Term.loose]; omega) (by simp [Term.holdsFree, a]) (by simp [Term.holdsParameter, b]) ⟨_, _, rfl, hx, hy⟩

theorem outside_is {objects : List Object} {body : Term} {y : Value} (h : Held objects body y) (state : State) (same : state.objects = objects) (post : Post) :
    Calls exported (key% "outside (Term) -> int") [y] state post ↔ post (.value (.int (body.loose - 1 : Nat))) state := by
  obtain ⟨_, h'⟩ := h.parts
  refine Calls.gives ?_ post
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  body_does [↓(subtracted _ _).calls, ↓(larger _ _).calls, h', same]
  exact ⟨by omega, by subst same; rfl⟩

/-- A function's or a function type's term, of its shape. -/
theorem binder_made {domain body : Term} (term : Term) {shape x y : Value} {tag : Int} {state : State} (hx : Held state.objects domain x) (hy : Held state.objects body y)
    (reach : term.loose = max domain.loose (body.loose - 1)) (free_is : term.holdsFree = (domain.holdsFree || body.holdsFree))
    (open_is : term.holdsParameter = (domain.holdsParameter || body.holdsParameter)) (shaped : Shaped state.objects term shape) :
    Makes (key% "binder_made (Shape, int, Term, Term) -> Term") [shape, .int tag, x, y] state term := by
  obtain ⟨_, hx'⟩ := hx.parts
  obtain ⟨_, hy'⟩ := hy.parts
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  body_does [↓(mixes _ _).calls, ↓(larger _ _).calls, ↓outside_is hy, hx', hy']
  refine ⟨fun a => ⟨fun b => ?_, fun b => ?_⟩, fun a => ⟨fun b => ?_, fun b => ?_⟩⟩ <;>
    makes made term (by rw [reach]; omega) (by simp [free_is, a]) (by simp [open_is, b]) shaped

theorem lambda_made {domain body : Term} {x y : Value} (binder : String) (state : State) (hx : Held state.objects domain x) (hy : Held state.objects body y) :
    Makes (key% "lambda (text, Term, Term) -> Term") [.text binder, x, y] state (.lambda domain body) := by
  have tag : Gives exported (key% "LAMBDA_HASH () -> int") [] (.int 16) := by word_does []
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  body_does [↓tag.calls]
  makes binder_made (.lambda domain body) hx hy rfl rfl rfl ⟨_, _, _, rfl, hx, hy⟩
theorem pi_made {domain body : Term} {x y : Value} (binder : String) (state : State) (hx : Held state.objects domain x) (hy : Held state.objects body y) :
    Makes (key% "pi (text, Term, Term) -> Term") [.text binder, x, y] state (.pi domain body) := by
  have tag : Gives exported (key% "PI_HASH () -> int") [] (.int 17) := by word_does []
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  body_does [↓tag.calls]
  makes binder_made (.pi domain body) hx hy rfl rfl rfl ⟨_, _, _, rfl, hx, hy⟩
theorem projection_made {owner : Int} {of : Term} {x y : Value} (field : Int) (state : State) (hx : Named state.objects owner x) (hy : Held state.objects of y) :
    Makes (key% "projection (Term, int, Term) -> Term") [x, .int field, y] state (.projection owner field of) := by
  have tag : Gives exported (key% "PROJECTION_HASH () -> int") [] (.int 20) := by word_does []
  obtain ⟨_, hy'⟩ := hy.parts
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  body_does [↓tag.calls, ↓(mixes _ _).calls, hy']
  makes made (.projection owner field of) rfl rfl rfl ⟨_, _, rfl, hx, hy⟩
theorem let_in_made {type value body : Term} {x y z : Value} (binder : String) (state : State) (hx : Held state.objects type x) (hy : Held state.objects value y) (hz : Held state.objects body z) :
    Makes (key% "let_in (text, Term, Term, Term) -> Term") [.text binder, x, y, z] state (.letIn type value body) := by
  have tag : Gives exported (key% "LET_HASH () -> int") [] (.int 18) := by word_does []
  obtain ⟨_, hx'⟩ := hx.parts
  obtain ⟨_, hy'⟩ := hy.parts
  obtain ⟨_, hz'⟩ := hz.parts
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  body_does [↓tag.calls, ↓(mixes _ _).calls, ↓(larger _ _).calls, ↓outside_is hz, hx', hy', hz']
  each_way <;>
    makes made (.letIn type value body) (by simp only [Term.loose]; omega) (by simp_all [Term.holdsFree]) (by simp_all [Term.holdsParameter]) ⟨_, _, _, _, rfl, hx, hy, hz⟩

/-! ### Values put for a binder's variables -/

/-- A list of wax that holds these terms. -/
def AllHeld (objects : List Object) (terms : List Term) (value : Value) : Prop := ∃ address items, value = .object address ∧ objects[address]? = some (.list items) ∧
  items.length = terms.length ∧ ∀ (place : Nat) (term : Term), terms[place]? = some term → ∃ item, items[place]? = some item ∧ Held objects term item
theorem AllHeld.seen {objects others : List Object} {terms : List Term} {value : Value} (sees : Sees objects others) (h : AllHeld objects terms value) : AllHeld others terms value := by
  obtain ⟨address, items, rfl, there, long, each⟩ := h
  exact ⟨address, items, rfl, sees there (by nofun), long, fun place term is => let ⟨item, at_, holds⟩ := each place term is; ⟨item, at_, holds.seen sees⟩⟩
theorem AllHeld.later {objects : List Object} {terms : List Term} {value : Value} (more : List Object) (h : AllHeld objects terms value) : AllHeld (objects ++ more) terms value := h.seen (Sees.more more)
theorem count_is {objects : List Object} {terms : List Term} {list : Value} (h : AllHeld objects terms list) (state : State) (same : state.objects = objects) (post : Post) :
    Calls exported (key% "# (list<Term>) -> int") [list] state post ↔ post (.value (.int terms.length)) state := by
  obtain ⟨address, items, rfl, there, long, _⟩ := h
  refine Calls.gives ?_ post
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  subst same
  body_does [State.items, there, long]
/-- `terms#place`, a place counted from 1. -/
theorem item_is {terms : List Term} {list : Value} {state : State} (h : AllHeld state.objects terms list) (place : Nat) (term : Term) (is : terms[place]? = some term) :
    Makes (key% "# (list<Term>, int) -> Term") [list, .int (place + 1)] state term := by
  have count := count_is h
  obtain ⟨address, items, rfl, there, long, each⟩ := h
  obtain ⟨item, at_, holds⟩ := each place term is
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  have : ¬ (place : Int) + 1 < 0 := by omega
  have : ¬ (place : Int) < 0 := by omega
  body_does [↓(below _ _).calls, ↓(subtracted _ _).calls, State.items, there, at_, ‹¬ (place : Int) + 1 < 0›, ‹¬ (place : Int) < 0›]
  exact ⟨item, [], by simp, by simp, by simpa using holds⟩

/-- The term with these values put for the variables of the binders just outside it, the outermost binder's value first; `depth` binders lie between. -/
def Term.placed (values : List Term) (depth : Nat) : Term → Term
  | .bound index => if index < depth then .bound index else if index - depth < values.length then values[values.length - 1 - (index - depth)]?.getD (.bound index) else .bound (index - values.length)
  | .apply function argument => .apply (function.placed values depth) (argument.placed values depth)
  | .lambda domain body => .lambda (domain.placed values depth) (body.placed values (depth + 1))
  | .pi domain body => .pi (domain.placed values depth) (body.placed values (depth + 1))
  | .letIn type value body => .letIn (type.placed values depth) (value.placed values depth) (body.placed values (depth + 1))
  | .projection owner field of => .projection owner field (of.placed values depth)
  | term => term
theorem Term.placed_none {values : List Term} : ∀ {term : Term} {depth : Nat}, term.loose ≤ depth → term.placed values depth = term := by
  intro term
  induction term with
  | bound index => intro depth h; simp only [Term.loose] at h; simp only [Term.placed]; rw [ite_eq_left (by omega)]
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro depth h; simp only [Term.loose] at h; simp only [Term.placed]; rw [ih (by omega), jh (by omega)]
  | letIn _ _ _ ih jh kh => intro depth h; simp only [Term.loose] at h; simp only [Term.placed]; rw [ih (by omega), jh (by omega), kh (by omega)]
  | projection _ _ _ ih => intro depth h; simp only [Term.loose] at h; simp only [Term.placed]; rw [ih h]
  | _ => intros; rfl

end Language.Kernel
