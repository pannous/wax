/- What the typed functions call and are not typed by themselves: the makers of terms and the constants, each by what is proven of it. -/
import grounds_read
import turns
import hashes
import leveled
import equality_shape
import declaring
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

section
variable {signed : String → Signature → Prop} {kept_ : List (String × Ty)} {given_signed : signed given_key ⟨[], [.text, tTerm], .plain .truth⟩} {apart : ∀ key of, (key, of) ∈ kept_ → ∀ other ∈ ground_keys, other ≠ key}
local notation "G" => ground signed kept_ given_signed apart
variable {s : Setting} {beside : List (Nat × Object)} {globals : List (String × Value)} {objects : List Object} {values : List Value} {world : Host.World} {key : String}

/-- What holds of a call holds of each run of it. -/
theorem told {state after : State} {outcome : Outcome} {post : Post} (calls : Calls exported key values state post) (runs : Runs exported state key values after outcome) : post outcome after :=
  Calls.finished (functions := []) (refusing := []) (fun _ => calls.followed) runs
/-- A function does what its signature says where each of its calls that ends does. -/
theorem door {function : Function} {given : List Ty} {gives : Typing.Kind} (known_ : exported.function key = some function) (fits : function.parameters.length = given.length)
    (does_ : ∀ (s : Setting) beside globals objects world values after value, Fine G s beside globals objects → Typing.Each ((G).is s ((G).shown s beside objects)) given values →
      Runs exported ⟨[], globals, objects, world⟩ key values after (.value value) → Left G s beside objects after gives value) (depth : Nat) : Typing.Answers G exported depth function ⟨[], given, gives⟩ := by
  intro s beside held values globals objects world fine keeps each
  have none_ : held = [] := by
    cases held with
    | nil => rfl
    | cons one _ => obtain ⟨_, among, _⟩ := keeps one.1 one.2 (by simp [List.lookup]); cases among
  subst none_
  have long : function.parameters.length = values.length := fits.trans each.length
  rw [List.nil_append]
  generalize ran : run exported depth _ function.body = result
  obtain ⟨⟨locals, globals', objects', world'⟩, ending⟩ := result
  cases ending with
  | value value => exact does_ s beside globals objects world values ⟨[], globals', objects', world'⟩ value fine each ⟨nofun, depth, function, ⟨locals, globals', objects', world'⟩, _, known_, long, ran, rfl, rfl⟩
  | given value => exact does_ s beside globals objects world values ⟨[], globals', objects', world'⟩ value fine each ⟨nofun, depth, function, ⟨locals, globals', objects', world'⟩, _, known_, long, ran, rfl, rfl⟩
  | _ => trivial

/-- Nothing but new objects: what was good is so still. -/
theorem left_more {of : Ty} {value : Value} {after : State} (more : List Object) (fine : Fine G s beside globals objects) (shared : after.globals = globals) (grown : after.objects = objects ++ more)
    (is : (G).is s ((G).shown s beside (objects ++ more)) of value) : Left G s beside objects after (.plain of) value := by
  refine ⟨s, .same, ?_, ?_, ?_⟩
  · rw [grown]; exact (G).shown_more more
  · rw [shared, grown]; exact fine.later ((G).more more fine.good) .same ((G).shown_more more)
  · rw [grown]; exact is
theorem left_same {of : Ty} {value : Value} {after : State} (fine : Fine G s beside globals objects) (shared : after.globals = globals) (grown : after.objects = objects) (is : (G).is s ((G).shown s beside objects) of value) : Left G s beside objects after (.plain of) value :=
  left_more [] fine shared (by rw [grown, List.append_nil]) (by rw [List.append_nil]; exact is)
/-- What a maker gives that asks for no hidden object. -/
theorem maker {of : Ty} {value : Value} {after : State} {holds : List Object → Value → Prop} (fine : Fine G s beside globals objects)
    (makes : Calls exported key values ⟨[], globals, (G).shown s beside objects, world⟩ (New ⟨[], globals, (G).shown s beside objects, world⟩ holds)) (seen : ∀ {objects others value}, Sees objects others → holds objects value → holds others value)
    (runs : Runs exported ⟨[], globals, objects, world⟩ key values after (.value value)) (is : ∀ objects value, holds objects value → (G).is s objects of value) : Left G s beside objects after (.plain of) value := by
  have both := told (Calls.among (state := ⟨[], globals, objects, world⟩) (places := fun address => (G).own s address || beside.any (·.1 == address)) makes seen fun address own => (G).low fine.good own) runs
  obtain ⟨value', more, same, rfl, holds_⟩ := both
  cases same
  exact left_more more fine rfl rfl (is _ _ holds_)
/-- The same of a term. -/
theorem maker_term {term : Term} {value : Value} {after : State} (fine : Fine G s beside globals objects) (makes : Makes key values ⟨[], globals, (G).shown s beside objects, world⟩ term)
    (runs : Runs exported ⟨[], globals, objects, world⟩ key values after (.value value)) : Left G s beside objects after (.plain tTerm) value :=
  maker fine makes (fun sees held => held.seen sees) runs fun _ _ held => .atom (.term held)

/-! ### What the values of a type are -/

theorem term_of {value : Value} (is : (G).is s objects tTerm value) : ∃ term, Held objects term value := by cases is with | atom is => exact is.term_is
theorem level_of {value : Value} (is : (G).is s objects (.atom "Level") value) : ∃ level : Level, value = level.held := by cases is with | atom is => exact is.level_is
theorem all_of {of : Ty} {α : Type} (make : α → Value) (one : ∀ value, (G).is s objects of value → ∃ a, value = make a) {value : Value} (is : (G).is s objects (.list of) value) : ∃ all : List α, Items objects (all.map make) value := by
  cases is with
  | list there each =>
    rename_i address items
    have : ∃ all : List α, items = all.map make := by
      clear there
      induction items with
      | nil => exact ⟨[], rfl⟩
      | cons item items ih =>
        obtain ⟨a, rfl⟩ := one item (each item (.head _))
        obtain ⟨all, rfl⟩ := ih fun item among => each item (.tail _ among)
        exact ⟨a :: all, rfl⟩
    obtain ⟨all, rfl⟩ := this
    exact ⟨all, address, rfl, there⟩
theorem text_of {value : Value} (is : (G).is s objects .text value) : ∃ text : String, value = .text text := by cases is; exact ⟨_, rfl⟩

/-! ### The makers of terms -/

/-- A function that does what its signature says. -/
def Door (G_ : Ground (lexicon signed kept_) Setting) (key : String) (given : List Ty) (gives : Typing.Kind) : Prop :=
  ∃ function, exported.function key = some function ∧ function.parameters.length = given.length ∧ Typing.Opens G_ exported function ⟨[], given, gives⟩

theorem door_known {function : Function} {given : List Ty} {gives : Typing.Kind} (known_ : exported.function key = some function) (fits : function.parameters.length = given.length)
    (does_ : ∀ (s : Setting) beside globals objects world values after value, Fine G s beside globals objects → Typing.Each ((G).is s ((G).shown s beside objects)) given values →
      Runs exported ⟨[], globals, objects, world⟩ key values after (.value value) → Left G s beside objects after gives value) : Door G key given gives := ⟨function, known_, fits, fun depth _ => door known_ fits does_ depth⟩
/-- Begins a door: its function is there and takes these. -/
macro "door_of" : tactic => `(tactic| refine door_known (by known) rfl ?_)
theorem bound_door : Door G (key% "bound (int) -> Term") [.natural] (.plain tTerm) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨a, _ | _⟩) runs
  cases a with | natural n => exact maker_term fine (bound_made n _) runs
theorem free_door : Door G (key% "free (int) -> Term") [.int] (.plain tTerm) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨a, _ | _⟩) runs
  cases a with | int n => exact maker fine (free_made n _) (fun sees is => is.seen sees) runs fun _ _ is => .atom (.term is.held)
theorem universe_door : Door G (key% "universe (Level) -> Term") [.atom "Level"] (.plain tTerm) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨a, _ | _⟩) runs
  obtain ⟨level, rfl⟩ := level_of a
  exact maker_term fine (universe_made level _) runs
theorem apply_door : Door G (key% "apply (Term, Term) -> Term") [tTerm, tTerm] (.plain tTerm) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨a, _ | ⟨b, _ | _⟩⟩) runs
  obtain ⟨_, a⟩ := term_of a
  obtain ⟨_, b⟩ := term_of b
  exact maker_term fine (apply_made _ a b) runs
theorem lambda_door : Door G (key% "lambda (text, Term, Term) -> Term") [.text, tTerm, tTerm] (.plain tTerm) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨n, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩) runs
  obtain ⟨name, rfl⟩ := text_of n
  obtain ⟨_, a⟩ := term_of a
  obtain ⟨_, b⟩ := term_of b
  exact maker_term fine (lambda_made name _ a b) runs
theorem pi_door : Door G (key% "pi (text, Term, Term) -> Term") [.text, tTerm, tTerm] (.plain tTerm) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨n, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩) runs
  obtain ⟨name, rfl⟩ := text_of n
  obtain ⟨_, a⟩ := term_of a
  obtain ⟨_, b⟩ := term_of b
  exact maker_term fine (pi_made name _ a b) runs
theorem let_in_door : Door G (key% "let_in (text, Term, Term, Term) -> Term") [.text, tTerm, tTerm, tTerm] (.plain tTerm) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨n, _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩⟩) runs
  obtain ⟨name, rfl⟩ := text_of n
  obtain ⟨_, a⟩ := term_of a
  obtain ⟨_, b⟩ := term_of b
  obtain ⟨_, c⟩ := term_of c
  exact maker_term fine (let_in_made name _ a b c) runs
theorem projection_door : Door G (key% "projection (Term, int, Term) -> Term") [.atom "Owner", .int, tTerm] (.plain tTerm) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨n, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩) runs
  cases n with | atom n =>
  obtain ⟨_, named⟩ := n.owner_is
  cases a with | int field =>
  obtain ⟨_, b⟩ := term_of b
  exact maker_term fine (projection_made field _ named b) runs
theorem constant_door : Door G (key% "constant (int, text, list<Level>) -> Term") [.int, .text, .list (.atom "Level")] (.plain tTerm) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨n, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩) runs
  cases n with | int id =>
  obtain ⟨name, rfl⟩ := text_of a
  obtain ⟨levels, listed⟩ := all_of Level.held (fun _ is => level_of is) b
  exact maker_term fine (constant_made id name _ listed) runs
theorem bound_from_door : Door G (key% "bound_from (Term, int, int, bool) -> Term") [tTerm, .natural, .int, .truth] (.plain tTerm) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨n, _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩⟩) runs
  obtain ⟨term, n⟩ := term_of n
  cases a with | natural depth =>
  cases b; cases c
  exact maker_term fine (bound_from_is term depth _ rfl _ _ n) runs

/-! ### Constants and refusals -/

theorem prop_door : Door G (key% "PROP () -> Term") [] (.plain tTerm) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | _) runs
  obtain ⟨prop, is, held⟩ := (Setting.Good.toUpright fine.good).equipped |>.constants.prop
  obtain ⟨same, rfl⟩ := told (post := fun outcome after => outcome = .value prop ∧ after = _) ((prop_kept (state := ⟨[], globals, objects, world⟩) is [] objects _).mpr ⟨rfl, rfl⟩) runs
  cases same
  exact left_same fine rfl rfl (.atom (.term (Setting.seen_is ▸ held)))
theorem type_level_door : Door G (key% "TYPE_LEVEL () -> Level") [] (.plain (.atom "Level")) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | _) runs
  have is := (Setting.Good.toUpright fine.good).equipped |>.constants.level
  have calls : Calls exported (key% "TYPE_LEVEL () -> Level") [] ⟨[], globals, objects, world⟩ (fun outcome after => outcome = .value (Level.held (.successor .zero)) ∧ after = ⟨[], globals, objects, world⟩) := by
    refine Calls.of_does (function := _) (by known) (by rfl) ?_
    straight [is]
  obtain ⟨same, rfl⟩ := told calls runs
  cases same
  exact left_same fine rfl rfl (.atom (.level _))
/-- A constant kept already is read and nothing changes. -/
theorem kept_read {state : State} {value : Value} {key : String} {form : Form} (known_ : exported.function key = some ⟨key, [], .kept key form⟩) (is : state.globals.lookup key = some value) : Calls exported key [] state (fun outcome after => outcome = .value value ∧ after = state) := by
  refine Calls.of_does (function := _) known_ (by rfl) ?_
  straight [is]
theorem quantified_is {s : Setting} {objects : List Object} {value : Value} {id : Int} {binder : String} (h : Quantifies objects id binder value) : (G).is s objects (.record "Quantified" [("id", .int), ("binder", .text)]) value := by
  obtain ⟨address, rfl, there⟩ := h
  refine .record (fun field => (List.lookup field [("id", Value.int id), ("binder", .text binder)]).getD .nothing) there rfl ?_ ?_ <;>
  · intro field of among
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at among
    rcases among with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | constructor
theorem first_door : Door G (key% "FOR_M () -> Quantified") [] (.plain (.record "Quantified" [("id", .int), ("binder", .text)])) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | _) runs
  obtain ⟨first, is, held⟩ := (Setting.Good.toUpright fine.good).equipped |>.constants.first
  obtain ⟨same, rfl⟩ := told (kept_read (state := ⟨[], globals, objects, world⟩) (by known) is) runs
  cases same
  exact left_same fine rfl rfl (quantified_is (Setting.seen_is ▸ held))
theorem second_door : Door G (key% "FOR_N () -> Quantified") [] (.plain (.record "Quantified" [("id", .int), ("binder", .text)])) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | _) runs
  obtain ⟨second, is, held⟩ := (Setting.Good.toUpright fine.good).equipped |>.constants.second
  obtain ⟨same, rfl⟩ := told (kept_read (state := ⟨[], globals, objects, world⟩) (by known) is) runs
  cases same
  exact left_same fine rfl rfl (quantified_is (Setting.seen_is ▸ held))
theorem cases_door : Door G (key% "INT_CASES () -> list<text>") [] (.plain (.list .text)) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | _) runs
  obtain ⟨-, list, is, there⟩ := (Setting.Good.toUpright fine.good).kept
  obtain ⟨same, rfl⟩ := told (kept_read (state := ⟨[], globals, objects, world⟩) (by known) is) runs
  cases same
  exact left_same fine rfl rfl (.list (Setting.seen_is ▸ there) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro item (rfl | rfl) <;> exact .text _))
theorem refused_door : Door G (key% "refused (text, text) -> never") [.text, .text] (.plain .never) := by
  door_of
  rintro s beside globals objects world _ after value fine (_ | ⟨n, _ | ⟨a, _ | _⟩⟩) runs
  obtain ⟨why, rfl⟩ := text_of n
  obtain ⟨said, rfl⟩ := text_of a
  exact (told (refused_right why said _ fun _ _ => False) runs).elim
end
end Language.Kernel
