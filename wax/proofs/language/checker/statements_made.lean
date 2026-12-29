/- The equations that fix a shortcut, as `shortcut_statements` of wax/kernel/numbers.wax writes them. -/
import tales
import bound_shortcuts
import equality_shape
import checker_doors
import doors
import firing
import grounds_read
import remembering
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The field of the object holds this term. -/
def State.Shows (s : State) (own : Nat → Bool) (address : Nat) (field : String) (term : Term) : Prop := ∃ value, s.part field (.object address) = some value ∧ Held (hide own s.objects) term value
/-- The object is a function bound to this shortcut. -/
def BoundTo (objects : List Object) (shortcut : Shortcut) (function item : Value) : Prop := ∃ bound statements, item = .object bound ∧ objects[bound]? = some (.record "BoundFunction" [("function", function), ("kind", .case shortcut.named []), ("statements", statements)])
/-- Whichever function the numbers have first for this shortcut is this one. -/
def State.Finds (s : State) (own : Nat → Bool) (n : Nat) (shortcut : Shortcut) (term : Term) : Prop := ∃ list items, s.part "shortcuts" (.object n) = some (.object list) ∧ s.objects[list]? = some (.list items) ∧
  (∀ item ∈ items, ∃ other function, BoundTo (hide own s.objects) other function item) ∧
  ∀ (place : Nat) item function, items[place]? = some item → BoundTo (hide own s.objects) shortcut function item → (∀ before < place, ∀ item function, items[before]? = some item → ¬ BoundTo (hide own s.objects) shortcut function item) → Held (hide own s.objects) term function
/-- What is written with: the numbers at `n`, the literals at `l`, and for a difference the ints at `i`, where there are any, of the environment at `e`. -/
structure Telling (x : Wording) (known : Shortcut → Term) (own : Nat → Bool) (e n l i : Nat) (kind : Shortcut) (ints : Bool) (s : State) : Prop where
  old : Old own s.objects
  constants : Constants (hide own s.objects) s.globals
  numbers : s.part "numbers" (.object e) = some (.object n)
  number : State.Shows s own n "number" x.counting.number
  zero : State.Shows s own n "zero" x.counting.zero
  successor : State.Shows s own n "successor" x.counting.successor
  yes : State.Shows s own n "yes_case" x.counting.yes
  no : State.Shows s own n "no_case" x.counting.no
  truth : State.Shows s own n "truth" x.truth
  equality : ∃ levels, State.Shows s own n "equality" (.constant x.equality levels)
  literals : s.part "literals" (.object e) = some (.object l)
  split : ∃ levels, State.Shows s own l "split" (.constant x.split levels)
  bound : ∀ one ∈ kind.needs, State.Finds s own n one (known one)
  integers : kind = .difference → if ints then s.part "integers" (.object e) = some (.object i) ∧ State.Shows s own i "type" x.int ∧ State.Shows s own i "natural" x.natural ∧ State.Shows s own i "negative" x.negative else s.part "integers" (.object e) = some .nothing
theorem part_later {s : State} {field : String} {value part : Value} (more : List Object) (locals : List (String × Value)) (h : s.part field value = some part) : State.part { s.plus more with locals } field value = some part := by
  cases value with
  | object address =>
    simp only [State.part, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨object, there, is⟩ := h
    exact ⟨object, kept more there, is⟩
  | _ => cases h
theorem State.Shows.later {s : State} {own : Nat → Bool} {address : Nat} {field : String} {term : Term} (more : List Object) (locals : List (String × Value)) (h : State.Shows s own address field term) : State.Shows { s.plus more with locals } own address field term :=
  let ⟨value, is, held⟩ := h; ⟨value, part_later more locals is, held.seen (hides_more more)⟩
theorem BoundTo.seen {objects others : List Object} {shortcut : Shortcut} {function item : Value} (sees : Sees objects others) (h : BoundTo objects shortcut function item) : BoundTo others shortcut function item :=
  let ⟨bound, statements, is, there⟩ := h; ⟨bound, statements, is, sees there (by nofun)⟩
/-- An object known to be one keeps being it. -/
theorem BoundTo.back {objects others : List Object} {shortcut other : Shortcut} {function function' item : Value} (sees : Sees objects others) (is : BoundTo objects other function' item) (h : BoundTo others shortcut function item) : BoundTo objects shortcut function item := by
  obtain ⟨bound, statements, rfl, there⟩ := is
  obtain ⟨_, _, same, there'⟩ := h
  cases same
  have := (sees there (by nofun)).symm.trans there'
  simp only [Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, Value.case.injEq] at this
  obtain ⟨-, ⟨-, rfl⟩, ⟨-, named, -⟩, ⟨-, rfl⟩, -⟩ := this
  exact ⟨bound, _, rfl, by rw [there, named]⟩
theorem State.Finds.later {s : State} {own : Nat → Bool} {n : Nat} {shortcut : Shortcut} {term : Term} (more : List Object) (locals : List (String × Value)) (h : State.Finds s own n shortcut term) : State.Finds { s.plus more with locals } own n shortcut term := by
  obtain ⟨list, items, at_, there, each, first⟩ := h
  have sees : Sees (hide own s.objects) (hide own (s.plus more).objects) := hides_more more
  refine ⟨list, items, part_later more locals at_, kept more there, fun item among => let ⟨other, function, is⟩ := each item among; ⟨other, function, is.seen sees⟩, fun place item function item_at is before => ?_⟩
  obtain ⟨_, _, known⟩ := each item (List.mem_of_getElem? item_at)
  exact (first place item function item_at (known.back sees is) fun earlier less item function at_ is => before earlier less item function at_ (is.seen sees)).seen sees
variable {x : Wording} {bound : Shortcut → Term} {own : Nat → Bool} {e n l i : Nat} {kind : Shortcut} {ints : Bool}
theorem Telling.endures : Endures own (Telling x bound own e n l i kind ints) where
  old := (·.old)
  later more locals h := ⟨fun address is => Nat.lt_of_lt_of_le (h.old address is) (by simp [State.plus]), h.constants.seen (hides_more more), part_later more locals h.numbers, h.number.later .., h.zero.later .., h.successor.later .., h.yes.later .., h.no.later .., h.truth.later ..,
    h.equality.imp fun _ is => is.later .., part_later more locals h.literals, h.split.imp fun _ is => is.later .., fun one is => (h.bound one is).later .., fun is => by
      have there := h.integers is
      cases ints with
      | false => exact part_later more locals there
      | true => obtain ⟨a, b, c, d⟩ := there; exact ⟨part_later more locals a, b.later .., c.later .., d.later ..⟩⟩

local notation "Known_ " => Telling x bound own e n l i kind ints
local notation "numbered" => Tale.same (Value.object n)
/-- A field of a known object. -/
theorem Yields.shown {known : Known} {form : Form} {field : String} {address : Nat} {term : Term} (subject : Yields own Known_ known form (.same (.object address))) (shows : ∀ s, Known_ s → State.Shows s own address field term) : Yields own Known_ known (.get form field) (.term term) :=
  .field subject Telling.endures fun s value of same => by obtain rfl : value = _ := same; exact shows s of
theorem Yields.linked {known : Known} {form : Form} {field : String} {address other : Nat} (subject : Yields own Known_ known form (.same (.object address))) (links : ∀ s, Known_ s → s.part field (.object address) = some (.object other)) : Yields own Known_ known (.get form field) (.same (.object other)) :=
  .field subject Telling.endures fun s value of same => by obtain rfl : value = _ := same; exact ⟨_, links s of, rfl⟩

macro "looks" : tactic => `(tactic| (simp only [List.lookup_cons, List.lookup_nil, List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left, List.nil_append, List.cons_append, String.reduceBEq, beq_self_eq_true] <;> rfl))
theorem apply_replies {f a : Term} : Replies own Known_ (key% "apply (Term, Term) -> Term") [.term f, .term a] (.term (.apply f a)) := .of_maker (fun s values fits => by
  match values, fits with
  | [_, _], ⟨hf, ha, _⟩ => exact apply_made s hf ha) Telling.endures
theorem lambda_replies {a b : Term} : Replies own Known_ (key% "lambda (text, Term, Term) -> Term") [.same (.text "t"), .term a, .term b] (.term (.lambda a b)) := .of_maker (fun s values fits => by
  match values, fits with
  | [_, _, _], ⟨rfl, ha, hb, _⟩ => exact lambda_made "t" s ha hb) Telling.endures
theorem apply_all_replies {f : Term} {all : List Term} : Replies own Known_ (key% "apply_all (Term, list<Term>) -> Term") [.term f, .terms all] (.term (f.applied all)) := .of_maker (fun s values fits => by
  match values, fits with
  | [_, _], ⟨hf, ha, _⟩ => exact apply_all_is s hf ha) Telling.endures
/-- it is the list of these levels -/
def Tale.levels (all : List Level) : Tale := ⟨(Items · (all.map Level.held)), fun sees ⟨address, is, there⟩ => ⟨address, is, sees there (by nofun)⟩⟩
/-- it is this constant, at some levels -/
def Tale.constant (id : Int) : Tale := ⟨fun objects value => ∃ levels, Held objects (.constant id levels) value, fun sees ⟨levels, is⟩ => ⟨levels, is.seen sees⟩⟩
theorem at_levels_replies {id : Int} {levels : List Level} : Replies own Known_ (key% "at_levels (Term, list<Level>) -> Term") [.constant id, .levels levels] (.term (.constant id levels)) := .of_maker (fun s values fits => by
  match values, fits with
  | [_, _], ⟨⟨_, hf⟩, ha, _⟩ => exact at_levels_told hf ha) Telling.endures
theorem free_replies {id : Int} : Replies own Known_ (key% "free (int) -> Term") [.same (.int id)] (.term (.free id)) := .of_maker (fun s values fits => by
  match values, fits with
  | [_], ⟨rfl, _⟩ => exact (free_made id s).then (by rintro _ _ ⟨value, more, rfl, rfl, is⟩; exact ⟨value, more, rfl, rfl, is.held⟩)) Telling.endures
theorem item_replies {all : List Term} {term : Term} (place : Nat) (is : all[place]? = some term) : Replies own Known_ (key% "# (list<Term>, int) -> Term") [.terms all, .same (.int (place + 1))] (.term term) := .of_maker (fun s values fits => by
  match values, fits with
  | [_, _], ⟨hf, rfl, _⟩ => exact item_is hf place term is) Telling.endures
/-- Nothing is so told: where such a value would be, none is given. -/
def Tale.never : Tale := ⟨fun _ _ => False, fun _ is => is⟩
theorem item_missing {all : List Term} (place : Nat) (is : all[place]? = none) : Replies own Known_ (key% "# (list<Term>, int) -> Term") [.terms all, .same (.int (place + 1))] .never := .still fun s of values fits => by
  match values, fits with
  | [_, _], ⟨⟨address, items, rfl, there, long, _⟩, rfl, _⟩ =>
    have there' : ∀ locals, (State.mk locals s.globals s.objects s.world).objects[address]? = some (.list items) := fun _ => hide_sees there (by nofun)
    have none_ : items[place]? = none := by rw [List.getElem?_eq_none_iff] at is ⊢; omega
    refine Calls.rightly (term_list_item _ s (by exact there' s.locals)) ?_
    rintro value _ ⟨rfl, -, at_⟩
    have at_ := at_ (by omega)
    rw [show ((place : Int) + 1 - 1).toNat = place by omega, none_] at at_
    cases at_
theorem terms_listed {all : List Term} {objects : List Object} {address : Nat} {values : List Value} (there : objects[address]? = some (.list values)) (fits : Fitting (all.map .term) objects values) : AllHeld objects all (.object address) := by
  refine ⟨address, values, rfl, there, ?_⟩
  clear there
  induction all generalizing values with
  | nil => cases values with
    | nil => exact ⟨rfl, by simp⟩
    | cons => exact fits.elim
  | cons term all before => cases values with
    | nil => exact fits.elim
    | cons value values =>
      obtain ⟨long, each⟩ := before fits.2
      refine ⟨by simp [long], fun place t at_ => ?_⟩
      cases place with
      | zero => cases at_; exact ⟨value, rfl, fits.1⟩
      | succ place => exact each place t at_
theorem Yields.terms {known : Known} {forms : List Form} {all : List Term} (each : YieldsAll own Known_ known forms (all.map .term)) : Yields own Known_ known (.listed forms) (.terms all) := .listed each Telling.endures fun _ _ _ there fits => terms_listed there fits
/-- One level listed. -/
theorem Yields.level {known : Known} {form : Form} {level : Level} (one : Yields own Known_ known form (.same (Level.held level))) : Yields own Known_ known (.listed [form]) (.levels [level]) :=
  .listed (.cons one .nil) Telling.endures fun _ address values there fits => by
    match values, fits with
    | [_], ⟨rfl, _⟩ => exact ⟨address, rfl, there⟩
theorem Yields.type_level {known : Known} : Yields own Known_ known (.case (case% "Successor") [.case (case% "Zero") []]) (.same (Level.held one_up)) :=
  .same fun s post => by simp [does, doesAll, Post.onValue]; rfl
theorem TYPE_LEVEL_replies : Replies own Known_ (key% "TYPE_LEVEL () -> Level") [] (.same (Level.held one_up)) := .still fun s of values fits => by
  match values, fits with
  | [], _ => exact (kept_read (by known) of.constants.level).then (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
/-- it is the count an equation speaks of -/
def Tale.quantified (id : Int) (binder : String) : Tale := ⟨(Quantifies · id binder), fun sees is => is.seen sees⟩
theorem first_replies : Replies own Known_ (key% "FOR_M () -> Quantified") [] (.quantified 1 "m") := .still fun s of values fits => by
  obtain ⟨value, at_, is⟩ := of.constants.first
  match values, fits with
  | [], _ => exact (kept_read (by known) at_).then (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, is⟩)
theorem second_replies : Replies own Known_ (key% "FOR_N () -> Quantified") [] (.quantified 2 "n") := .still fun s of values fits => by
  obtain ⟨value, at_, is⟩ := of.constants.second
  match values, fits with
  | [], _ => exact (kept_read (by known) at_).then (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, is⟩)
theorem Yields.which {known : Known} {form : Form} {id : Int} {binder : String} (subject : Yields own Known_ known form (.quantified id binder)) : Yields own Known_ known (.get form "id") (.same (.int id)) :=
  .field subject Telling.endures fun s value of ⟨address, same, there⟩ => by subst same; exact ⟨.int id, by rw [part_is (hide_sees there (by nofun)) s _ rfl]; rfl, rfl⟩
/-- What the search below answers with. -/
theorem call_replies {f a b : Term} : Replies own Known_ (key% "call (Term, Term, Term) -> Term") [.term f, .term a, .term b] (.term (Wording.call f a b)) := by
  refine Replies.answers (function := _) (by known) (by rfl) ?_ Telling.endures
  exact (.of (.call (.cons (.call (.cons (.read (by looks)) (.cons (.read (by looks)) .nil)) (by rfl) apply_replies Telling.endures) (.cons (.read (by looks)) .nil)) (by rfl) apply_replies Telling.endures))
theorem next_replies {t : Term} : Replies own Known_ (key% "next (Numbers, Term) -> Term") [numbered, .term t] (.term (x.next t)) := by
  refine Replies.answers (function := _) (by known) (by rfl) ?_ Telling.endures
  exact (.of (.call (.cons (.shown (.read (by looks)) fun _ of => of.successor) (.cons (.read (by looks)) .nil)) (by rfl) apply_replies Telling.endures))
theorem number_type_replies : Replies own Known_ (key% "number_type (Numbers) -> Term") [numbered] (.term x.counting.number) := by
  refine Replies.answers (function := _) (by known) (by rfl) ?_ Telling.endures
  exact (.of (.shown (.read (by looks)) fun _ of => of.number))
theorem truth_replies (yes : Bool) : Replies own Known_ (key% "truth (Numbers, bool) -> Term") [numbered, .same (.truth yes)] (.term (bif yes then x.counting.yes else x.counting.no)) := by
  refine Replies.answers (function := _) (by known) (by rfl) ?_ Telling.endures
  exact (.of (by
    cases yes
    · exact .refused (.read (by looks)) (.shown (.read (by looks)) fun _ of => of.no)
    · exact .chosen (.read (by looks)) (.shown (.read (by looks)) fun _ of => of.yes)))
/-- A field that holds the equality, or the truths' choice, at some levels. -/
theorem Yields.named {known : Known} {form : Form} {field : String} {address : Nat} {id : Int} (subject : Yields own Known_ known form (.same (Value.object address))) (shows : ∀ s, Known_ s → ∃ levels, State.Shows s own address field (.constant id levels)) : Yields own Known_ known (.get form field) (.constant id) :=
  .field subject Telling.endures fun s value of same => by obtain rfl : value = _ := same; obtain ⟨levels, part, is, held⟩ := shows s of; exact ⟨part, is, levels, held⟩
theorem equation_replies {type left right : Term} : Replies own Known_ (key% "equation (Numbers, Term, Term, Term) -> Term") [numbered, .term type, .term left, .term right] (.term ((Term.constant x.equality [one_up]).applied [type, left, right])) := by
  refine Replies.answers (function := _) (by known) (by rfl) ?_ Telling.endures
  exact (.last (.of (.call (.cons (.call (.cons (.named (.read (by looks)) fun _ of => of.equality) (.cons (.level .type_level) .nil)) (by rfl) at_levels_replies Telling.endures)
    (.cons (.terms (.cons (.read (by looks)) (.cons (.read (by looks)) (.cons (.read (by looks)) .nil)))) .nil)) (by rfl) apply_all_replies Telling.endures)))
/-! ### For every count it names -/

list_reads quantified_list "Quantified"
/-- The statement bound by the first so many of the two, n and then m. -/
def Wording.quantified (x : Wording) (t : Term) : Nat → Term
  | 0 => t
  | 1 => x.every 2 t
  | _ => x.every 1 (x.every 2 t)
macro "for_all% " name:str : term => `(variable% $name ∈ "for_all (Numbers, Term) -> Term")
/-- The variable is bound where it is named. -/
theorem for_all_replies {t : Term} : Replies own Known_ (key% "for_all (Numbers, Term) -> Term") [numbered, .term t] (.term (x.every 1 (x.every 2 t))) := by
  intro s values held of keeps fits
  obtain rfl : held = [] := by
    cases held with
    | nil => rfl
    | cons one held => have := keeps one.1; simp [List.lookup] at this
  match values, fits with
  | [_, y], ⟨rfl, ht, _⟩ =>
  obtain ⟨_, first_at, a, rfl, a_there⟩ := of.constants.first
  obtain ⟨_, second_at, b, rfl, b_there⟩ := of.constants.second
  have walks (value : Value) : Gives exported (key% "walked (list<Quantified>) -> list<Quantified>") [value] value := by word_does []
  have old_more : ∀ more, Old own (s.objects ++ more) := fun more address is => Nat.lt_of_lt_of_le (of.old address is) (by simp)
  have seen : ∀ more, Sees (hide own s.objects) (s.objects ++ more) := fun more => Sees.then hide_sees (Sees.more more)
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  have kept_second : ∀ locals, Calls exported (key% "FOR_N () -> Quantified") [] ⟨locals, s.globals, s.objects, s.world⟩ (Right fun value after => value = .object b ∧ after = ⟨locals, s.globals, s.objects, s.world⟩) := fun _ => (kept_read (by known) (by exact second_at)).then (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
  have kept_first : ∀ locals, Calls exported (key% "FOR_M () -> Quantified") [] ⟨locals, s.globals, s.objects, s.world⟩ (Right fun value after => value = .object a ∧ after = ⟨locals, s.globals, s.objects, s.world⟩) := fun _ => (kept_read (by known) (by exact first_at)).then (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
  straight []
  onward kept_second _
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  onward kept_first _
  rintro _ _ ⟨rfl, rfl⟩
  straight [↓(walks _).calls]
  refine (quantified_list_count (State.mk _ _ _ _) (by exact List.getElem?_concat_length) _).mpr ?_
  straight []
  refine Meets.each (fun done now => ∃ (value : Value) (more : List Object), now.read (for_all% "held·") = some (.object s.objects.length) ∧ now.read (for_all% "n") = some (.object n) ∧ now.read (for_all% "result") = some value ∧
    Held (hide own now.objects) (x.quantified t done) value ∧ now.globals = s.globals ∧ now.world = s.world ∧ now.objects = s.objects ++ .list [.object b, .object a] :: more) 2 rfl ?_ ⟨y, [], by reads, by reads, by reads, ht.seen (hides_more _), rfl, rfl, by simp [State.counting, write_objects]⟩ ?_
  · rintro done ⟨locals, _, _, _⟩ within ⟨value, more, held_is, n_is, value_is, holds, rfl, rfl, rfl⟩
    have items : ∃ id binder o, ([.object b, .object a] : List Value)[done]? = some (.object o) ∧ (hide own s.objects)[o]? = some (.record "Quantified" [("id", .int id), ("binder", .text binder)]) ∧ x.quantified t (done + 1) = x.every id (x.quantified t done) := by
      obtain rfl | rfl : done = 0 ∨ done = 1 := by omega
      · exact ⟨2, "n", b, rfl, b_there, rfl⟩
      · exact ⟨1, "m", a, rfl, a_there, rfl⟩
    obtain ⟨id, binder, o, item_at, o_there, step⟩ := items
    generalize ends : Post.onValue _ _ = post
    turning [held_is, n_is, value_is]
    subst ends
    have listed : (s.objects ++ .list [.object b, .object a] :: more)[s.objects.length]? = some (.list [.object b, .object a]) := by simp
    onward quantified_list_item (done + 1) (State.mk _ _ _ _) (by exact listed)
    rintro item _ ⟨rfl, -, item_is⟩
    have item_is := item_is (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega, item_at] at item_is
    cases item_is
    have o_there : ∀ more, (s.objects ++ more)[o]? = _ := fun more => seen more o_there (by nofun)
    have held_at : ∀ objects, (State.mk locals s.globals objects s.world).read (for_all% "held·") = some (.object s.objects.length) := fun _ => held_is
    have n_at : ∀ objects, (State.mk locals s.globals objects s.world).read (for_all% "n") = some (.object n) := fun _ => n_is
    have value_at : ∀ objects, (State.mk locals s.globals objects s.world).read (for_all% "result") = some value := fun _ => value_is
    turning [read_made, value_at, part_is (o_there _), List.lookup]
    onward among_adds (s := State.mk _ _ _ _) (abstracted_is id _ (by exact holds)) lasts_term (by exact old_more _)
    have joins : ∀ more more1, s.objects ++ .list [.object b, .object a] :: more ++ more1 = s.objects ++ .list [.object b, .object a] :: (more ++ more1) := by simp
    rintro inner _ ⟨more1, rfl, inner_holds⟩
    have on := holds.seen (hides_more more1)
    simp only [joins] at inner_holds on ⊢
    generalize more ++ more1 = more at inner_holds on ⊢
    obtain ⟨_, parts⟩ := (inner_holds.seen hide_sees).parts
    have loose_is := fun locals key (v : Value) => (parts ((State.mk locals s.globals _ s.world).write key v) rfl).2.1
    have binder_is := fun locals more key (v : Value) => part_is (o_there more) ((State.mk locals s.globals (s.objects ++ more) s.world).write key v) "binder" rfl
    have telling : ∀ locals, Telling x bound own e n l i kind ints (State.mk locals s.globals (s.objects ++ .list [.object b, .object a] :: more) s.world) := fun locals => Telling.endures.later _ locals of
    turning [read_made, value_at, n_at, held_at, binder_is, List.lookup, loose_is, ↓(above _ _).calls]
    refine ⟨fun positive => ?_, fun none => ?_⟩
    · onward number_type_replies _ _ _ (by exact telling _) keeps (by exact ⟨rfl, trivial⟩)
      rintro type _ ⟨more2, rfl, type_holds⟩
      turning [read_made, write_made]
      onward among_adds (s := State.mk _ _ _ _) (pi_made binder _ (by exact type_holds) (by exact inner_holds.seen (hides_more _))) lasts_term (by simpa only [joins] using old_more (.list [.object b, .object a] :: (more ++ more2)))
      rintro whole _ ⟨more3, rfl, whole_holds⟩
      turning [read_made, write_made, held_at, n_at, limitOf]
      exact ⟨⟨by rw [step, Wording.every, ite_eq_left positive]; exact whole_holds, more ++ more2 ++ more3, by simp⟩, rfl⟩
    · have still : x.quantified t (done + 1) = x.quantified t done := by rw [step, Wording.every, ite_eq_right (by omega)]
      exact ⟨still ▸ on, by simp only [limitOf]; rfl⟩
  · rintro ⟨locals, _, _, _⟩ ⟨value, more, held_is, n_is, value_is, holds, rfl, rfl, rfl⟩
    turning [value_is]
    exact (show x.quantified t 2 = x.every 1 (x.every 2 t) by simp only [Wording.quantified]) ▸ holds

/-! ### What holds of the whole environment -/

missing_word tells_numbers "Numbers"
missing_word tells_literals "Literals"
missing_word tells_integers "Integers"
theorem numbers_here {address : Nat} : Replies own Known_ (key% "! (Numbers?) -> Numbers") [.same (.object address)] (.same (.object address)) := .still fun s of values fits => by
  match values, fits with
  | [_], ⟨rfl, _⟩ =>
    have is : Gives exported (key% "! (Numbers?) -> Numbers") [.object address] (.object address) := by word_does [↓(tells_numbers_missing (.inr ⟨⟨address, rfl⟩, rfl⟩)).calls]
    exact (is.calls _ _).mpr ⟨rfl, rfl⟩
theorem literals_here {address : Nat} : Replies own Known_ (key% "! (Literals?) -> Literals") [.same (.object address)] (.same (.object address)) := .still fun s of values fits => by
  match values, fits with
  | [_], ⟨rfl, _⟩ =>
    have is : Gives exported (key% "! (Literals?) -> Literals") [.object address] (.object address) := by word_does [↓(tells_literals_missing (.inr ⟨⟨address, rfl⟩, rfl⟩)).calls]
    exact (is.calls _ _).mpr ⟨rfl, rfl⟩
theorem integers_here {address : Nat} : Replies own Known_ (key% "! (Integers?) -> Integers") [.same (.object address)] (.same (.object address)) := .still fun s of values fits => by
  match values, fits with
  | [_], ⟨rfl, _⟩ =>
    have is : Gives exported (key% "! (Integers?) -> Integers") [.object address] (.object address) := by word_does [↓(tells_integers_missing (.inr ⟨⟨address, rfl⟩, rfl⟩)).calls]
    exact (is.calls _ _).mpr ⟨rfl, rfl⟩
theorem integers_refused : Replies own Known_ (key% "! (Integers?) -> Integers") [.same .nothing] .never := .still fun s of values fits => by
  match values, fits with
  | [_], ⟨rfl, _⟩ =>
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [↓(tells_integers_missing (.inl ⟨rfl, rfl⟩)).calls]
    ending raises _ (State.mk _ _ _ _)
    exact fun _ _ no => no.elim
theorem never_replies {key : String} : Replies own Known_ key [.never] .never := fun s values held of keeps fits => by
  match values, fits with
  | [_], ⟨no, _⟩ => exact no.elim
theorem _root_.Language.Kernel.Works.never {known : Known} {form : Form} {name : String} {fact : Tale} : Works own Known_ ((name, .never) :: known) form fact := fun s of is => by
  obtain ⟨_, _, no⟩ := is.read (name := name) (fact := .never) (by simp [List.lookup])
  exact no.elim
theorem Yields.missing {known : Known} {form : Form} {field : String} {address : Nat} (subject : Yields own Known_ known form (.same (.object address))) (links : ∀ s, Known_ s → s.part field (.object address) = some .nothing) : Yields own Known_ known (.get form field) (.same .nothing) :=
  .field subject Telling.endures fun s value of same => by obtain rfl : value = _ := same; exact ⟨_, links s of, rfl⟩
theorem numbers_placed {address : Nat} : Replies own Known_ (key% "in_place (Numbers) -> Numbers") [.same (.object address)] (.same (.object address)) := by
  refine Replies.answers (function := _) (by known) (by rfl) ?_ Telling.endures
  exact .of (.read (by looks))
theorem literals_placed {address : Nat} : Replies own Known_ (key% "in_place (Literals) -> Literals") [.same (.object address)] (.same (.object address)) := by
  refine Replies.answers (function := _) (by known) (by rfl) ?_ Telling.endures
  exact .of (.read (by looks))
theorem integers_placed {address : Nat} : Replies own Known_ (key% "in_place (Integers) -> Integers") [.same (.object address)] (.same (.object address)) := by
  refine Replies.answers (function := _) (by known) (by rfl) ?_ Telling.endures
  exact .of (.read (by looks))

theorem numbers_equal_replies {left right : Term} : Replies own Known_ (key% "numbers_equal (Numbers, Term, Term) -> Term") [numbered, .term left, .term right] (.term (x.counts left right)) := by
  refine Replies.answers (function := _) (by known) (by rfl) (.of ?_) Telling.endures
  refine .call (.cons (.read (by looks)) (.cons (.call (.cons (.read (by looks)) (.cons (.shown (.read (by looks)) fun _ of => of.number) (.cons (.read (by looks)) (.cons (.read (by looks)) .nil)))) (by rfl) equation_replies Telling.endures) .nil)) (by rfl) for_all_replies Telling.endures
theorem truths_equal_replies {left right : Term} : Replies own Known_ (key% "truths_equal (Numbers, Term, Term) -> Term") [numbered, .term left, .term right] (.term (x.truths left right)) := by
  refine Replies.answers (function := _) (by known) (by rfl) (.of ?_) Telling.endures
  refine .call (.cons (.read (by looks)) (.cons (.call (.cons (.read (by looks)) (.cons (.shown (.read (by looks)) fun _ of => of.truth) (.cons (.read (by looks)) (.cons (.read (by looks)) .nil)))) (by rfl) equation_replies Telling.endures) .nil)) (by rfl) for_all_replies Telling.endures
theorem truth_split_replies {motive at_no at_yes truth : Term} {level : Level} : Replies own Known_ (key% "truth_split (Environment, Level, Term, Term, Term, Term) -> Term") [.same (.object e), .same (Level.held level), .term motive, .term at_no, .term at_yes, .term truth]
    (.term ((Term.constant x.split [level]).applied [motive, at_no, at_yes, truth])) := by
  refine Replies.answers (function := _) (by known) (by rfl) (.last (.of ?_)) Telling.endures
  exact .call (.cons (.call (.cons (.named (.call (.cons (.call (.cons (.linked (.read (by looks)) fun _ of => of.literals) .nil) (by rfl) literals_here Telling.endures) .nil) (by rfl) literals_placed Telling.endures) fun _ of => of.split)
    (.cons (.level (.read (by looks))) .nil)) (by rfl) at_levels_replies Telling.endures) (.cons (.terms (.cons (.read (by looks)) (.cons (.read (by looks)) (.cons (.read (by looks)) (.cons (.read (by looks)) .nil))))) .nil)) (by rfl) apply_all_replies Telling.endures
/-! ### A function that must be bound before -/

theorem bound_first {items : List Value} {list : Nat} {key : String} {held : List (String × Value)} (fits : Nat → Prop) (state : State) (there : state.objects[list]? = some (.list items))
    (asks : ∀ (done : Nat) item (locals : List (String × Value)), items[done]? = some item → Calls exported key [item] (State.mk locals state.globals state.objects state.world) (Right fun value after => after = State.mk locals state.globals state.objects state.world ∧ ∃ yes, value = .truth yes ∧ (yes = true ↔ fits done)) held) :
    Calls exported (key% "find (list<BoundFunction>, (BoundFunction) -> bool) -> BoundFunction?") [.object list, .function key held] state (Right fun value after => after = state ∧ (value = .nothing ∨ ∃ place : Nat, items[place]? = some value ∧ fits place ∧ ∀ before < place, ¬ fits before)) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward bound_list_sought fits (State.mk _ _ _ _) (by exact there) (by exact asks)
  rintro _ _ ⟨rfl, ⟨rfl, none⟩ | ⟨place, rfl, inside, is, before⟩⟩
  · straight [↓(same_ints _ _).calls]
  · straight [↓(same_ints _ _).calls]
    refine fun _ => ?_
    ending bound_list_item (place + 1) (State.mk _ _ _ _) (by exact there)
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((place : Int) + 1 - 1).toNat = place by omega] at item_at
    exact ⟨rfl, .inr ⟨place, item_at, is, before⟩⟩
theorem bound_function_finds {s : State} {n : Nat} {shortcut : Shortcut} {term : Term} (finds : State.Finds s own n shortcut term) :
    Calls exported (key% "bound_function (Numbers, Shortcut) -> Term?") [.object n, .case shortcut.named []] s (Right fun value after => after = s ∧ (value = .nothing ∨ (∃ address, value = .object address) ∧ Held (hide own s.objects) term value)) := by
  obtain ⟨list, items, at_, there, each, first⟩ := finds
  have sees : Sees (hide own s.objects) s.objects := hide_sees
  have reads : ∀ locals, (State.mk locals s.globals s.objects s.world).part "shortcuts" (.object n) = some (.object list) := fun _ => at_
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [reads]
  onward bound_first (fun place => ∃ item function, items[place]? = some item ∧ BoundTo (hide own s.objects) shortcut function item) (State.mk _ _ _ _) (by exact there) (by
    intro done item locals item_at
    obtain ⟨other, function, bound, statements, rfl, record⟩ := each item (List.mem_of_getElem? item_at)
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is (sees record (by nofun)), List.lookup, ↓(shortcuts_same _ _).calls]
    constructor
    · intro same; exact ⟨_, item_at, function, bound, statements, rfl, by rw [record, same]⟩
    · rintro ⟨_, at', _, _, _, is, record'⟩
      cases item_at.symm.trans at'
      cases is
      have := record.symm.trans record'
      simp only [Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, Value.case.injEq] at this
      exact this.2.2.1.2.1)
  rintro value _ ⟨rfl, rfl | ⟨place, item_at, ⟨item, function, at', is⟩, before⟩⟩
  · straight [↓bound_absent.calls]
  · cases item_at.symm.trans at'
    have held := first place _ function item_at is fun earlier less item function at_ is => before earlier less ⟨item, function, at_, is⟩
    obtain ⟨bound, statements, rfl, record⟩ := is
    straight [↓(bound_there _).calls, part_is (sees record (by nofun)), List.lookup]
    exact .inr ⟨held.address, held⟩
missing_word tells_term "Term"
theorem needed_replies {one : Shortcut} (needs : one ∈ kind.needs) : Replies own Known_ (key% "needed (Numbers, Shortcut, Shortcut) -> Term") [numbered, .same (.case one.named []), .same (.case kind.named [])] (.term (bound one)) := .still fun s of values fits => by
  match values, fits with
  | [_, _, _], ⟨rfl, rfl, rfl, _⟩ =>
    have word : Gives exported (key% "SHORTCUT () -> text") [] (.text "shortcut") := by word_does []
    have texted (shortcut : Shortcut) : ∃ name, Gives exported (key% "text (Shortcut) -> text") [.case shortcut.named []] (.text name) := ⟨match shortcut with | .add => "Add" | .subtract => "Subtract" | .multiply => "Multiply" | .power => "Power" | .equal => "Equal" | .atMost => "AtMost" | .divide => "Divide" | .remainder => "Remainder" | .difference => "Difference", by cases shortcut <;> word_does [Shortcut.named]⟩
    obtain ⟨first, first_is⟩ := texted one
    obtain ⟨second, second_is⟩ := texted kind
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    onward bound_function_finds (own := own) (s := State.mk _ _ _ _) (by exact (of.bound one needs))
    rintro value _ ⟨rfl, rfl | ⟨⟨address, rfl⟩, held⟩⟩
    · straight [↓term_absent.calls, ↓word.calls, ↓first_is.calls, ↓second_is.calls, ↓(texts_joined _ _).calls]
      ending refused_right _ _ (State.mk _ _ _ _) (fun _ _ => False)
      exact fun _ _ no => no.elim
    · straight [↓(term_there _).calls]
      exact held
rests_on bound_function_finds
rests_on needed_replies
/-! ### The table -/

/-- Follows a form that puts terms together, by what each call answers: a call of `next (…)` by the theorem `next_replies`. -/
syntax "yields" : tactic
open Lean Elab Tactic Meta in
partial def follow : TacticM Unit := withMainContext do
  let answers (key : String) : MacroM (TSyntax `tactic) := do
    let known := Name.mkSimple (((titled exported_titles key).takeWhile (· ≠ ' ')).toString ++ "_replies")
    `(tactic| first | exact $(mkIdent known) | exact $(mkIdent known) true | exact $(mkIdent known) false | exact $(mkIdent known) (by simp [Shortcut.needs]))
  let split (goals : TacticM Unit) : TacticM Unit := do
    goals
    let left ← getGoals
    let mut open_ := []
    for goal in left do
      setGoals [goal]
      follow
      open_ := open_ ++ (← getGoals)
    setGoals open_
  let target ← instantiateMVars (← getMainTarget)
  let form := target.getAppArgs[3]!
  let form ← whnfD form
  match target.getAppFn.constName?, form.getAppFn.constName? with
  | some ``YieldsAll, some ``List.nil => evalTactic (← `(tactic| exact YieldsAll.nil))
  | some ``YieldsAll, some ``List.cons => split do evalTactic (← `(tactic| refine YieldsAll.cons ?_ ?_))
  | some ``Yields, some ``Form.name => evalTactic (← `(tactic| exact Yields.read (by looks)))
  | some ``Yields, some ``Form.listed => evalTactic (← `(tactic| exact Yields.level .type_level))
  | some ``Yields, some ``Form.get =>
    let .lit (.strVal field) ← whnfD form.getAppArgs[1]! | throwError "no field"
    if ["type", "natural", "negative"].contains field then
      let of ← `(tactic| exact Yields.shown (.read (by looks)) fun _ of => $(mkIdent (`ints_told ++ .mkSimple field)) of)
      evalTactic of
    else evalTactic (← `(tactic| exact Yields.shown (.read (by looks)) fun _ of => $(mkIdent (`Telling ++ .mkSimple field)) of))
  | some ``Yields, some ``Form.call =>
    let .lit (.strVal key) ← whnfD form.getAppArgs[0]! | throwError "no key"
    let answer ← liftMacroM (answers key)
    split do evalTactic (← `(tactic| refine Yields.call ?_ (by rfl) (by $answer:tactic) Telling.endures))
  | some ``Yields, some ``Form.apply =>
    let read := (← whnfD form.getAppArgs[0]!).getAppArgs[0]!
    let .lit (.strVal name) ← whnfD read | throwError "no name"
    let known := match name.splitOn " " with
      | [_, word] => mkIdent (.mkSimple (word ++ "_replies"))
      | _ => mkIdent `unknown
    split do evalTactic (← `(tactic| refine Yields.apply (by looks) ?_ (by exact $known) Telling.endures))
  | _, _ => evalTactic (← `(tactic| exact Yields.same fun _ _ => by first | (simp only [does, doesAll]; done) | exact Iff.rfl))
elab_rules : tactic
  | `(tactic| yields) => follow
theorem ints_told.type {s : State} (of : Telling x bound own e n l i .difference true s) : State.Shows s own i "type" x.int := (of.integers rfl).2.1
theorem ints_told.natural {s : State} (of : Telling x bound own e n l i .difference true s) : State.Shows s own i "natural" x.natural := (of.integers rfl).2.2.1
theorem ints_told.negative {s : State} (of : Telling x bound own e n l i .difference true s) : State.Shows s own i "negative" x.negative := (of.integers rfl).2.2.2
/-- A variable of `shortcut_statements`, which the functions it makes hold. -/
local macro "in_statements% " name:str : term => `(variable% $name ∈ "shortcut_statements (Environment, Shortcut, list<Term>) -> list<Term>")
theorem successor_not_zero_replies {f : Term} : Replies own Known_ (key_at% 1 "λ (fn λ<Numbers, Term, Term, Term>) -> Term" ∈ "shortcut_statements (Environment, Shortcut, list<Term>) -> list<Term>") [] (.term (x.truths (Wording.call f (x.next Wording.m) x.counting.zero) x.counting.no))
    [(in_statements% "n", numbered), (in_statements% "f", .term f), (in_statements% "m", .term Wording.m), (in_statements% "z", .term x.counting.zero)] := by
  refine Replies.answers (function := _) (by known) (by rfl) (.of ?_) Telling.endures
  yields
theorem successors_step_replies {f : Term} : Replies own Known_ (key_at% 2 "λ (fn λ<Numbers, Term, Term, Term>) -> Term" ∈ "shortcut_statements (Environment, Shortcut, list<Term>) -> list<Term>") [] (.term (x.truths (Wording.call f (x.next Wording.m) (x.next Wording.n)) (Wording.call f Wording.m Wording.n)))
    [(in_statements% "n", numbered), (in_statements% "f", .term f), (in_statements% "m", .term Wording.m), (in_statements% "k", .term Wording.n)] := by
  refine Replies.answers (function := _) (by known) (by rfl) (.of ?_) Telling.endures
  yields
theorem at_zero_replies {g : Term} : Replies own Known_ (key_at% 1 "λ (fn λ<Numbers, Term, Term>, Term) -> Term" ∈ "shortcut_statements (Environment, Shortcut, list<Term>) -> list<Term>") [.term g] (.term (x.counts (Wording.call g x.counting.zero Wording.n) x.counting.zero))
    [(in_statements% "n", numbered), (in_statements% "z", .term x.counting.zero), (in_statements% "k", .term Wording.n)] := by
  refine Replies.answers (function := _) (by known) (by rfl) (.of ?_) Telling.endures
  yields
theorem by_returns_replies {g at_yes at_no returns : Term} : Replies own Known_ (key_at% 1 "λ (fn λ<Numbers, Term, Term, Environment, Term>, Term, Term, Term) -> Term" ∈ "shortcut_statements (Environment, Shortcut, list<Term>) -> list<Term>") [.term g, .term at_yes, .term at_no]
    (.term (x.counts (Wording.call g (x.next Wording.m) Wording.n) (x.choice at_no at_yes returns)))
    [(in_statements% "n", numbered), (in_statements% "m", .term Wording.m), (in_statements% "k", .term Wording.n), (in_statements% "e", .same (Value.object e)), (in_statements% "returns", .term returns)] := by
  refine Replies.answers (function := _) (by known) (by rfl) ?_ Telling.endures
  refine .sets (one := .term (Wording.call g (x.next Wording.m) Wording.n)) ?_ (.last (.of ?_)) Telling.endures <;> yields
theorem ints_equal_replies {left right : Term} : Replies own (Telling x bound own e n l i .difference true) (key_at% 1 "λ (fn λ<Numbers, Integers>, Term, Term) -> Term" ∈ "shortcut_statements (Environment, Shortcut, list<Term>) -> list<Term>") [.term left, .term right] (.term (x.ints left right))
    [(in_statements% "n", numbered), (in_statements% "i", .same (Value.object i))] := by
  refine Replies.answers (function := _) (by known) (by rfl) (.of ?_) Telling.endures
  yields
/-- For the shortcuts of one function, and the divisions by both. A difference is written only where there are ints. -/
theorem shortcut_statements_replies {f rest : Term} {fs : List Term} (first : fs[0]? = some f) (second : kind = .divide → ∀ other, fs[1]? = some other → other = rest) (apart : kind ≠ .remainder) {fact : Tale} (is : (kind = .difference → ints = true) → (kind = .divide → fs[1]? = some rest) → fact = .terms (x.fixing bound f rest kind)) :
    Replies own Known_ (key% "shortcut_statements (Environment, Shortcut, list<Term>) -> list<Term>") [.same (.object e), .same (.case kind.named []), .terms fs] fact := by
  refine Replies.answers (function := _) (by known) (by rfl) ?_ Telling.endures
  refine .sets (.call (.cons (.call (.cons (.linked (.read (by looks)) fun _ of => of.numbers) .nil) (by rfl) numbers_here Telling.endures) .nil) (by rfl) numbers_placed Telling.endures) ?_ Telling.endures
  refine .sets (.call (.cons (.which (.call .nil (by rfl) first_replies Telling.endures)) .nil) (by rfl) free_replies Telling.endures) ?_ Telling.endures
  refine .sets (.call (.cons (.which (.call .nil (by rfl) second_replies Telling.endures)) .nil) (by rfl) free_replies Telling.endures) ?_ Telling.endures
  refine .sets (.shown (.read (by looks)) fun _ of => of.zero) ?_ Telling.endures
  refine .sets (.call (.cons (.read (by looks)) (.cons (.same fun _ _ => by simp only [does]; rfl) .nil)) (by rfl) (item_replies 0 first) Telling.endures) ?_ Telling.endures
  refine .sets (.keeps (by looks)) ?_ Telling.endures
  refine .sets (.keeps (by looks)) ?_ Telling.endures
  refine .last ?_
  cases kind with
  | remainder => exact absurd rfl apart
  | divide =>
    refine .arm (by looks) (by rfl) ?_
    cases there : fs[1]? with
    | none => exact .sets (.call (.cons (.read (by looks)) (.cons (.same fun _ _ => by simp only [does]; rfl) .nil)) (by rfl) (item_missing 1 there) Telling.endures) .never Telling.endures
    | some other =>
    obtain rfl := second rfl other there
    obtain rfl := is nofun fun _ => there
    refine .sets (.call (.cons (.read (by looks)) (.cons (.same fun _ _ => by simp only [does]; rfl) .nil)) (by rfl) (item_replies 1 there) Telling.endures) ?_ Telling.endures
    refine .sets (one := .term (Wording.call (bound .equal) (x.next (Wording.call other Wording.m Wording.n)) Wording.n)) (by yields) ?_ Telling.endures
    refine .sets (.keeps (by looks)) ?_ Telling.endures
    refine .sets (.keeps (by looks)) ?_ Telling.endures
    refine .last (.of (.terms ?_))
    yields
  | difference =>
    refine .arm (by looks) (by rfl) ?_
    cases ints with
    | false => exact .sets (.call (.cons (.call (.cons (.missing (.read (by looks)) fun _ of => of.integers rfl) .nil) (by rfl) integers_refused Telling.endures) .nil) (by rfl) never_replies Telling.endures) .never Telling.endures
    | true =>
    obtain rfl := is (fun _ => rfl) nofun
    refine .sets (.call (.cons (.call (.cons (.linked (.read (by looks)) fun _ of => (of.integers rfl).1) .nil) (by rfl) integers_here Telling.endures) .nil) (by rfl) integers_placed Telling.endures) ?_ Telling.endures
    refine .sets (.keeps (by looks)) ?_ Telling.endures
    refine .last (.of (.terms ?_))
    yields
  | _ =>
    obtain rfl := is nofun nofun
    refine .arm (by looks) (by rfl) (.of (.terms ?_))
    yields
rests_on successor_not_zero_replies
rests_on shortcut_statements_replies
rests_on numbers_here
rests_on numbers_placed
rests_on numbers_equal_replies
rests_on truth_split_replies
rests_on call_replies
rests_on next_replies
rests_on truth_replies
rests_on equation_replies
rests_on TYPE_LEVEL_replies
rests_on first_replies
rests_on Yields.which
end Language.Kernel
