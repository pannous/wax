/- Forms that only put a value together: which it is, whatever the state has beside, told with some of the older objects hidden. The calls inside may fail. -/
import followed
import opened
import changing
import new_lists
import recursors_all
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {program : Program} {own : Nat → Bool} {s : State} {t : Term} {form : Form} {forms : List Form} {key : String} {held : List (String × Value)} {values : List Value}
  {holds : List Object → Value → Prop} {told : List Object → List Value → Prop}

/-- The same state with more objects. -/
def _root_.Language.Forms.State.plus (s : State) (more : List Object) : State := { s with objects := s.objects ++ more }
theorem State.plus_plus (s : State) (one two : List Object) : (s.plus one).plus two = s.plus (one ++ two) := by simp [State.plus]
theorem State.plus_none (s : State) : s.plus [] = s := by simp [State.plus]
/-- What holds of a value still does beside more objects. -/
def Lasts (holds : List Object → Value → Prop) : Prop := ∀ {objects others value}, Sees objects others → holds objects value → holds others value
theorem lasts_term : Lasts (Held · t) := fun sees h => h.seen sees
theorem lasts_terms {terms : List Term} : Lasts (AllHeld · terms) := fun sees h => h.seen sees
theorem lasts_same {value : Value} : Lasts fun _ is => is = value := fun _ h => h
theorem hides_more {objects : List Object} (more : List Object) : Sees (hide own objects) (hide own (objects ++ more)) := hide_kept (Sees.more more)
/-- In every state with these variables and at least these objects the form gives a value of which this holds, or fails. -/
def Puts (program : Program) (own : Nat → Bool) (s : State) (form : Form) (holds : List Object → Value → Prop) : Prop := ∀ more (post : Post), post.easy →
  (∀ value new, holds (hide own (s.plus (more ++ new)).objects) value → post (.value value) (s.plus (more ++ new))) → does program form (s.plus more) post
def AllPut (program : Program) (own : Nat → Bool) (s : State) (forms : List Form) (told : List Object → List Value → Prop) : Prop := ∀ more (next : List Value → State → Prop) (post : Post), post.easy →
  (∀ values new, told (hide own (s.plus (more ++ new)).objects) values → next values (s.plus (more ++ new))) → doesAll program forms (s.plus more) next post
/-- The same of a function's body, whose variables are its own. -/
def Builds (program : Program) (own : Nat → Bool) (s : State) (form : Form) (holds : List Object → Value → Prop) : Prop := ∀ more (post : Post), post.easy →
  (∀ value new locals, holds (hide own (s.plus (more ++ new)).objects) value → post (.value value) { s.plus (more ++ new) with locals }) → does program form (s.plus more) post
/-- The form gives this term. -/
abbrev Denotes (program : Program) (own : Nat → Bool) (s : State) (form : Form) (t : Term) : Prop := Puts program own s form (Held · t)
/-- What a form gives at once. -/
theorem Puts.at_once {value : Value} (is : ∀ more post, does program form (s.plus more) post ↔ post (.value value) (s.plus more)) (is_so : holds (hide own s.objects) value) (lasts : Lasts holds) : Puts program own s form holds := fun more post _ goes =>
  (is more post).mpr (by simpa using goes value [] (by simpa [State.plus] using lasts (hides_more more) is_so))
/-- A variable is read. -/
theorem Puts.read {name : String} {value : Value} (is : s.read name = some value) (is_so : holds (hide own s.objects) value) (lasts : Lasts holds) : Puts program own s (.name name) holds :=
  .at_once (fun more post => by have : (s.plus more).read name = some value := is; simp only [does, this, There]) is_so lasts
/-- A field of a record a variable holds. -/
theorem Puts.field {name field word : String} {address : Nat} {fields : List (String × Value)} {value : Value} (is : s.read name = some (.object address)) (there : s.objects[address]? = some (.record word fields)) (at_ : fields.lookup field = some value)
    (is_so : holds (hide own s.objects) value) (lasts : Lasts holds) : Puts program own s (.get (.name name) field) holds :=
  .at_once (fun more post => by
    have one : (s.plus more).read name = some (.object address) := is
    have two : (s.plus more).part field (.object address) = some value := by
      have : (s.plus more).objects[address]? = some (.record word fields) := Sees.more more there (by nofun)
      simp [State.part, this, Object.fields, at_]
    simp only [does, one, There, Post.onValue, two]) is_so lasts
theorem AllPut.nil : AllPut program own s [] fun _ values => values = [] := fun more next post _ goes => by
  simp only [doesAll]; simpa using goes [] [] rfl
theorem AllPut.cons (one : Puts program own s form holds) (lasts : Lasts holds) (rest : AllPut program own s forms told) :
    AllPut program own s (form :: forms) fun objects values => ∃ x others, values = x :: others ∧ holds objects x ∧ told objects others := fun more next post easy goes => by
  simp only [doesAll]
  refine one more _ (Post.onValue_easy easy) fun value new is => ?_
  refine rest (more ++ new) _ post easy fun values new' are => ?_
  rw [List.append_assoc] at are ⊢
  exact goes _ _ ⟨value, values, rfl, by have := lasts (hides_more new') is; simpa [State.plus, List.append_assoc] using this, are⟩
/-- Goes on after a call, in whichever program. -/
theorem Calls.on {state : State} {gives : Value → State → Prop} {post : Post} (h : Calls program key values state (Right gives) held) (easy : post.easy) (goes : ∀ value after, gives value after → post (.value value) after) :
    Calls program key values state post held := by
  refine h.then fun outcome after is => ?_
  cases outcome <;> first | exact goes _ _ is | exact easy _ _ trivial | exact is.elim
/-- A call of a function that makes such a value of these. -/
theorem Puts.call (all : AllPut program own s forms told) (open_ : program.refuses key = false)
    (calls : ∀ more values, told (hide own (s.plus more).objects) values → Calls program key values (s.plus more) (Adds own (s.plus more) holds)) : Puts program own s (.call key forms) holds := fun more post easy goes => by
  simp only [does, open_]
  refine all more _ post easy fun values new are => ?_
  refine Calls.on (calls _ values are) easy fun value after is => ?_
  obtain ⟨new', rfl, is⟩ := is
  have := goes value (new ++ new')
  simp only [State.plus, List.append_assoc] at this is ⊢
  exact this is
/-- A variable that is a function, called. -/
theorem Puts.apply {name : String} (read : s.read name = some (.function key held)) (all : AllPut program own s forms told)
    (calls : ∀ more values, told (hide own (s.plus more).objects) values → Calls program key values (s.plus more) (Adds own (s.plus more) holds) held) : Puts program own s (.apply (.name name) forms) holds := fun more post easy goes => by
  have : (s.plus more).read name = some (.function key held) := read
  simp only [does, this, There, Post.onValue]
  refine all more _ post easy fun values new are => ⟨key, held, rfl, ?_⟩
  refine Calls.on (calls _ values are) easy fun value after is => ?_
  obtain ⟨new', rfl, is⟩ := is
  have := goes value (new ++ new')
  simp only [State.plus, List.append_assoc] at this is ⊢
  exact this is
/-- These values are these terms, one by one. -/
def TermsAre (objects : List Object) (terms : List Term) (values : List Value) : Prop := values.length = terms.length ∧ ∀ (place : Nat) term, terms[place]? = some term → ∃ item, values[place]? = some item ∧ Held objects term item
/-- Terms put together one after the other. -/
theorem AllPut.none : AllPut program own s [] (TermsAre · []) := fun more next post easy goes => AllPut.nil (own := own) more next post easy fun values new is => goes values new (by subst is; exact ⟨rfl, by simp⟩)
theorem AllPut.next {terms : List Term} (one : Denotes program own s form t) (rest : AllPut program own s forms (TermsAre · terms)) : AllPut program own s (form :: forms) (TermsAre · (t :: terms)) := fun more next post easy goes =>
  AllPut.cons one lasts_term rest more next post easy fun values new is => goes values new (by
    obtain ⟨x, others, rfl, one, long, rest⟩ := is
    refine ⟨by simpa using long, fun place t' at_ => ?_⟩
    cases place with
    | zero => cases at_; exact ⟨x, rfl, one⟩
    | succ place => exact rest place t' at_)
theorem Puts.listed {items : List Form} {terms : List Term} (all : AllPut program own s items (TermsAre · terms)) (old : Old own s.objects) : Puts program own s (.listed items) (AllHeld · terms) := fun more post easy goes => by
  simp only [does]
  refine all more _ post easy fun values new are => ?_
  have place : hide own (s.objects ++ (more ++ new) ++ [.list values]) = hide own (s.objects ++ (more ++ new)) ++ [.list values] :=
    hide_more fun address is => by have := old _ is; simp only [List.length_append]; omega
  have := goes (.object (s.plus (more ++ new)).objects.length) (new ++ [.list values]) ?_
  · simpa [State.plus, List.append_assoc] using this
  · have sees : Sees (hide own (s.objects ++ (more ++ new))) (hide own (s.objects ++ (more ++ new)) ++ [.list values]) := Sees.more _
    simp only [State.plus] at are ⊢
    rw [show s.objects ++ (more ++ (new ++ [.list values])) = s.objects ++ (more ++ new) ++ [.list values] by simp, place]
    refine ⟨_, values, rfl, by simp [hide], are.1, fun place term at_ => ?_⟩
    obtain ⟨item, is, one⟩ := are.2 place term at_
    exact ⟨item, is, one.seen sees⟩

theorem Puts.body (h : Puts program own s form holds) : Builds program own s form holds := fun more post easy goes => h more post easy fun value new is => goes value new s.locals is
/-- A body's last form. -/
theorem Builds.last (h : Builds program own s form holds) : Builds program own s (.block [form]) holds := fun more post easy goes => by
  simp only [does, doesAll]
  exact h more _ (Post.onValue_easy easy) fun value new locals is => goes value new locals is
/-- A variable set, and what follows. -/
theorem Builds.sets {name : String} {value : Form} {one : List Object → Value → Prop} (first : Puts program own s value one)
    (rest : ∀ more item, one (hide own (s.plus more).objects) item → Builds program own ((s.plus more).write name item) (.block (form :: forms)) holds) : Builds program own s (.block (.set name value :: form :: forms)) holds := fun more post easy goes => by
  simp only [does, doesAll]
  refine first more _ (Post.onValue_easy (Post.onValue_easy easy)) fun item new is => ?_
  have := rest _ item is [] post easy fun value' new' locals is' => by
    have := goes value' (new ++ new') locals
    simp only [State.plus, State.write, List.nil_append, List.append_assoc] at this is' ⊢
    exact this is'
  rw [State.plus_none] at this
  simp only [does, doesAll] at this
  exact this
/-- A function from its body. -/
theorem Builds.meets [Language.Forms.Whole program] {function : Function} (known : program.function key = some function) (fits : function.parameters.length = values.length)
    (h : Builds program own { s with locals := held ++ function.parameters.zip values } function.body holds) : Calls program key values s (Adds own s holds) held := by
  refine Calls.of_does known fits ?_
  have same : (fun outcome after => called outcome ≠ .deeper ∧ Adds own s holds (called outcome) { after with locals := s.locals }) = Ending (fun value after => ∃ more, after = { s with objects := s.objects ++ more } ∧ holds (hide own after.objects) value) s.locals := by
    funext outcome after; cases outcome <;> simp [called, Adds, Right, Ending]
  rw [same]
  have := h [] (Ending (fun value after => ∃ more, after = { s with objects := s.objects ++ more } ∧ holds (hide own after.objects) value) s.locals) (Ending.easy _ _) fun value new locals is => ⟨new, by simp [State.plus], is⟩
  rwa [State.plus_none] at this
/-- The same of one of the checker's functions that may refuse or go on for ever. -/
theorem Builds.follows {depth : Nat} {function : Function} (inside : endless.contains key = true) (known : exported.function key = some function) (fits : function.parameters.length = values.length)
    (h : ∀ before, Builds (checking before) own { s with locals := held ++ function.parameters.zip values } function.body holds) : Calls (checking depth) key values s (Adds own s holds) held :=
  Calls.right inside known fits fun before _ => by
    have := h before [] (Ending (fun value after => ∃ more, after = { s with objects := s.objects ++ more } ∧ holds (hide own after.objects) value) s.locals) (Ending.easy _ _) fun value new locals is => ⟨new, by simp [State.plus], is⟩
    rwa [State.plus_none] at this
/-- What a maker makes, told with older objects hidden. -/
theorem _root_.Language.Kernel.among_adds (makes : Calls exported key values (s.hiding own) (New (s.hiding own) holds) held) (lasts : Lasts holds) (old : Old own s.objects) : Calls exported key values s (Adds own s holds) held :=
  Calls.adds (Calls.among (places := own) makes (fun sees is => lasts sees is) old)
rests_on Puts.call
rests_on Puts.listed
rests_on Builds.meets
rests_on Builds.follows
end Language.Kernel
