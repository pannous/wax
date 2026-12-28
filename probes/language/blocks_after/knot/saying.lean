/- What a form gives, said by what its variables hold: rules by which a function that puts a value together is followed as it is written. The calls inside may fail. -/
import denoting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- Something said of a value among objects, that more objects do not change. -/
structure Tale where
  holds : List Object → Value → Prop
  lasts : Lasts holds
namespace Tale
/-- it is this term -/
def term (t : Term) : Tale := ⟨(Held · t), lasts_term⟩
def terms (all : List Term) : Tale := ⟨(AllHeld · all), lasts_terms⟩
/-- it is this value -/
def same (value : Value) : Tale := ⟨fun _ is => is = value, lasts_same⟩
end Tale
/-- What is known of variables. -/
abbrev Known := List (String × Tale)
/-- The variables are these, each as is known. -/
def Known.Of (known : Known) (locals : List (String × Value)) (objects : List Object) : Prop := ∀ name, match known.lookup name with
  | some fact => ∃ value, locals.lookup name = some value ∧ fact.holds objects value
  | none => locals.lookup name = none
theorem Known.Of.read {known : Known} {locals : List (String × Value)} {objects : List Object} {name : String} {fact : Tale} (h : known.Of locals objects) (is : known.lookup name = some fact) : ∃ value, locals.lookup name = some value ∧ fact.holds objects value := by
  have := h name; rwa [is] at this
theorem Known.Of.seen {known : Known} {locals : List (String × Value)} {objects others : List Object} (h : known.Of locals objects) (sees : Sees objects others) : known.Of locals others := fun name => by
  have := h name
  split at this
  · obtain ⟨value, at_, is⟩ := this; exact ⟨value, at_, Tale.lasts _ sees is⟩
  · exact this
/-- These values are as told, one by one. -/
def Fitting : List Tale → List Object → List Value → Prop
  | [], _, [] => True
  | fact :: told, objects, value :: values => fact.holds objects value ∧ Fitting told objects values
  | _, _, _ => False
theorem Fitting.long : ∀ {told : List Tale} {objects : List Object} {values : List Value}, Fitting told objects values → told.length = values.length
  | [], _, [], _ => rfl
  | _ :: _, _, _ :: _, h => congrArg (· + 1) (Fitting.long h.2)
theorem lookup_dropped {α : Type} {name other : String} (h : name ≠ other) : ∀ all : List (String × α), (all.filter (·.1 != other)).lookup name = all.lookup name
  | [] => rfl
  | (key, value) :: all => by
    have before := lookup_dropped h all
    by_cases same : key = other
    · subst same
      have apart : (name == key) = false := by simpa using h
      simp [List.filter, List.lookup, apart, before]
    · have stays : (key != other) = true := by simpa using same
      by_cases is : name = key
      · subst is; simp [List.filter, stays, List.lookup]
      · have apart : (name == key) = false := by simpa using is
        simp [List.filter, stays, List.lookup, apart, before]
theorem Known.Of.write {known : Known} {s : State} {objects : List Object} {name : String} {fact : Tale} {value : Value} (h : known.Of s.locals objects) (is : fact.holds objects value) : Known.Of ((name, fact) :: known) (s.write name value).locals objects := fun other => by
  show match ((name, fact) :: known).lookup other with | some fact => ∃ x, (replaced name value s.locals).lookup other = some x ∧ _ | none => _
  by_cases same : other = name
  · subst same; simpa [replaced, List.lookup] using is
  · have := h other
    have apart : (other == name) = false := by simpa using same
    simp only [State.write, replaced, List.lookup_cons, apart, lookup_dropped same]
    exact this
/-- What a function is called with. -/
theorem Known.Of.enter {captured : Known} {held : List (String × Value)} {objects : List Object} (h : captured.Of held objects) : ∀ {names : List String} {told : List Tale} {values : List Value}, Fitting told objects values → names.length = told.length → Known.Of (captured ++ names.zip told) (held ++ names.zip values) objects := by
  intro names told values fits long name
  have first := h name
  have rest : ∀ {names : List String} {told : List Tale} {values : List Value}, Fitting told objects values → names.length = told.length → match (names.zip told).lookup name with
      | some fact => ∃ value, (names.zip values).lookup name = some value ∧ fact.holds objects value
      | none => (names.zip values).lookup name = none := by
    intro names
    induction names with
    | nil => intros; simp [List.lookup]
    | cons key names before =>
      intro told values fits long
      match told, values, fits with
      | fact :: told, value :: values, fits =>
        by_cases same : name = key
        · subst same; simpa [List.lookup] using fits.1
        · have := before fits.2 (by simpa using long)
          have apart : (name == key) = false := by simpa using same
          simp only [List.zip_cons_cons, List.lookup_cons, apart]
          exact this
  rw [List.lookup_append, List.lookup_append]
  split at first
  · next at_ => obtain ⟨value, is, holds⟩ := first; rw [at_, is]; exact ⟨value, rfl, holds⟩
  · next at_ => rw [at_, first]; simpa using rest fits long
/-- What a function keeps of the variables where it is written. -/
def Known.pick (known : Known) (names : List String) : Option Known := names.mapM fun name => (known.lookup name).map (name, ·)
theorem Known.Of.pick {known : Known} {locals : List (String × Value)} {objects : List Object} (h : known.Of locals objects) : ∀ {names : List String} {kept : Known}, known.pick names = some kept → ∃ values, names.mapM (locals.lookup ·) = some values ∧ kept.Of (names.zip values) objects
  | [], kept, is => by cases is; exact ⟨[], rfl, fun _ => rfl⟩
  | name :: names, kept, is => by
    simp only [Known.pick, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at is
    obtain ⟨_, ⟨fact, at_, rfl⟩, rest, is, same⟩ := is
    cases same
    obtain ⟨value, read, holds⟩ := h.read at_
    obtain ⟨values, all, kept⟩ := h.pick is
    refine ⟨value :: values, by simp [read, all], fun other => ?_⟩
    by_cases same : other = name
    · subst same; simpa [List.lookup] using holds
    · have := kept other
      have apart : (other == name) = false := by simpa using same
      simp only [List.zip_cons_cons, List.lookup_cons, apart]
      exact this
/-- it is this function, which keeps what is known here -/
def Tale.closure (key : String) (kept : Known) : Tale := ⟨fun objects value => ∃ held, value = .function key held ∧ kept.Of held objects, fun sees ⟨held, is, of⟩ => ⟨held, is, of.seen sees⟩⟩

/-- What holds of a state throughout: its hidden objects are old, and more objects or other variables change nothing of it. -/
structure Endures (own : Nat → Bool) (base : State → Prop) : Prop where
  old : ∀ {s}, base s → Old own s.objects
  later : ∀ {s} more locals, base s → base { s.plus more with locals }
variable {own : Nat → Bool} {base : State → Prop} {known : Known} {form : Form} {forms : List Form} {fact : Tale} {told : List Tale} {key name : String}

/-- Where the variables are so, the form gives such a value. -/
def Yields (own : Nat → Bool) (base : State → Prop) (known : Known) (form : Form) (fact : Tale) : Prop := ∀ s, base s → known.Of s.locals (hide own s.objects) → Puts exported own s form fact.holds
def YieldsAll (own : Nat → Bool) (base : State → Prop) (known : Known) (forms : List Form) (told : List Tale) : Prop := ∀ s, base s → known.Of s.locals (hide own s.objects) → AllPut exported own s forms (Fitting told)
/-- The same of a body, which sets variables of its own. -/
def Works (own : Nat → Bool) (base : State → Prop) (known : Known) (form : Form) (fact : Tale) : Prop := ∀ s, base s → known.Of s.locals (hide own s.objects) → Builds exported own s form fact.holds
/-- A function called with values so told gives such a value. -/
def Replies (own : Nat → Bool) (base : State → Prop) (key : String) (told : List Tale) (fact : Tale) (kept : Known := []) : Prop := ∀ s values held, base s → kept.Of held (hide own s.objects) → Fitting told (hide own s.objects) values → Calls exported key values s (Adds own s fact.holds) held

theorem Known.none : Known.Of [] [] objects := fun _ => rfl
theorem YieldsAll.nil : YieldsAll own base known [] [] := fun _ _ _ more next post easy goes => AllPut.nil (own := own) more next post easy fun values new is => goes values new (by subst is; trivial)
theorem YieldsAll.cons (one : Yields own base known form fact) (rest : YieldsAll own base known forms told) : YieldsAll own base known (form :: forms) (fact :: told) := fun s of is more next post easy goes =>
  AllPut.cons (one s of is) fact.lasts (rest s of is) more next post easy fun values new is => goes values new (by obtain ⟨x, others, rfl, one, rest⟩ := is; exact ⟨one, rest⟩)
theorem Yields.read (is : known.lookup name = some fact) : Yields own base known (.name name) fact := fun _ _ of => let ⟨_, at_, holds⟩ := of.read is; .read at_ holds fact.lasts
theorem Yields.same {value : Value} (is : ∀ s post, does exported form s post ↔ post (.value value) s) : Yields own base known form (.same value) := fun _ _ _ => .at_once (fun more post => is _ post) rfl lasts_same
theorem Yields.call (all : YieldsAll own base known forms told) (open_ : exported.refuses key = false) (answers : Replies own base key told fact) (lasting : Endures own base) : Yields own base known (.call key forms) fact := fun s of is =>
  .call (all s of is) open_ fun more values fits => answers _ _ _ (lasting.later more s.locals of) Known.none fits
theorem Yields.apply {kept : Known} (reads : known.lookup name = some (.closure key kept)) (all : YieldsAll own base known forms told) (answers : Replies own base key told fact kept) (lasting : Endures own base) : Yields own base known (.apply (.name name) forms) fact := fun s of is =>
  let ⟨_, at_, held, same, kept⟩ := is.read reads
  .apply (same ▸ at_) (all s of is) fun more values fits => answers _ _ _ (lasting.later more s.locals of) (kept.seen (hides_more more)) fits
theorem Yields.keeps {names : List String} {kept : Known} (picks : known.pick names = some kept) : Yields own base known (.function key names) (.closure key kept) := fun s of is => by
  obtain ⟨values, read, kept⟩ := is.pick picks
  refine .at_once (value := .function key (names.zip values)) (fun more post => ?_) ⟨_, rfl, kept⟩ (Tale.lasts _)
  have : names.mapM (s.plus more).read = some values := read
  simp only [does, this, There]
/-- A field of what a form gives. -/
theorem Yields.field {field : String} {one : Tale} (subject : Yields own base known form one) (lasting : Endures own base) (has : ∀ s value, base s → one.holds (hide own s.objects) value → ∃ part, s.part field value = some part ∧ fact.holds (hide own s.objects) part) :
    Yields own base known (.get form field) fact := fun s of is more post easy goes => by
  simp only [does]
  refine subject s of is more _ (Post.onValue_easy easy) fun value new holds => ?_
  obtain ⟨part, at_, holds⟩ := has _ value (lasting.later (more ++ new) s.locals of) holds
  have at_ : (s.plus (more ++ new)).part field value = some part := at_
  simp only [Post.onValue, at_, There]
  exact goes part new holds
/-- A case of an enum with its parts. -/
theorem Yields.case {word : String} (all : YieldsAll own base known forms told) (makes : ∀ objects values, Fitting told objects values → fact.holds objects (.case word values)) : Yields own base known (.case word forms) fact := fun s of is more post easy goes => by
  simp only [does]
  exact all s of is more _ post easy fun values new fits => goes _ new (makes _ _ fits)
/-- A list written out. -/
theorem Yields.listed (all : YieldsAll own base known forms told) (lasting : Endures own base) (makes : ∀ objects address values, objects[address]? = some (.list values) → Fitting told objects values → fact.holds objects (.object address)) : Yields own base known (.listed forms) fact := fun s of is more post easy goes => by
  simp only [does]
  refine all s of is more _ post easy fun values new are => ?_
  have place : hide own (s.objects ++ (more ++ new) ++ [.list values]) = hide own (s.objects ++ (more ++ new)) ++ [.list values] :=
    hide_more fun address is => by have := lasting.old of _ is; simp only [List.length_append]; omega
  have := goes (.object (s.plus (more ++ new)).objects.length) (new ++ [.list values]) ?_
  · simpa [State.plus, List.append_assoc] using this
  · simp only [State.plus] at are ⊢
    rw [show s.objects ++ (more ++ (new ++ [.list values])) = s.objects ++ (more ++ new) ++ [.list values] by simp, place]
    refine makes _ _ values (by simp [hide]) ?_
    have fit : ∀ {told : List Tale} {values' : List Value}, Fitting told (hide own (s.objects ++ (more ++ new))) values' → Fitting told (hide own (s.objects ++ (more ++ new)) ++ [.list values]) values' := by
      intro told
      induction told with
      | nil => intro values' h; cases values' <;> exact h
      | cons fact told before => intro values' h; cases values' with
        | nil => exact h
        | cons value values' => exact ⟨fact.lasts (Sees.more _) h.1, before h.2⟩
    exact fit are
theorem Yields.chosen {condition yes no : Form} (is : Yields own base known condition (.same (.truth true))) (gives : Yields own base known yes fact) : Yields own base known (.choose condition yes no) fact := fun s of at_ more post easy goes => by
  simp only [does]
  refine is s of at_ more _ (Post.onValue_easy easy) fun value new same => ?_
  cases same
  simp only [Post.onValue]
  refine ⟨fun _ => ?_, nofun⟩
  exact gives s of at_ (more ++ new) post easy fun value new' holds => by
    have := goes value (new ++ new')
    rw [List.append_assoc] at holds ⊢; exact this holds
theorem Yields.refused {condition yes no : Form} (is : Yields own base known condition (.same (.truth false))) (gives : Yields own base known no fact) : Yields own base known (.choose condition yes no) fact := fun s of at_ more post easy goes => by
  simp only [does]
  refine is s of at_ more _ (Post.onValue_easy easy) fun value new same => ?_
  cases same
  simp only [Post.onValue]
  refine ⟨nofun, fun _ => ?_⟩
  exact gives s of at_ (more ++ new) post easy fun value new' holds => by
    have := goes value (new ++ new')
    rw [List.append_assoc] at holds ⊢; exact this holds
theorem Works.of (h : Yields own base known form fact) : Works own base known form fact := fun s of is => (h s of is).body
theorem Works.last (h : Works own base known form fact) : Works own base known (.block [form]) fact := fun s of is => (h s of is).last
theorem Works.sets {value : Form} {one : Tale} (first : Yields own base known value one) (rest : Works own base ((name, one) :: known) (.block (form :: forms)) fact) (lasting : Endures own base) : Works own base known (.block (.set name value :: form :: forms)) fact := fun s of is =>
  .sets (first s of is) fun more item holds => rest _ (lasting.later more _ of) ((is.seen (hides_more more)).write holds)
theorem first_does {value : Value} {state : State} {post : Post} {result : Form} : ∀ {patterns results}, chosen patterns results value = some ([], result) → does exported result state post → doesFirst exported patterns results value state post
  | pattern :: patterns, one :: results, is, h => by
    simp only [chosen] at is
    simp only [doesFirst]
    split at is
    · next at_ => cases is; rw [at_]; exact h
    · next at_ => rw [at_]; exact first_does is h
/-- The arm of a known case. -/
theorem Works.arm {patterns : List Pattern} {results : List Form} {value : Value} {result : Form} (is : known.lookup name = some (.same value)) (arm : chosen patterns results value = some ([], result)) (gives : Works own base known result fact) : Works own base known (.fits (.name name) patterns results) fact := fun s of at_ more post easy goes => by
  obtain ⟨other, read, same⟩ := at_.read is
  have same : other = value := same
  have read : (s.plus more).read name = some value := same ▸ read
  simp only [does, read, There, Post.onValue]
  exact first_does arm (gives s of at_ more post easy goes)
/-- A function from its body. -/
theorem Replies.answers {kept : Known} {function : Function} (is : exported.function key = some function) (long : function.parameters.length = told.length) (body : Works own base (kept ++ function.parameters.zip told) function.body fact) (lasting : Endures own base) : Replies own base key told fact kept := fun s values held of keeps fits =>
  Builds.meets is (long.trans fits.long) (body _ (by simpa [State.plus] using lasting.later (s := s) [] (held ++ function.parameters.zip values) of) (keeps.enter fits long))
/-- A maker known to give such a value answers so. -/
theorem Replies.of_maker (makes : ∀ s values, Fitting told s.objects values → Calls exported key values s (New s fact.holds)) (lasting : Endures own base) : Replies own base key told fact := fun s values held of keeps fits => by
  have : held = [] := by
    cases held with
    | nil => rfl
    | cons one held => have := keeps one.1; simp [List.lookup] at this
  subst this
  exact among_adds (makes (s.hiding own) values fits) fact.lasts (lasting.old of)
rests_on Replies.answers
rests_on Yields.listed
rests_on Yields.apply
rests_on Works.arm
/-- One that gives a value already there. -/
theorem Replies.still (gives : ∀ s, base s → ∀ values, Fitting told (hide own s.objects) values → Calls exported key values s (Right fun value after => after = s ∧ fact.holds (hide own s.objects) value)) : Replies own base key told fact := fun s values held of keeps fits => by
  have : held = [] := by
    cases held with
    | nil => rfl
    | cons one held => have := keeps one.1; simp [List.lookup] at this
  subst this
  exact (gives s of values fits).rightly fun value after ⟨same, is⟩ => ⟨[], by simp [same], by rw [same]; exact is⟩
rests_on Replies.of_maker
rests_on Replies.still
end Language.Kernel
