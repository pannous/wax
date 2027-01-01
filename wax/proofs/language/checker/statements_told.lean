/- What `shortcut_statements` writes in an enrolled environment are the equations of its world: over its counts, its truths, its
   equality, its ints and the functions bound before. Where a word is missing it writes nothing. -/
import statements_made
import licensing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ### What a term's value says is one term -/

theorem Level.held_only : ∀ {one other : Level}, one.held = other.held → one = other := by
  intro one
  induction one with
  | zero | parameter => intro other h; cases other <;> simp_all [Level.held]
  | successor _ ih => intro other h; cases other <;> simp [Level.held] at h ⊢; exact ih h
  | max _ _ ih jh | imax _ _ ih jh => intro other h; cases other <;> simp [Level.held] at h ⊢; exact ⟨ih h.1, jh h.2⟩
theorem Named.only {objects : List Object} {one other : Int} {value : Value} (h : Named objects one value) (g : Named objects other value) : one = other := by
  obtain ⟨a, _, _, _, _, is, there, _⟩ := h
  obtain ⟨b, _, _, _, _, is', there', _⟩ := g
  cases is.symm.trans is'
  have alike := there.symm.trans there'
  simp only [Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, Value.case.injEq, Value.int.injEq] at alike
  simp [alike]
theorem listed_only {objects : List Object} {list : Nat} {one other : List Value} (h : objects[list]? = some (.list one)) (g : objects[list]? = some (.list other)) : one = other := by
  cases h.symm.trans g; rfl
theorem mapped_only {α β : Type} {f : α → β} (only : ∀ {a b}, f a = f b → a = b) : ∀ {one other : List α}, one.map f = other.map f → one = other
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by simp only [List.map_cons, List.cons.injEq] at h; rw [only h.1, mapped_only only h.2]
theorem Held.only {objects : List Object} : ∀ {one other : Term} {value : Value}, Held objects one value → Held objects other value → one = other := by
  intro one
  induction one with
  | _ =>
    intro other value h g
    obtain ⟨address, shape, hash, rfl, there, h⟩ := Held.is.mp h
    obtain ⟨_, shape', hash', is, there', g⟩ := Held.is.mp g
    cases is
    have alike := there.symm.trans there'
    simp only [Term.object, Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq] at alike
    obtain rfl := alike.2.1.2
    cases other <;> simp only [Shaped] at h g <;> first
      | grind [Level.held_only, Named.only]
      | (obtain ⟨_, _, one_is, one_there⟩ := h; obtain ⟨_, _, other_is, other_there⟩ := g; cases one_is.symm.trans other_is
         rw [mapped_only Level.held_only (listed_only one_there other_there)])
      | (obtain ⟨_, _, one_is, one_there, one_listed⟩ := h; obtain ⟨_, _, other_is, other_there, other_listed⟩ := g; cases one_is.symm.trans other_is
         cases one_there.symm.trans other_there
         rw [mapped_only (fun h => Value.int.inj h) (listed_only one_listed other_listed)])
rests_on Held.only
theorem AllHeld.only {objects : List Object} {one other : List Term} {value : Value} (h : AllHeld objects one value) (g : AllHeld objects other value) : one = other := by
  obtain ⟨a, items, is, there, long, each⟩ := h
  obtain ⟨b, items', is', there', long', each'⟩ := g
  cases is.symm.trans is'
  cases there.symm.trans there'
  refine List.ext_getElem? fun place => ?_
  cases at_ : one[place]? with
  | none => exact (List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp at_; omega)).symm
  | some term =>
    have inside := (List.getElem?_eq_some_iff.mp at_).1
    have here : other[place]? = some other[place] := List.getElem?_eq_getElem (by omega)
    obtain ⟨item, item_at, held⟩ := each place _ at_
    obtain ⟨item', item_at', held'⟩ := each' place _ here
    cases item_at.symm.trans item_at'
    rw [here, held.only held']

/-! ### The functions an equation names -/

theorem Term.enclosed_named {id : Int} : ∀ {term : Term} {depth : Nat}, (term.enclosed id false depth).named = term.named := by
  intro term
  induction term with
  | free held => intro depth; simp only [Term.enclosed]; split <;> rfl
  | constant held => intro depth; simp only [Term.enclosed]; split <;> simp_all [Term.named]
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro depth; simp only [Term.enclosed, Term.named, ih, jh]
  | letIn _ _ _ ih jh kh => intro depth; simp only [Term.enclosed, Term.named, ih, jh, kh]
  | projection _ _ _ ih => intro depth; exact ih
  | _ => intro depth; rfl
theorem Wording.every_names (x : Wording) {id : Int} {statement : Term} {part : Int × Nat} (h : part ∈ statement.named) : part ∈ (x.every id statement).named := by
  unfold Wording.every
  split
  · simp only [Term.named, List.mem_append, Term.enclosed_named]; exact .inr h
  · exact h
theorem Wording.equal_names (x : Wording) {type left right : Term} {part : Int × Nat} (h : part ∈ left.named ∨ part ∈ right.named) : part ∈ (x.equal type left right).named := by
  refine x.every_names (x.every_names ?_)
  simp only [Term.applied, List.foldl, Term.named, List.mem_append]
  exact h.elim (fun h => .inl (.inr h)) .inr
/-- The equations name the function they are written with. -/
theorem Wording.fixing_names (x : Wording) {known : Shortcut → Term} {f rest : Term} {kind one : Shortcut} {id : Int} (needs : one ∈ kind.needs) (is : known one = .constant id []) : ∃ statement ∈ x.fixing known f rest kind, (id, 0) ∈ statement.named := by
  cases kind <;> simp only [Shortcut.needs, List.mem_singleton, List.not_mem_nil] at needs <;> subst needs
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, x.equal_names (.inr (by simp [Wording.call, Term.named, is]))⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, x.equal_names (.inr (by simp [Wording.call, Term.named, is]))⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, x.equal_names (.inr (by simp [Wording.choice, Term.applied, Wording.call, Term.named, is]))⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, x.equal_names (.inr (by simp [Wording.choice, Term.applied, Wording.call, Term.named, is]))⟩
rests_on Wording.fixing_names
/-- No list of names has every id. -/
theorem unnamed (names : List (Int × Nat)) : ∃ id : Int, ∀ part ∈ names, part.1 < id := by
  induction names with
  | nil => exact ⟨0, by simp⟩
  | cons one names ih =>
    obtain ⟨id, below⟩ := ih
    refine ⟨max id (one.1 + 1), fun part among => ?_⟩
    rcases List.mem_cons.mp among with same | among
    · rw [same]; omega
    · have := below part among; omega

/-- What a call gives whatever is asked of it. -/
theorem Calls.every {ι : Type} [Nonempty ι] {key : String} {values : List Value} {state : State} {post : ι → Post} {held : List (String × Value)} (h : ∀ i, Calls exported key values state (post i) held) : Calls exported key values state (fun outcome after => ∀ i, post i outcome after) held := by
  by_cases far : FarCall exported key values state held
  · exact .inl far
  · obtain ⟨function, after, outcome, is, long, ends, near, -⟩ := (h (Classical.choice ‹_›)).resolve_left far
    refine .inr ⟨function, after, outcome, is, long, ends, near, fun i => ?_⟩
    obtain ⟨_, _, _, is', -, ends', -, holds⟩ := (h i).resolve_left far
    cases is.symm.trans is'
    obtain ⟨rfl, rfl⟩ := ends_once ends ends'
    exact holds
rests_on Calls.every
/-- What a value given tells tells more. -/
theorem Calls.tells {key : String} {values : List Value} {state : State} {gives tells : Value → State → Prop} {held : List (String × Value)} (h : Calls exported key values state (Right gives) held) (more : ∀ value after, gives value after → tells value after) : Calls exported key values state (Right tells) held :=
  h.then (by rintro (value | _ | _ | _) after is <;> first | exact more _ _ is | exact is)

/-! ### What the environment says -/

missing_word tells_numbers' "Numbers"
theorem numbers_refused (s : State) : Calls exported (key% "! (Numbers?) -> Numbers") [.nothing] s (Right fun _ _ => False) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(tells_numbers'_missing (.inl ⟨rfl, rfl⟩)).calls]
  ending raises _ (State.mk _ _ _ _)
  exact fun _ _ no => no.elim

theorem least {holds : Nat → Prop} : ∀ {n : Nat}, holds n → ∃ first, holds first ∧ ∀ before < first, ¬ holds before := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro h
    by_cases sooner : ∃ before < n, holds before
    · obtain ⟨before, less, holds_⟩ := sooner; exact ih before less holds_
    · exact ⟨n, h, fun before less is => sooner ⟨before, less, is⟩⟩
theorem Named.held {objects : List Object} {id : Int} {value : Value} (h : Named objects id value) : ∃ levels, Held objects (.constant id levels) value := by
  obtain ⟨address, name, list, hash, levels, rfl, there, listed⟩ := h
  exact ⟨levels, Held.is.mpr ⟨address, _, hash, rfl, there, name, list, rfl, listed⟩⟩
theorem Shortcut.named_only {one other : Shortcut} (h : one.named = other.named) : one = other := by
  cases one <;> cases other <;> first | rfl | exact absurd h (by decide)
/-- Either a function of the world is bound to the shortcut, and that is found, or none is, and then whichever is said to be found. -/
theorem Bounds.finds {world : World} {roll : List (Nat × Object)} {s : State} {own : Nat → Bool} {n : Nat} {value : Value} (h : Bounds world roll (hide own s.objects) value) (shows : Shows roll (hide own s.objects) s.objects)
    (is : s.part "shortcuts" (.object n) = some value) (one : Shortcut) : (∃ id levels, world.shortcut id one ∧ State.Finds s own n one (.constant id levels)) ∨ ∀ term, State.Finds s own n one term := by
  obtain ⟨address, items, rfl, there, each⟩ := h
  have records : ∀ item ∈ items, ∃ other function, BoundTo (hide own s.objects) other function item := fun item among =>
    let ⟨bound, function, statements, _, shortcut, is, record, _⟩ := each item among; ⟨shortcut, function, bound, statements, is, record⟩
  by_cases any : ∃ place : Nat, ∃ item function, items[place]? = some item ∧ BoundTo (hide own s.objects) one function item
  · obtain ⟨place, holds⟩ := any
    obtain ⟨place, ⟨item, function, item_at, is_⟩, before⟩ := least (holds := fun place => ∃ item function, items[place]? = some item ∧ BoundTo (hide own s.objects) one function item) holds
    obtain ⟨bound, function', statements, id, shortcut, rfl, record, named, -, known, -⟩ := each item (List.mem_of_getElem? item_at)
    obtain ⟨_, _, same, record'⟩ := _root_.id is_
    cases same
    have alike := record.symm.trans record'
    simp only [Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, Value.case.injEq] at alike
    obtain rfl := alike.2.1.2
    obtain rfl := Shortcut.named_only alike.2.2.1.2.1
    obtain ⟨levels, held⟩ := named.held
    refine .inl ⟨id, levels, known, address, items, is, there _ shows, records, fun place' item' other item_at' is' none => ?_⟩
    obtain rfl : place' = place := by
      rcases Nat.lt_trichotomy place' place with less | same | more
      · exact absurd ⟨item', other, item_at', is'⟩ (before place' less)
      · exact same
      · exact absurd is_ (none place more _ _ item_at)
    cases item_at.symm.trans item_at'
    obtain ⟨_, _, same, record''⟩ := is'
    cases same
    have alike := record.symm.trans record''
    simp only [Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq] at alike
    rw [← alike.2.1.2]
    exact held
  · exact .inr fun term => ⟨address, items, is, there _ shows, records, fun place item function item_at is' _ => absurd ⟨place, item, function, item_at, is'⟩ any⟩
rests_on Bounds.finds
/-- An enrolled environment tells what equations are written with, wherever it has counts. -/
theorem Enrolled.telling {world : World} {r : Roll} {s : State} (h : Enrolled world r s.objects) (constants : Constants (r.seen s.objects) s.globals) (kind : Shortcut) :
    s.part "numbers" (.object r.record) = some .nothing ∨ ∃ x : Wording, ∃ n l i ints, world.counting = some x.counting ∧ (∃ block, world.block x.equality = some block ∧ block.Equates x.equality) ∧ world.Chooses x.counting.no x.counting.yes x.split ∧
      (ints = true → world.signs = some (x.natural, x.negative)) ∧ (∀ one, (∃ id levels, world.shortcut id one ∧ State.Finds s r.own n one (.constant id levels)) ∨ ∀ term, State.Finds s r.own n one term) ∧
      ∀ known : Shortcut → Term, (∀ one ∈ kind.needs, State.Finds s r.own n one (known one)) → Telling x known r.own r.record n l i kind ints s := by
  obtain ⟨address, fields, log, items, is, environment, -, -, -, ⟨literals, numbers, quotients, literals_is, numbers_is, -, literal, number, -, integers, integers_is, some_, splits, together⟩, -⟩ := h.tells
  cases is
  have reads : ∀ field, s.part field (.object r.record) = fields.lookup field := fun field => part_is (environment _ Shows.rolled) s field rfl
  rcases number with ⟨rfl, -⟩ | ⟨counting, counted, ⟨n, words, shortcuts, truth, equality, rfl, there, number, zero, successor, yes, no, shortcuts_is, bounds, truth_is, equality_is, ⟨e_id, e_levels, block, rfl, blocks, equates⟩, truths⟩⟩
  · exact .inl (by rw [reads, numbers_is])
  have parts : ∀ field, s.part field (.object n) = words.lookup field := fun field => part_is (there _ Shows.rolled) s field rfl
  rcases literal with ⟨rfl, -⟩ | ⟨l, text, truth', split, yes', no', b, y, z, t, rfl, l_there, -, -, -, -, truths', -, -, split_id, split_levels, split_held, chooses⟩
  · exact absurd (together rfl) nofun
  have shows_ {field : String} {term : Term} (reads : Reads (r.seen s.objects) words field term) : State.Shows s r.own n field term := let ⟨value, at_, held⟩ := reads; ⟨value, by rw [parts, at_], held⟩
  obtain ⟨rfl, rfl⟩ : y = counting.yes ∧ z = counting.no := by have := truths.symm.trans truths'; simp only [Option.some.injEq, Prod.mk.injEq] at this; exact ⟨this.1.symm, this.2.symm⟩
  have split_at : s.part "split" (.object l) = some split := by rw [part_is (hide_sees l_there (by nofun)) s _ rfl]; rfl
  have old : Old r.own s.objects := fun address is => let ⟨p, among⟩ := Roll.own_is.mp is; h.inside p _ among
  have found := bounds.finds Shows.rolled (n := n) (by rw [parts, shortcuts_is])
  rcases some_ with ⟨rfl, -⟩ | ⟨i, rfl⟩
  · exact .inr ⟨⟨counting, truth, .bound 0, e_id, split_id, .bound 0, .bound 0⟩, n, l, 0, false, counted, ⟨block, blocks, equates⟩, chooses, nofun, found, fun known finds => ⟨old, constants, by rw [reads, numbers_is], shows_ number, shows_ zero, shows_ successor, shows_ yes, shows_ no, shows_ truth_is, ⟨_, shows_ equality_is⟩, by rw [reads, literals_is], ⟨_, _, split_at, split_held⟩, finds, fun _ => by rw [reads, integers_is]; rfl⟩⟩
  · obtain ⟨type, natural, negative, sum, minus, above, a, c, i_there, each, signs, natural_held, negative_held⟩ := splits i rfl
    obtain ⟨int, int_held⟩ := each type (by simp)
    have parts : ∀ field, s.part field (.object i) = _ := fun field => part_is (hide_sees i_there (by nofun)) s field rfl
    exact .inr ⟨⟨counting, truth, int, e_id, split_id, a, c⟩, n, l, i, true, counted, ⟨block, blocks, equates⟩, chooses, fun _ => signs, found, fun known finds => ⟨old, constants, by rw [reads, numbers_is], shows_ number, shows_ zero, shows_ successor, shows_ yes, shows_ no, shows_ truth_is, ⟨_, shows_ equality_is⟩, by rw [reads, literals_is], ⟨_, _, split_at, split_held⟩, finds,
      fun _ => ⟨by rw [reads, integers_is], ⟨_, parts _, int_held⟩, ⟨_, parts _, natural_held⟩, ⟨_, parts _, negative_held⟩⟩⟩⟩
rests_on Enrolled.telling

/-- What is written are the equations that fix the functions, in words of the world. -/
theorem shortcut_statements_told {world : World} {r : Roll} {s : State} (h : Enrolled world r s.objects) (constants : Constants (r.seen s.objects) s.globals) {kind : Shortcut} (apart : kind ≠ .remainder) {f rest : Term} {fs : List Term} {functions : Value}
    (held : AllHeld (r.seen s.objects) fs functions) (first : fs[0]? = some f) (second : kind = .divide → ∀ other, fs[1]? = some other → other = rest) :
    Calls exported (key% "shortcut_statements (Environment, Shortcut, list<Term>) -> list<Term>") [.object r.record, .case kind.named [], functions] s
      (Right fun value after => ∃ more, after = { s with objects := s.objects ++ more } ∧ ∃ x known, (kind = .divide → fs[1]? = some rest) ∧ Wording.Of x world known kind ∧ AllHeld (r.seen after.objects) (x.fixing known f rest kind) value) := by
  rcases h.telling constants kind with none | ⟨x, n, l, i, ints, counting, equality, split, signs, found, telling⟩
  · have reads : ∀ locals, (State.mk locals s.globals s.objects s.world).part "numbers" (.object r.record) = some .nothing := fun _ => none
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [reads]
    onward numbers_refused (State.mk _ _ _ _)
    exact fun _ _ no => no.elim
  obtain ⟨known, chosen⟩ : ∃ known : Shortcut → Term, ∀ one, (∃ id levels, known one = .constant id levels ∧ world.shortcut id one ∧ State.Finds s r.own n one (known one)) ∨ ∀ term, State.Finds s r.own n one term :=
    Classical.axiomOfChoice (r := fun one term => (∃ id levels, term = .constant id levels ∧ world.shortcut id one ∧ State.Finds s r.own n one term) ∨ ∀ term, State.Finds s r.own n one term) fun one => (found one).elim (fun ⟨id, levels, is, finds⟩ => ⟨_, .inl ⟨id, levels, rfl, is, finds⟩⟩) fun any => ⟨.free 0, .inr any⟩
  have finds : ∀ one, State.Finds s r.own n one (known one) := fun one => (chosen one).elim (fun ⟨_, _, _, _, finds⟩ => finds) fun any => any _
  have keeps : Known.Of [] [] (hide r.own s.objects) := fun name => by simp [List.lookup]
  have fits : Fitting [.same (.object r.record), .same (.case kind.named []), .terms fs] (hide r.own s.objects) [.object r.record, .case kind.named [], functions] := ⟨rfl, rfl, held, trivial⟩
  by_cases beside : kind = .divide → fs[1]? = some rest
  case neg =>
    refine Calls.tells (shortcut_statements_replies (f := f) (rest := rest) (fact := .never) first second apart (fun _ is => absurd is beside) s _ _ (telling known fun one _ => finds one) keeps fits) ?_
    rintro value _ ⟨more, rfl, no⟩
    exact no.elim
  by_cases written : kind = .difference → ints = true
  · by_cases all : ∀ one ∈ kind.needs, ∃ id levels, known one = .constant id levels ∧ world.shortcut id one
    · refine Calls.tells (shortcut_statements_replies (f := f) (rest := rest) first second apart (fun _ _ => rfl) s _ _ (telling known fun one _ => finds one) keeps fits) ?_
      rintro value _ ⟨more, rfl, holds⟩
      exact ⟨more, rfl, x, known, beside, ⟨counting, equality, split, fun is => signs (written is), all⟩, holds⟩
    · obtain ⟨one, needs, unbound⟩ : ∃ one ∈ kind.needs, ¬ ∃ id levels, known one = .constant id levels ∧ world.shortcut id one := by
        simp only [Classical.not_forall] at all; obtain ⟨one, needs, unbound⟩ := all; exact ⟨one, needs, unbound⟩
      have any := (chosen one).resolve_left fun ⟨id, levels, is, bound, _⟩ => unbound ⟨id, levels, is, bound⟩
      open Classical in
      let calling (id : Int) : Shortcut → Term := fun other => if other = one then .constant id [] else known other
      have called (id : Int) : calling id one = .constant id [] := by simp [calling]
      refine (Calls.every fun id : Int => shortcut_statements_replies (f := f) (rest := rest) first second apart (fun _ _ => rfl) s _ _ (telling (calling id) fun other _ => by
        by_cases same : other = one
        · subst same; exact any _
        · simp only [calling, ite_eq_right same]; exact finds other) keeps fits).then ?_
      rintro (value | _ | _ | _) after holds
      · obtain ⟨more, rfl, zeroth⟩ := holds 0
        obtain ⟨id, below⟩ := unnamed ((x.fixing (calling 0) f rest kind).flatMap Term.named)
        obtain ⟨_, _, there⟩ := holds id
        obtain ⟨statement, among, names⟩ := x.fixing_names (f := f) (rest := rest) needs (called id)
        rw [there.only zeroth] at among
        have := below _ (List.mem_flatMap.mpr ⟨statement, among, names⟩)
        omega
      all_goals first | exact trivial | exact (holds 0).elim
  · refine Calls.tells (shortcut_statements_replies (f := f) (rest := rest) (fact := .never) first second apart (fun is _ => absurd is written) s _ _ (telling known fun one _ => finds one) keeps fits) ?_
    rintro value _ ⟨more, rfl, no⟩
    exact no.elim
rests_on shortcut_statements_told
end Language.Kernel
