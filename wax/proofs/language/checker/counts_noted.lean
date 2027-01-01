/- What the environment keeps of the counts and of the ints: put to it, it goes on in the world that has them. -/
import shortcut_noted
import counted
import bound_shortcuts
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
variable {world : World} {r : Roll}

theorem World.numbering_within {counting : Counting} (none_ : world.counting = none) : world.Within (world.numbering counting) :=
  ⟨fun is => ⟨_, is, .inr rfl⟩, fun is => is, fun is => is, fun is => (nomatch none_.symm.trans is), fun is => is, fun is => is, fun is => is, fun is => is⟩
theorem World.signing_within {natural negative : Term} (none_ : world.signs = none) : world.Within (world.signing natural negative) :=
  ⟨fun is => ⟨_, is, .inr rfl⟩, fun is => is, fun is => is, fun is => is, fun is => (nomatch none_.symm.trans is), fun is => is, fun is => is, fun is => is⟩
/-- Which counts and ints a world has is nothing that well-formed terms ask of. -/
theorem fit_numbering {counting : Counting} {types : List Term} : ∀ {depth : Nat} {term : Term}, Fit (world.numbering counting) types depth term ↔ Fit world types depth term := by
  intro depth term
  induction term generalizing depth <;> simp_all [Fit, World.numbering]
theorem fit_signing {natural negative : Term} {types : List Term} : ∀ {depth : Nat} {term : Term}, Fit (world.signing natural negative) types depth term ↔ Fit world types depth term := by
  intro depth term
  induction term generalizing depth <;> simp_all [Fit, World.signing]
/-- A constant without levels that the world declares so is well formed in it. -/
theorem bare_formed {id : Int} {declared : Declared} (is : world.declared id = some declared) (none_ : declared.levels = []) : Fit world [] 0 (.constant id []) ∧ (Term.constant id []).Founded world := by
  refine ⟨fun other same => ?_, ?_⟩
  · cases is.symm.trans same; rw [none_]; rfl
  · simp [Term.Founded, Term.named, is]
/-- A type of a block without levels and its cases are declared, and take none. -/
theorem World.Counted.bare {block : Block} {family : Family} {id : Int} (settled : world.Settled) (counted : world.Counted) (is : world.block id = some block) (among : family ∈ block.families) (own : family.id = id) (none_ : block.levels = []) :
    (∃ declared, world.declared id = some declared ∧ declared.levels = []) ∧ ∀ case ∈ family.cases, case.id ≠ 0 ∧ ∃ declared, world.declared case.id = some declared ∧ declared.levels = [] := by
  obtain ⟨-, ⟨declared, there, long, -⟩, -⟩ := counted _ _ is _ among own
  have bare : declared.levels = [] := by rw [none_] at long; exact List.length_eq_zero_iff.mp long
  refine ⟨⟨declared, own ▸ there, bare⟩, fun case case_among => ?_⟩
  obtain ⟨owner, made, owner_is, made_is, long⟩ := settled.whole.families _ _ _ _ is among own case_among
  cases (own ▸ there : world.declared id = _).symm.trans owner_is
  refine ⟨fun same => ?_, made, made_is, List.length_eq_zero_iff.mp (by rw [long, bare]; rfl)⟩
  rw [same, settled.whole.unnamed] at made_is; cases made_is

theorem World.Settled.numbering {counting : Counting} (settled : world.Settled) (counted : world.Counted) (of : counting.Of world) : (world.numbering counting).Settled := by
  have fits {types : List Term} {depth : Nat} {term : Term} (h : Fit world types depth term) : Fit (world.numbering counting) types depth term := fit_numbering.mpr h
  have whole := settled.whole
  obtain ⟨number, yes, no⟩ : (∃ id declared, counting.number = .constant id [] ∧ world.declared id = some declared ∧ declared.levels = []) ∧ (Fit world [] 0 counting.yes ∧ counting.yes.Founded world) ∧ Fit world [] 0 counting.no ∧ counting.no.Founded world := by
    obtain ⟨number, zero, successor, plain, one, -, -, truths, is⟩ := of
    obtain ⟨⟨declared, there, bare⟩, -⟩ := counted.bare settled is (.head _) rfl rfl
    exact ⟨⟨number, declared, one, there, bare⟩, ⟨(whole.truths _ _ truths).1, (settled.truths _ _ truths).1⟩, (whole.truths _ _ truths).2, (settled.truths _ _ truths).2⟩
  have cases_ : ∀ term ∈ [counting.zero, counting.successor], ∃ id declared, term = .constant id [] ∧ id ≠ 0 ∧ world.declared id = some declared ∧ declared.levels = [] := by
    obtain ⟨number, zero, successor, plain, -, two, three, -, is⟩ := of
    obtain ⟨-, each⟩ := counted.bare settled is (.head _) rfl rfl
    obtain ⟨apart, d, there, bare⟩ := each _ (.head _)
    obtain ⟨apart', d', there', bare'⟩ := each _ (.tail _ (.head _))
    intro term among
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · exact ⟨zero, d, two, apart, there, bare⟩
    · exact ⟨successor, d', three, apart', there', bare'⟩
  have all : ∀ term ∈ [counting.number, counting.zero, counting.successor, counting.yes, counting.no], Fit world [] 0 term ∧ term.Founded world := by
    obtain ⟨_, _, one, there, bare⟩ := number
    obtain ⟨_, _, two, -, there', bare'⟩ := cases_ _ (.head _)
    obtain ⟨_, _, three, -, there'', bare''⟩ := cases_ _ (.tail _ (.head _))
    intro term among
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl
    · rw [one]; exact bare_formed there bare
    · rw [two]; exact bare_formed there' bare'
    · rw [three]; exact bare_formed there'' bare''
    · exact yes
    · exact no
  exact {
    whole := {
      unnamed := whole.unnamed, types := fun _ _ is => fits (whole.types _ _ is), values := fun _ _ _ is kind => fits (whole.values _ _ _ is kind), rules := fun _ _ _ is kind _ among => fits (whole.rules _ _ _ is kind _ among),
      cases := whole.cases, singles := whole.singles, made := whole.made, plain := whole.plain, truths := fun _ _ is => ⟨fits (whole.truths _ _ is).1, fits (whole.truths _ _ is).2⟩, counting := fun _ is _ among => by cases is; exact fits (all _ among).1,
      signs := fun _ _ is => ⟨fits (whole.signs _ _ is).1, fits (whole.signs _ _ is).2⟩
      structures := fun _ _ is => ⟨fits (whole.structures _ _ is).1, (whole.structures _ _ is).2⟩, literals := fun _ is => fits (whole.literals _ is), bare := fun _ is => by cases is; exact cases_, families := whole.families }
    types := settled.types, values := settled.values, rules := settled.rules, truths := settled.truths, counting := fun _ is _ among => by cases is; exact (all _ among).2, signs := settled.signs, structures := settled.structures, literals := settled.literals, owned := settled.owned, owners := settled.owners }
rests_on World.Settled.numbering
theorem World.Settled.signing {natural negative : Term} (settled : world.Settled) (counted : world.Counted) (of : world.Signed natural negative) : (world.signing natural negative).Settled := by
  have fits {types : List Term} {depth : Nat} {term : Term} (h : Fit world types depth term) : Fit (world.signing natural negative) types depth term := fit_signing.mpr h
  have whole := settled.whole
  obtain ⟨one, two⟩ : (Fit world [] 0 natural ∧ natural.Founded world) ∧ Fit world [] 0 negative ∧ negative.Founded world := by
    obtain ⟨counting, int, one, two, plain, -, rfl, rfl, is⟩ := of
    obtain ⟨-, each⟩ := counted.bare settled is (.head _) rfl rfl
    obtain ⟨-, d, there, bare⟩ := each _ (.head _)
    obtain ⟨-, d', there', bare'⟩ := each _ (.tail _ (.head _))
    exact ⟨bare_formed there bare, bare_formed there' bare'⟩
  exact {
    whole := {
      unnamed := whole.unnamed, types := fun _ _ is => fits (whole.types _ _ is), values := fun _ _ _ is kind => fits (whole.values _ _ _ is kind), rules := fun _ _ _ is kind _ among => fits (whole.rules _ _ _ is kind _ among),
      cases := whole.cases, singles := whole.singles, made := whole.made, plain := whole.plain, truths := fun _ _ is => ⟨fits (whole.truths _ _ is).1, fits (whole.truths _ _ is).2⟩, counting := fun _ is _ among => fits (whole.counting _ is _ among),
      signs := fun _ _ is => by cases is; exact ⟨fits one.1, fits two.1⟩
      structures := fun _ _ is => ⟨fits (whole.structures _ _ is).1, (whole.structures _ _ is).2⟩, literals := fun _ is => fits (whole.literals _ is), bare := whole.bare, families := whole.families }
    types := settled.types, values := settled.values, rules := settled.rules, truths := settled.truths, counting := settled.counting, signs := fun _ _ is => by cases is; exact ⟨one.2, two.2⟩, structures := settled.structures, literals := settled.literals, owned := settled.owned, owners := settled.owners }
rests_on World.Settled.signing

/-- The counts put to an environment that has none yet: their record and the empty list of what is bound to shortcuts are the environment's own from now on. -/
theorem Enrolled.numbered {counting : Counting} {objects : List Object} {fields held : List (String × Value)} {truth equality : Term} (h : Enrolled world r objects) (there : objects[r.record]? = some (.record "Environment" fields)) (none_ : r.counts = [])
    (literate : fields.lookup "literals" ≠ some .nothing) (shortcuts : held.lookup "shortcuts" = some (.object objects.length)) (number : Reads (r.seen objects) held "number" counting.number) (zero : Reads (r.seen objects) held "zero" counting.zero) (successor : Reads (r.seen objects) held "successor" counting.successor)
    (yes : Reads (r.seen objects) held "yes_case" counting.yes) (no : Reads (r.seen objects) held "no_case" counting.no) (truth_is : Reads (r.seen objects) held "truth" truth) (equality_is : Reads (r.seen objects) held "equality" equality) (equates : world.Equality equality) (truths : world.truths = some (counting.yes, counting.no)) :
    let r' := r.counting (objects.length + 1) objects.length held []
    let objects' := (objects ++ [Object.list [], Object.record "Numbers" held]).set r.record (.record "Environment" (replaced "numbers" (.object (objects.length + 1)) fields))
    Sees (r.seen objects) (r'.seen objects') ∧ Enrolled (world.numbering counting) r' objects' := by
  intro r' objects'
  have places : ∀ p, p ≠ .counts → r'.places p = r.places p := fun p apart => by cases p <;> first | rfl | exact absurd rfl apart
  have counts : r'.places .counts = [objects.length + 1, objects.length] := rfl
  have low : ∀ p, ∀ address ∈ r.places p, address < objects.length := h.inside
  have record_low := low .record r.record (by simp [Roll.places])
  have long : objects'.length = objects.length + 2 := by simp [objects']
  have at_ : ∀ address, address < objects.length → address ≠ r.record → objects'[address]? = objects[address]? := fun address inside apart => by
    simp only [objects']; rw [List.getElem?_set_ne (Ne.symm apart), List.getElem?_append_left inside]
  have list_there : objects'[objects.length]? = some (.list []) := by simp only [objects']; rw [List.getElem?_set_ne (by omega)]; simp
  have record_there : objects'[objects.length + 1]? = some (.record "Numbers" held) := by simp only [objects']; rw [List.getElem?_set_ne (by omega)]; simp
  have own : ∀ address, address < objects.length → r'.own address = r.own address := fun address inside => by
    apply Bool.eq_iff_iff.mpr
    rw [Roll.own_is, Roll.own_is]
    constructor <;> rintro ⟨p, among⟩
    · by_cases is : p = .counts
      · subst is; rw [counts] at among; simp at among; omega
      · exact ⟨p, places p is ▸ among⟩
    · by_cases is : p = .counts
      · subst is; simp [Roll.places, none_] at among
      · exact ⟨p, (places p is).symm ▸ among⟩
  have sees : Sees (r.seen objects) (r'.seen objects') := fun {address object} is shows => by
    have inside : address < objects.length := by have := (List.getElem?_eq_some_iff.mp is).1; simpa [Roll.seen, hide] using this
    simp only [Roll.seen, hide, List.getElem?_mapIdx] at is ⊢
    by_cases mine : r.own address = true
    · rw [List.getElem?_eq_getElem inside] at is; simp [mine] at is; exact absurd is.symm shows
    · rw [own address inside, at_ address inside fun same => mine (Roll.own_is.mpr ⟨.record, by simp [Roll.places, same]⟩)]; exact is
  refine ⟨sees, fun p q address one two => ?_, fun p address among => ?_, fun p => ?_⟩
  · by_cases a : p = .counts <;> by_cases b : q = .counts
    · rw [a, b]
    · subst a; rw [counts] at one; rw [places q b] at two; have := low _ _ two; simp at one; omega
    · subst b; rw [counts] at two; rw [places p a] at one; have := low _ _ one; simp at two; omega
    · rw [places p a] at one; rw [places q b] at two; exact h.single p q address one two
  · rw [long]
    by_cases a : p = .counts
    · subst a; rw [counts] at among; simp at among; omega
    · rw [places p a] at among; have := low _ _ among; omega
  have listing : Listing r'.counts objects' := by
    refine ⟨by simp [r', Roll.counting], fun one among => ?_⟩
    simp only [r', Roll.counting, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · exact ⟨record_there, by nofun⟩
    · exact ⟨list_there, by nofun⟩
  have still (apart : p ≠ .record) : Fact world (r'.seen objects') objects' r p := (h.facts p).still sees fun address among => at_ address (low _ _ among) fun same => apart (h.single _ _ address among (by simp [Roll.places, same]))
  cases p with
  | counts => exact listing
  | record =>
    obtain ⟨fields', there', says⟩ := h.facts .record
    cases there.symm.trans there'
    have says := says.later sees
    refine ⟨replaced "numbers" (.object (objects.length + 1)) fields, List.getElem?_set_self (by simp; omega), ?_⟩
    obtain ⟨literals, numbers, quotients, a, b, c, d, e, f, integers, i, j, k, l⟩ := says.speaks
    have other : ∀ {name value}, name ≠ "numbers" → fields.lookup name = some value → (replaced "numbers" (.object (objects.length + 1)) fields).lookup name = some value := fun apart is => by rw [lookup_replaced, ite_eq_right apart]; exact is
    have now : (replaced "numbers" (.object (objects.length + 1)) fields).lookup "numbers" = some (.object (objects.length + 1)) := by rw [lookup_replaced, ite_eq_left rfl]
    refine ⟨other (by decide) says.log, other (by decide) says.kept, other (by decide) says.courses, other (by decide) says.bridges, other (by decide) says.promised, other (by decide) says.ids, other (by decide) says.outer, other (by decide) says.core, other (by decide) says.axioms, other (by decide) says.taken, other (by decide) says.called, other (by decide) says.heldAs, ?_, other (by decide) says.given, ?_, ?_⟩
    · refine ⟨literals, _, quotients, other (by decide) a, now, other (by decide) c, d, .inr ⟨counting, rfl, ?_⟩, f, integers, other (by decide) i, j, k, fun is => absurd (is ▸ a) literate⟩
      exact ⟨objects.length + 1, held, _, truth, equality, rfl, fun _ shows => shows.roll _ (.head _), number.seen sees, zero.seen sees, successor.seen sees, yes.seen sees, no.seen sees, shortcuts, ⟨objects.length, [], rfl, fun _ shows => shows.roll _ (.tail _ (.head _)), fun _ among => absurd among List.not_mem_nil⟩, truth_is.seen sees, equality_is.seen sees, equates, truths⟩
    · exact .inr ⟨_, held, _, _, now, rfl, shortcuts⟩
    · exact says.strict.imp fun _ is => ⟨other (by decide) is.1, is.2⟩
  | _ => exact still (by nofun)
rests_on Enrolled.numbered
/-- One more record put to an environment, in a field that says something of the world: the environment says what it said, and this too. -/
theorem Enrolled.recording {larger : World} {objects : List Object} {fields : List (String × Value)} (object : Object) (field : String) (among : field ∈ ["literals", "integers"]) (h : Enrolled world r objects) (there : objects[r.record]? = some (.record "Environment" fields)) (shown : object ≠ .hidden)
    (others : ∀ p, p ≠ .record → ∀ {seen objects : List Object}, Fact world seen objects r p → Fact larger seen objects r p)
    (speaks : Sees (r.seen objects) (r.seen (objects ++ [object])) → (r.seen (objects ++ [object]))[objects.length]? = some object → Speaks world r.counts (r.seen (objects ++ [object])) fields → Speaks larger r.counts (r.seen (objects ++ [object])) (replaced field (.object objects.length) fields)) :
    let objects' := (objects ++ [object]).set r.record (.record "Environment" (replaced field (.object objects.length) fields))
    Sees (r.seen objects) (r.seen objects') ∧ Enrolled larger r objects' := by
  intro objects'
  have h' := h.beside [object]
  have record_low := h.inside .record r.record (by simp [Roll.places])
  have more : Sees (r.seen objects) (r.seen (objects ++ [object])) := fun there shown => let ⟨open_, there⟩ := hidden_at there shown; shown_at (Sees.more _ there shown) open_
  have else_ : ∀ address, address ∉ r.places .record → objects'[address]? = (objects ++ [object])[address]? := fun address other => set_apart other
  have same : r.seen objects' = r.seen (objects ++ [object]) := Roll.seen_same .record (by simp [objects']) else_
  have own_out : r.own objects.length = false := by
    cases is : r.own objects.length
    · rfl
    · obtain ⟨p, among⟩ := Roll.own_is.mp is; exact absurd (h.inside p _ among) (Nat.lt_irrefl _)
  refine ⟨same ▸ more, h'.single, fun p address among => by have := h'.inside p address among; simpa [objects'] using this, fun p => ?_⟩
  rw [same]
  have still (apart : p ≠ .record) := others p apart ((h'.facts p).still (fun there _ => there) fun address among => else_ address fun mine => apart (h'.single _ _ address among mine))
  cases p with
  | record =>
    obtain ⟨fields', there', says⟩ := h'.facts .record
    cases (kept _ there).symm.trans there'
    have other : ∀ {name value}, name ∉ ["literals", "integers"] → fields.lookup name = some value → (replaced field (.object objects.length) fields).lookup name = some value := fun {name _} apart is => by
      have other : name ≠ field := fun same => apart (same ▸ among)
      rw [lookup_replaced, ite_eq_right other]; exact is
    refine ⟨replaced field (.object objects.length) fields, List.getElem?_set_self (by simp; omega), ?_⟩
    exact ⟨other (by decide) says.log, other (by decide) says.kept, other (by decide) says.courses, other (by decide) says.bridges, other (by decide) says.promised, other (by decide) says.ids, other (by decide) says.outer, other (by decide) says.core, other (by decide) says.axioms, other (by decide) says.taken, other (by decide) says.called, other (by decide) says.heldAs,
      speaks more (shown_at List.getElem?_concat_length own_out) says.speaks, other (by decide) says.given,
      says.rolled.imp (fun ⟨is, counts⟩ => ⟨other (by decide) is, counts⟩) fun ⟨address, held, list, items, is, rest⟩ => ⟨address, held, list, items, other (by decide) is, rest⟩, says.strict.imp fun _ is => ⟨other (by decide) is.1, is.2⟩⟩
  | _ => exact still (by nofun)
/-- The ints put to an environment: their record is one more object, that says what the world has of them. -/
theorem Enrolled.signed {natural negative : Term} {objects : List Object} {fields : List (String × Value)} {type first second sum minus above : Value} (h : Enrolled world r objects) (there : objects[r.record]? = some (.record "Environment" fields)) (unsigned : world.signs = none)
    (each : ∀ value ∈ [type, first, second, sum, minus, above], ∃ term, Held (r.seen objects) term value) (one : Held (r.seen objects) natural first) (two : Held (r.seen objects) negative second) :
    let objects' := (objects ++ [Object.record "Integers" [("type", type), ("natural", first), ("negative", second), ("sum", sum), ("minus", minus), ("not_above", above)]]).set r.record (.record "Environment" (replaced "integers" (.object objects.length) fields))
    Sees (r.seen objects) (r.seen objects') ∧ Enrolled (world.signing natural negative) r objects' := by
  refine h.recording _ "integers" (by decide) there (by nofun) (fun p apart {_ _} is => by cases p <;> first | exact is | exact absurd rfl apart) ?_
  rintro more record_at ⟨literals, numbers, quotients, a, b, c, d, e, f, integers, i, j, k, l⟩
  have other : ∀ {name value}, name ≠ "integers" → fields.lookup name = some value → (replaced "integers" (.object objects.length) fields).lookup name = some value := fun apart is => by rw [lookup_replaced, ite_eq_right apart]; exact is
  refine ⟨literals, numbers, quotients, other (by decide) a, other (by decide) b, other (by decide) c, d, e, f, .object objects.length, by rw [lookup_replaced, ite_eq_left rfl], .inr ⟨_, rfl⟩, ?_, l⟩
  intro address is
  cases is
  exact ⟨type, first, second, sum, minus, above, natural, negative, record_at, fun value among => (each value among).imp fun _ held => held.seen more, rfl, one.seen more, two.seen more⟩
rests_on Enrolled.signed

/-- One more bridge in the environment's list of them. -/
theorem Enrolled.bridged {objects : List Object} {fields : List (String × Value)} (items : List Value) (h : Enrolled world r objects) (there : objects[r.record]? = some (.record "Environment" fields)) :
    fields.lookup "bridges" = some (.object r.bridges) ∧ ∀ locals globals output, Goes world r ⟨locals, globals, objects, output⟩ ⟨locals, globals, (objects.set r.bridges (.list items)).set r.record (.record "Environment" (replaced "bridges" (.object r.bridges) fields)), output⟩ := by
  obtain ⟨fields', there', says⟩ := h.facts .record
  cases there.symm.trans there'
  refine ⟨says.bridges, fun locals globals output => ?_⟩
  have first : Goes world r (State.mk locals globals objects output) ⟨locals, globals, objects.set r.bridges (.list items), output⟩ :=
    h.goes (state := State.mk locals globals objects output) .bridges rfl rfl (by simp) (fun address apart => set_apart apart) ⟨items, by simp [h.inside .bridges r.bridges (by simp [Roll.places])]⟩
  have second := first.enrolled.recorded (state := ⟨locals, globals, objects.set r.bridges (.list items), output⟩) (fields := replaced "bridges" (.object r.bridges) fields) (by
    have says := says.later first.sees
    constructor <;> first | exact says.speaks.replaced _ _ (by decide) | (simpa [lookup_replaced] using says.strict) | (simpa [lookup_replaced] using says.rolled) | simp [lookup_replaced, says.log, says.kept, says.courses, says.bridges, says.promised, says.ids, says.outer, says.core, says.axioms, says.taken, says.called, says.heldAs, says.given]) rfl
  exact first.then second
rests_on Enrolled.bridged
end Language.Kernel
