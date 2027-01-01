/- What an environment that names the types of texts and of truths says of the world, and the comparisons this rests on. -/
import literals_settled
import equality_told
import block_cases
import names_fixed
import counts_noted
import recursor_told
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
variable {world : World} {r : Roll}

/-! ### What the world has then -/

/-- A block of one type without levels and parameters, whose cases' types are just that type: its cases hold nothing. -/
theorem Block.truths {block : Block} {family : Family} {truth : Int} (settled : world.Settled) (counted : world.Counted) (is : world.block truth = some block) (levels : block.levels = []) (parameters : block.parameters = 0) (alone : block.families = [family])
    (cases_ : family.cases.map (·.type) = [.constant truth [], .constant truth []]) : family.id = truth ∧ ∃ one two, family.cases = [one, two] ∧ world.Truths (.constant two.id []) (.constant one.id []) ∧ ∃ kind, world.declared two.id = some ⟨[], .constant truth [], kind⟩ := by
  obtain ⟨own, own_in, own_is⟩ := settled.owned _ _ is
  obtain rfl : own = family := by simpa [alone] using own_in
  obtain ⟨-, bare⟩ := counted.bare settled is own_in own_is levels
  obtain ⟨-, -, each⟩ := counted _ _ is _ own_in own_is
  obtain ⟨one, two, both, one_type, two_type⟩ : ∃ one two, own.cases = [one, two] ∧ one.type = .constant truth [] ∧ two.type = .constant truth [] := by
    rcases all : own.cases with _ | ⟨one, _ | ⟨two, _ | ⟨_, _⟩⟩⟩ <;> simp [all] at cases_
    exact ⟨one, two, rfl, cases_⟩
  have empty {case : Case} (among : case ∈ own.cases) (type : case.type = .constant truth []) : case.fields = 0 := by
    obtain ⟨made, -, same, spans, -⟩ := each case among
    rw [same, type, parameters] at spans; simpa [Term.spans] using spans.symm
  have one_empty := empty (both ▸ .head _) one_type
  have two_empty := empty (both ▸ .tail _ (.head _)) two_type
  refine ⟨own_is, one, two, both, ⟨truth, two.id, one.id, own.indices, block.plain, rfl, rfl, .inr ?_⟩, ?_⟩
  · obtain ⟨_, _, _, _⟩ := block; obtain ⟨_, _, _⟩ := own; obtain ⟨_, _, _⟩ := one; obtain ⟨_, _, _⟩ := two
    subst levels parameters alone both one_type two_type one_empty two_empty
    dsimp only at own_is
    subst own_is
    exact is
  · obtain ⟨made, made_is, same, -⟩ := each two (both ▸ .tail _ (.head _))
    obtain ⟨-, again, again_is, none_⟩ := bare two (both ▸ .tail _ (.head _))
    cases made_is.symm.trans again_is
    obtain ⟨_, _, kind⟩ := made
    exact ⟨kind, by rw [made_is]; simp_all⟩

/-! ### The environment that says it -/

/-- The literals put to an environment: their record is one more object, that says what the world has of them. -/
theorem Enrolled.literate {text : Int} {yes no truth : Term} {objects : List Object} {fields : List (String × Value)} {a b c d e : Value} (h : Enrolled world r objects) (there : objects[r.record]? = some (.record "Environment" fields)) (unsaid : fields.lookup "literals" = some .nothing) (calm : ¬ r.waits text)
    (ha : Held (r.seen objects) (.constant text []) a) (hb : Held (r.seen objects) truth b) (hd : Held (r.seen objects) yes d) (he : Held (r.seen objects) no e) (chooses : Choosing world (r.seen objects) no yes c) (declared : ∃ id kind, yes = .constant id [] ∧ world.declared id = some ⟨[], truth, kind⟩) :
    let objects' := (objects ++ [Object.record "Literals" [("text", a), ("truth", b), ("split", c), ("yes_case", d), ("no_case", e)]]).set r.record (.record "Environment" (replaced "literals" (.object objects.length) fields))
    Sees (r.seen objects) (r.seen objects') ∧ Enrolled { world with text := some (.constant text []), truths := some (yes, no) } r objects' := by
  refine h.recording _ "literals" (by decide) there (by nofun) (fun p apart {_ _} is => ?_) ?_
  · cases p with
    | record => exact absurd rfl apart
    | promised =>
      obtain ⟨keys, values, map, each⟩ := is
      exact ⟨keys, values, map, fun id among => let ⟨⟨one, known, kind, bare, _⟩, waits⟩ := each id among; ⟨⟨one, known, kind, bare, fun same => by cases same; exact calm waits⟩, waits⟩⟩
    | _ => exact is
  rintro more record_at ⟨literals, numbers, quotients, a', b', c', -, numbered, f, integers, i, j, k, l⟩
  have other : ∀ {name value}, name ≠ "literals" → fields.lookup name = some value → (replaced "literals" (.object objects.length) fields).lookup name = some value := fun apart is => by rw [lookup_replaced, ite_eq_right apart]; exact is
  have numbers_is := l (Option.some.inj (a'.symm.trans unsaid))
  have uncounted : world.counting = none := by
    rcases numbered with ⟨_, none_⟩ | ⟨_, _, _, _, _, _, _, is, _⟩
    · exact none_
    · rw [numbers_is] at is; cases is
  obtain ⟨id, kind, rfl, known⟩ := declared
  obtain ⟨split, levels, held, chosen⟩ := chooses
  exact ⟨.object objects.length, numbers, quotients, by rw [lookup_replaced, ite_eq_left rfl], other (by decide) b', other (by decide) c',
    .inr ⟨_, a, b, c, d, e, _, _, _, truth, rfl, record_at, ha.seen more, hd.seen more, he.seen more, rfl, rfl, hb.seen more, ⟨id, no, kind, rfl, known⟩, split, levels, held.seen more, chosen⟩,
    .inl ⟨numbers_is, uncounted⟩, f, integers, other (by decide) i, j, k, nofun⟩
rests_on Enrolled.literate

/-! ### The questions asked of the types -/

/-- Two lists of counts that compare as equal are. -/
theorem counts_same {a b : Nat} {one other : List Nat} (state : State) (there : state.objects[a]? = some (.list (one.map fun (count : Nat) => .int count))) (beside : state.objects[b]? = some (.list (other.map fun (count : Nat) => .int count))) :
    Calls exported (key% "== (list<int>, list<int>) -> bool") [.object a, .object b] state (Right fun value after => after = state ∧ ∃ yes, value = .truth yes ∧ (yes = true → one = other)) := by
  obtain ⟨locals, globals, objects, output⟩ := state
  have number (all : List Nat) : (all.map fun (count : Nat) => Value.int count) = (all.map fun (count : Nat) => (count : Int)).map .int := by simp
  rw [number] at there beside
  have counts := fun locals post => int_list_count (State.mk locals globals objects output) there post
  have counts' := fun locals post => int_list_count (State.mk locals globals objects output) beside post
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓counts, ↓counts', ↓(differ _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls, List.length_map]
  intro long
  refine Meets.each (fun done now => now.read (variable% "xs" ∈ "== (list<int>, list<int>) -> bool") = some (.object a) ∧ now.read (variable% "ys" ∈ "== (list<int>, list<int>) -> bool") = some (.object b) ∧ now.read (variable% "first·" ∈ "== (list<int>, list<int>) -> bool") = some (.int 1) ∧
    now.globals = globals ∧ now.world = output ∧ now.objects = objects ∧ ∀ before : Nat, before < done → one[before]? = other[before]?) one.length (by omega) ?_ ⟨by reads, by reads, by reads, rfl, rfl, rfl, fun _ no => absurd no (by omega)⟩ ?_
  · rintro done ⟨locals, _, _, _⟩ within ⟨xs_is, ys_is, first_is, rfl, rfl, rfl, behind⟩
    turning [xs_is, ys_is, first_is, ↓(subtracted _ _).calls, ↓(added _ _).calls]
    onward int_list_item _ _ (by exact there)
    rintro x _ ⟨rfl, -, x_is⟩
    have x_is := x_is (by omega)
    rw [show (1 + ((done : Int) + 1) - 1 - 1).toNat = done by omega, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem within] at x_is
    obtain rfl : .int one[done] = x := by simpa using x_is
    turning [xs_is, ys_is, first_is]
    onward int_list_item _ _ (by exact beside)
    rintro y _ ⟨rfl, -, y_is⟩
    have y_is := y_is (by omega)
    have within' : done < other.length := by omega
    rw [show (1 + ((done : Int) + 1) - 1 - 1).toNat = done by omega, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem within'] at y_is
    obtain rfl : .int other[done] = y := by simpa using y_is
    turning [xs_is, ys_is, first_is, ↓(same_ints _ _).calls, ↓(inverted _).calls]
    intro same
    refine ⟨fun before less => ?_, by simp [limitOf]⟩
    by_cases last : before = done
    · subst last; rw [List.getElem?_eq_getElem within, List.getElem?_eq_getElem within']; exact congrArg some (by omega)
    · exact behind before (by omega)
  · rintro ⟨locals, _, _, _⟩ ⟨xs_is, ys_is, first_is, rfl, rfl, rfl, behind⟩
    turning []
    refine List.ext_getElem? fun place => ?_
    by_cases within : place < one.length
    · exact behind place within
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
rests_on counts_same
/-- The constants of a list by their ids, each at its own levels. -/
theorem AllNamed.terms {objects : List Object} : ∀ {ids : List Int} {items : List Value}, AllNamed objects ids items → ∃ terms : List Term, terms.map Term.id = ids ∧ items.length = terms.length ∧ ∀ (place : Nat) term, terms[place]? = some term → ∃ item, items[place]? = some item ∧ Held objects term item
  | [], items, h => ⟨[], rfl, h.1, by simp⟩
  | id :: ids, [], h => by cases h.1
  | id :: ids, item :: items, h => by
    obtain ⟨terms, ids_are, long, each⟩ := AllNamed.terms (ids := ids) (items := items) ⟨by simpa using h.1, fun place other is => h.2 (place + 1) other is⟩
    obtain ⟨_, same, named⟩ := h.2 0 id rfl
    cases same
    obtain ⟨levels, held⟩ := Named.is.mp named
    refine ⟨.constant id levels :: terms, by simp [ids_are, Term.id], by simp [long], fun place term is => ?_⟩
    cases place with
    | zero => cases is; exact ⟨item, rfl, held⟩
    | succ place => exact each place term is
/-- Two terms in a list. -/
theorem AllHeld.two {objects : List Object} {one two : Term} {x y : Value} {address : Nat} (there : objects[address]? = some (.list [x, y])) (hx : Held objects one x) (hy : Held objects two y) : AllHeld objects [one, two] (.object address) :=
  ⟨address, [x, y], rfl, there, rfl, fun place term is => by
    rcases place with _ | _ | _
    · cases is; exact ⟨x, rfl, hx⟩
    · cases is; exact ⟨y, rfl, hy⟩
    · simp at is⟩
end Language.Kernel
