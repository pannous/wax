/- What a recursor's rules name is declared, or is a recursor made with it: the kernel makes the same rules whatever else were declared, and one that named a constant declared nowhere would not fit both where that constant takes one level and where it takes two; and what it names of the recursors has as many levels as they have, for it fits where they are declared so. -/
import recursors_all
import block_ready
import beside_worlds
import rules_shut
import solid
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
variable {world : World} {own : Nat → Bool} {block : Block} {levels : List Level} {names : List String} {plain : WrittenBlock} {nested : List Term} {counts : List Nat} {anywhere : Bool} {found : List (List CaseFound)} {f : Nat}

theorem Recurs.once {objects : List Object} {value : Value} {one other : Recursor} (h : Recurs objects value one) (g : Recurs objects value other) : one.rules = other.rules := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl, there, -, -, -, rules, -⟩ := h; obtain ⟨_, _, _, _, _, _, _, _, same, there', -, -, -, rules', -⟩ := g
  cases same; rw [there] at there'; simp only [Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, true_and] at there'
  obtain ⟨-, -, -, -, -, -, -, rfl, -⟩ := there'
  exact rules.once rules'
/-- The rules of each recursor listed here fit this world. -/
def RulesFit (world : World) (objects : List Object) (value : Value) : Prop := ∃ out results, value = .object out ∧ objects[out]? = some (.list results) ∧ ∀ (place : Nat) item, results[place]? = some item → ∃ address name l x k facts, item = .object address ∧
  objects[address]? = some (.record "Declaration" [("name", name), ("levels", l), ("type", x), ("kind", .case (case% "Recursor") [k])]) ∧ Recurs objects k facts ∧ ∀ rule ∈ facts.rules, ∃ types, Fit world types 0 rule
theorem RulesFit.part {objects : List Object} {value : Value} (h : RulesFit world objects value) {out : Nat} {results : List Value} (value_is : value = .object out) (there : objects[out]? = some (.list results))
    {place : Nat} {address : Nat} {name l x k : Value} {facts : Recursor} (item : results[place]? = some (.object address)) (declared : objects[address]? = some (.record "Declaration" [("name", name), ("levels", l), ("type", x), ("kind", .case (case% "Recursor") [k])])) (recurs : Recurs objects k facts) :
    ∀ rule ∈ facts.rules, ∀ part ∈ rule.named, ∀ declared, world.declared part.1 = some declared → part.2 = declared.levels.length := by
  obtain ⟨_, _, same, there', each⟩ := h
  cases value_is.symm.trans same; cases there.symm.trans there'
  obtain ⟨_, _, _, _, _, facts', same, declared', recurs', fits⟩ := each place _ item
  cases same; cases declared.symm.trans declared'
  intro rule among
  obtain ⟨_, fit⟩ := fits rule (recurs.once recurs' ▸ among)
  exact fit.part
rests_on RulesFit.part
theorem MadeRecursors.rules_fit {base : List Term} {m : Making} {written : WrittenBlock} {made : List (List (Term × Minor))} {ids : List Int} {k : Bool} {objects : List Object} {told : List (Term × Recursor)} {value : Value} (h : MadeRecursors world base m written counts made names ids k objects told value) : RulesFit world objects value := by
  obtain ⟨types, out, results, -, rfl, there, long, long', each⟩ := h
  refine ⟨out, results, rfl, there, fun place item at_ => ?_⟩
  have low : place < told.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
  obtain ⟨⟨_, _, -, right, address, name, l, x, f, rfl, declared, -, -, recurs⟩, -⟩ := each place item _ at_ (List.getElem?_eq_getElem low)
  refine ⟨address, _, l, x, f, _, rfl, declared, recurs, fun rule among => ?_⟩
  obtain ⟨at_, is⟩ := List.mem_iff_getElem?.mp among
  have low := (List.getElem?_eq_some_iff.mp is).1
  exact ⟨types, (right.rules.2 at_ _ rule (List.getElem?_eq_getElem (by rw [← right.rules.1]; exact low)) is).2⟩
/-- A closed term that fits the world, and names nothing but what is declared there and these, at so many levels. -/
def Term.Answers (world : World) (ids : List Int) (count : Nat) (term : Term) : Prop := Fit world [] 0 term ∧ ∀ part ∈ term.named, part.1 = 0 ∨ (∃ declared, world.declared part.1 = some declared) ∨ part.1 ∈ ids ∧ part.2 = count
/-- `recursors_made`, with what its rules name; each type fits. -/
theorem recursors_made_named (settled : world.Settled) (blocks : ∀ id block, world.block id = some block → ∃ declared, world.declared id = some declared) (depth : Nat) {e i : Value} {first : WrittenType} {k : Bool} {ids : List Int} {state : State}
    (ready : Ready world own e state.globals state.objects) (given : FactsGiven (hide own state.objects) block levels names plain nested counts anywhere found f) (k_is : ∃ facts, (hide own state.objects)[f]? = some (.record "InductiveFacts" facts) ∧ facts.lookup "k" = some (.truth k)) (ids_ : Items (hide own state.objects) (ids.map .int) i)
    (apart : block.Apart) (first_is : plain.types[0]? = some first) (long : plain.types.length = block.families.length + nested.length) (ids_long : ids.length = plain.types.length) (free : ∀ id ∈ ids, world.declared id = none)
    (constants_fit : ∀ family ∈ block.families, Solid world [] 0 (.constant family.id levels)) (standing_fit : ∀ family ∈ block.families, ∀ case ∈ family.cases, Solid world [] 0 (.constant case.id levels)) (headers_fit : ∀ type ∈ plain.types, Solid world [] 0 type.type) (cases_fit : ∀ type ∈ plain.types, ∀ case ∈ type.cases, Solid world [] 0 case)
    (nested_fit : ∀ one ∈ nested, Solid world [] 0 one) (contains : Contained_all nested plain.parameters) (enough : plain.parameters ≤ first.type.spans) :
    Calls (checking depth) making_all% [e, .object f, i] state (Right fun value after => ∃ objects', after = { state with objects := objects' } ∧ Sees state.objects objects' ∧ Sees (hide own state.objects) (hide own objects') ∧
      ∃ types s m news adds made R T p fields keys values slots objects1 told, AllMade world own state block levels names plain nested counts anywhere found f types s m news adds made R T p fields keys values slots objects1 ∧
        MadeRecursors world types (m.filled made) (plain.stood m.types) counts made (recursor_levels anywhere names) ids k (hide own objects') told value ∧ ∀ one ∈ told, Fit world [] 0 one.1 ∧ ∀ rule ∈ one.2.rules, rule.Answers world ids (recursor_levels anywhere names).length) := by
  have room : world.Room ids (recursor_levels anywhere names) := fun id among declared is => by rw [free id among] at is; cases is
  have base := recursors_made_goes settled.whole ⟨settled.owned, settled.types⟩ depth ready given k_is ids_ apart first_is long ids_long room (fun one among => (constants_fit one among).fit) (fun one among case inside => (standing_fit one among case inside).fit) (fun one among => (headers_fit one among).fit) (fun one among case inside => (cases_fit one among case inside).fit) (fun one among => (nested_fit one among).fit) contains enough
  let Beyond := { one : Int × List String // one.1 ≠ 0 ∧ world.declared one.1 = none ∧ (one.1 ∈ ids → one.2 = recursor_levels anywhere names) }
  let supposed : Beyond → World := fun one => world.with one.1.1 (.supposed one.1.2)
  have others (one : Beyond) : Calls (checking depth) making_all% [e, .object f, i] state (Right fun value after => RulesFit (supposed one) (hide own after.objects) value) := by
    obtain ⟨⟨id, given_levels⟩, named, unknown, levels_are⟩ := one
    have bare : world.block id = none := by
      cases is : world.block id with
      | none => rfl
      | some block => obtain ⟨_, known⟩ := blocks id block is; rw [unknown] at known; cases known
    have free_ : world.Free id (.supposed given_levels) := ⟨fun _ is => by (rw [unknown] at is; cases is), bare⟩
    have within := World.with_within (block := none) free_
    have settled' := settled.supposing (levels := given_levels) named unknown bare
    have room' : (world.with id (.supposed given_levels)).Room ids (recursor_levels anywhere names) := fun other among declared is => by
      by_cases same : other = id
      · subst same; rw [World.with_here] at is; cases is; exact congrArg List.length (levels_are among).symm
      · rw [World.with_apart same, free other among] at is; cases is
    refine (recursors_made_goes settled'.whole ⟨settled'.owned, settled'.types⟩ depth (ready.with unknown) given k_is ids_ apart first_is long ids_long room' (fun one among => (constants_fit one among).wider within) (fun one among case inside => (standing_fit one among case inside).wider within)
      (fun one among => (headers_fit one among).wider within) (fun one among case inside => (cases_fit one among case inside).wider within) (fun one among => (nested_fit one among).wider within) contains enough).then ?_
    rintro (_ | _ | _ | _ | _ | _ | _ | _) after is <;> first | exact is.elim | trivial | skip
    obtain ⟨_, rfl, -, -, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, recursors⟩ := is
    exact recursors.rules_fit
  refine (base.both (Calls.all (α := Option Beyond) none (post := fun one => match one with | none => fun _ _ => True | some one => Right fun value after => RulesFit (supposed one) (hide own after.objects) value) fun one => match one with | none => base.then fun _ _ _ => trivial | some one => others one)).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) after ⟨is, all⟩ <;> first | exact is.elim | trivial | skip
  obtain ⟨objects', rfl, raw, sees, types, s, m, news, adds, made, R, T, p, fields, keys, values, slots, objects1, told, made_, recursors⟩ := is
  refine ⟨objects', rfl, raw, sees, types, s, m, news, adds, made, R, T, p, fields, keys, values, slots, objects1, told, made_, recursors, fun one among => ?_⟩
  obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp among
  obtain ⟨types1, out, results, -, value_is, there, results_long, told_long, each⟩ := recursors
  have low : place < results.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
  have item := List.getElem?_eq_getElem low
  obtain ⟨⟨rows, _, rows_is, right, address, name, l, x, k', same, declared, -, -, recurs⟩, bare, -⟩ := each place _ one item at_
  rw [same] at item
  refine ⟨right.fits.alone bare, fun rule inside => ?_⟩
  obtain ⟨at_rule, rule_is⟩ := List.mem_iff_getElem?.mp inside
  have rule_low := (List.getElem?_eq_some_iff.mp rule_is).1
  have row_is := List.getElem?_eq_getElem (show at_rule < rows.length by rw [← right.rules.1]; exact rule_low)
  obtain ⟨turns, fit⟩ := right.rules.2 at_rule _ rule row_is rule_is
  have ground := made_.grounded (fun type among => (headers_fit type among).fit.names_none) fun type among case inside => (cases_fit type among case inside).fit.names_none
  have types_long : m.types.length = plain.types.length := by rw [made_.shares.long]; simp [WrittenBlock.stood, WrittenBlock.turned]
  obtain ⟨recurring, stays⟩ := made_.recurring ground (fun one among case inside => (standing_fit one among case inside).fit) (by rw [made_.parameters_full first_is enough]; exact contains) (ids_long.trans types_long.symm) room
  have closed := made_.rule_closed ground (fun one among => (nested_fit one among).fit.names_none) stays recurring.shared (List.mem_of_getElem? rows_is) (List.mem_of_getElem? row_is) turns
  refine ⟨fit.alone closed, fun part named => ?_⟩
  by_cases nonzero : part.1 = 0
  · exact .inl nonzero
  refine .inr ?_
  cases unknown : world.declared part.1 with
  | some now => exact .inl ⟨now, rfl⟩
  | none =>
    refine .inr ?_
    have count (levels : List String) (are : part.1 ∈ ids → levels = recursor_levels anywhere names) : part.2 = levels.length :=
      RulesFit.part (all (some ⟨(part.1, levels), nonzero, unknown, are⟩)) value_is there item declared recurs rule inside part named (.supposed levels) World.with_here
    by_cases listed : part.1 ∈ ids
    · exact ⟨listed, count _ fun _ => rfl⟩
    · have one := count ["u"] fun among => absurd among listed
      have two := count ["u", "v"] fun among => absurd among listed
      rw [one] at two; simp at two
rests_on recursors_made_named
end Language.Kernel
