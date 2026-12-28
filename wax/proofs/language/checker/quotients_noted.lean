/- What the environment keeps of the quotients once they are declared: which constants they are, and that a quotient's values are held as its carrier's. -/
import inductive_declared
import quotient_settled
import quotient_parts
import equality_told
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {r : Roll}

map_words carriers int_list "int" "int"

/-- The world with this constant as the maker of a quotient's values. -/
def World.making (world : World) (maker : Int) : World := { world with made := some maker }
theorem World.Settled.making (settled : world.Settled) (maker : Int) : (world.making maker).Settled := by
  have fits {types : List Term} {depth : Nat} {term : Term} (h : Fit world types depth term) : Fit (world.making maker) types depth term := fit_making.mpr h
  have whole := settled.whole
  exact {
    whole := {
      unnamed := whole.unnamed, types := fun _ _ is => fits (whole.types _ _ is), values := fun _ _ _ is kind => fits (whole.values _ _ _ is kind), rules := fun _ _ _ is kind _ among => fits (whole.rules _ _ _ is kind _ among),
      cases := whole.cases, singles := whole.singles, made := whole.made, plain := whole.plain, truths := fun _ _ is => ⟨fits (whole.truths _ _ is).1, fits (whole.truths _ _ is).2⟩, counting := fun _ is _ among => fits (whole.counting _ is _ among), signs := fun _ _ is => ⟨fits (whole.signs _ _ is).1, fits (whole.signs _ _ is).2⟩,
      structures := fun _ _ is => ⟨fits (whole.structures _ _ is).1, (whole.structures _ _ is).2⟩, literals := fun _ is => fits (whole.literals _ is), bare := whole.bare, families := whole.families }
    types := settled.types, values := settled.values, rules := settled.rules, truths := settled.truths, counting := settled.counting, signs := settled.signs, structures := settled.structures, literals := settled.literals, owned := settled.owned, owners := settled.owners }
theorem World.making_within (none_ : world.made = none) (maker : Int) : world.Within (world.making maker) :=
  ⟨fun is => ⟨_, is, .inr rfl⟩, id, id, id, id, id, id, fun is => by rw [none_] at is; cases is⟩

/-- The record of the quotients written in the environment: it goes on in the world that has their maker. -/
theorem Enrolled.quotiented {state after : State} {fields : List (String × Value)} {former made : Value} {maker : Int} {place : Nat} (h : Enrolled world r state.objects) (is : Fields world (r.seen state.objects) r fields)
    (there : (r.seen state.objects)[place]? = some (.record "Quotients" [("former", former), ("made", made)])) (named : Named (r.seen state.objects) maker made)
    (same : after = { state with objects := state.objects.set r.record (.record "Environment" (replaced "quotients" (.object place) fields)) }) : Goes (world.making maker) r state after := by
  subst same
  have apart : ∀ address, address ∉ r.places .record → (state.objects.set r.record (.record "Environment" (replaced "quotients" (.object place) fields)))[address]? = state.objects[address]? := fun address apart => set_apart apart
  have seen := Roll.seen_same .record (by simp) apart
  have speaks : Speaks (world.making maker) r.counts (r.seen state.objects) (replaced "quotients" (.object place) fields) := by
    obtain ⟨literals, numbers, quotients, a, b, c, d, e, -, integers, i, j, k⟩ := is.speaks
    exact ⟨literals, numbers, .object place, by simp [lookup_replaced, a], by simp [lookup_replaced, b], by simp [lookup_replaced], d, e, .inr ⟨place, former, made, maker, rfl, there, named, rfl⟩, integers, by simp [lookup_replaced, i], j, k⟩
  refine ⟨rfl, rfl, by rw [seen]; exact fun there _ => there, h.single, fun p address among => by simpa using h.inside p address among, fun p => ?_⟩
  rw [seen]
  by_cases one : p = .record
  · subst one
    refine ⟨_, List.getElem?_set_self (h.inside .record r.record (by simp [Roll.places])), ?_⟩
    constructor <;> first | exact speaks | (simpa [lookup_replaced] using is.strict) | (simpa [lookup_replaced] using is.rolled) | simp [lookup_replaced, is.log, is.kept, is.courses, is.bridges, is.promised, is.ids, is.outer, is.core, is.axioms, is.taken, is.called, is.heldAs, is.given]
  · have still := (h.facts p).still (fun there _ => there) fun address among => apart address fun mine => one (h.single _ _ _ among mine)
    cases p <;> first | exact absurd rfl one | exact still
rests_on Enrolled.quotiented
rests_on World.Settled.making

/-- Declarations without a block leave the blocks counted. -/
theorem World.Counted.each {added : List (Int × Entry)} (counted : world.Counted) (opens : world.Opens added) (blockless : ∀ one ∈ added, one.2.2 = none) : ∀ count, (world.grown (added.take count)).Counted
  | 0 => by simpa [World.grown] using counted
  | count + 1 => by
    have before := each counted opens blockless count
    cases is : added[count]? with
    | none => rwa [List.take_add_one, is, Option.toList_none, List.append_nil]
    | some one => rw [World.grown_next is, blockless one (List.mem_of_getElem? is)]; exact before.with (opens _ _ is).2
rests_on World.Counted.each
/-- What a type's values are held as, noted; the world stays. -/
theorem carrier_put (depth : Nat) (carrier id : Int) (state : State) (h : Enrolled world r state.objects) :
    Calls (checking depth) (key% "set (int, map<int, int>, int) -> ø") [.int carrier, .object r.heldAs.1, .int id] state (Right fun _ after => Goes world r state after) := by
  obtain ⟨keys, values, mapped⟩ := h.facts .heldAs
  refine (carriers_set depth (.int carrier) id state mapped).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
  obtain ⟨elsewhere, keys', values', mapped', -⟩ := given
  refine h.goes .heldAs elsewhere.globals elsewhere.world elsewhere.count (fun address apart => elsewhere.same _ fun one => apart ?_) ⟨keys', values', mapped'⟩
  simp only [Roll.places, spread, List.mem_cons] at one ⊢; exact .inr one
rests_on carrier_put
end Language.Kernel
