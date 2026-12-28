/- What the environment keeps of a function bound to a shortcut: it goes on in the world that computes the function at once. -/
import enrolling
import quotient_settled
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
variable {world : World} {r : Roll}

/-- The world where this function is computed as the shortcut. -/
def World.binding (world : World) (id : Int) (kind : Shortcut) : World := { world with shortcut := fun other one => other = id ∧ one = kind ∨ world.shortcut other one }
theorem World.binding_within (id : Int) (kind : Shortcut) : world.Within (world.binding id kind) :=
  ⟨fun is => ⟨_, is, .inr rfl⟩, (·), .inr, (·), (·), (·), (·), (·)⟩
/-- The world whose counts are these. -/
def World.numbering (world : World) (counting : Counting) : World := { world with counting := some counting }
/-- The world whose int has these two cases. -/
def World.signing (world : World) (natural negative : Term) : World := { world with signs := some (natural, negative) }
/-- A shortcut is nothing that well-formed terms ask of. -/
theorem fit_binding {id : Int} {kind : Shortcut} {types : List Term} : ∀ {depth : Nat} {term : Term}, Fit (world.binding id kind) types depth term ↔ Fit world types depth term := by
  intro depth term
  induction term generalizing depth <;> simp_all [Fit, World.binding]
theorem World.Settled.binding (settled : world.Settled) (id : Int) (kind : Shortcut) : (world.binding id kind).Settled := by
  have fits {types : List Term} {depth : Nat} {term : Term} (h : Fit world types depth term) : Fit (world.binding id kind) types depth term := fit_binding.mpr h
  have whole := settled.whole
  exact {
    whole := {
      unnamed := whole.unnamed, types := fun _ _ is => fits (whole.types _ _ is), values := fun _ _ _ is kind => fits (whole.values _ _ _ is kind), rules := fun _ _ _ is kind _ among => fits (whole.rules _ _ _ is kind _ among),
      cases := whole.cases, singles := whole.singles, made := whole.made, plain := whole.plain, truths := fun _ _ is => ⟨fits (whole.truths _ _ is).1, fits (whole.truths _ _ is).2⟩, counting := fun _ is _ among => fits (whole.counting _ is _ among), signs := fun _ _ is => ⟨fits (whole.signs _ _ is).1, fits (whole.signs _ _ is).2⟩,
      structures := fun _ _ is => ⟨fits (whole.structures _ _ is).1, (whole.structures _ _ is).2⟩, literals := fun _ is => fits (whole.literals _ is), bare := whole.bare, families := whole.families }
    types := settled.types, values := settled.values, rules := settled.rules, truths := settled.truths, counting := settled.counting, signs := settled.signs, structures := settled.structures, literals := settled.literals, owned := settled.owned, owners := settled.owners }
rests_on World.Settled.binding

/-- The roll whose record of the counts is so and whose list of bound functions holds these. -/
def Roll.counting (r : Roll) (address list : Nat) (held : List (String × Value)) (items : List Value) : Roll := { r with counts := [(address, .record "Numbers" held), (list, .list items)] }
theorem Roll.counting_places {address list : Nat} {held : List (String × Value)} {items : List Value} (held' : List (String × Value)) (items' : List Value) (is : r.counts = [(address, .record "Numbers" held), (list, .list items)]) (p : Part) : (r.counting address list held' items').places p = r.places p := by
  cases p <;> first | rfl | simp [Roll.places, Roll.counting, is]
theorem Roll.counting_own {address list : Nat} {held : List (String × Value)} {items : List Value} (held' : List (String × Value)) (items' : List Value) (is : r.counts = [(address, .record "Numbers" held), (list, .list items)]) : (r.counting address list held' items').own = r.own := by
  funext place; simp only [Roll.own, Roll.counting_places held' items' is]

theorem Reads.replaced {objects : List Object} {fields : List (String × Value)} {field other : String} {term : Term} (value : Value) (apart : field ≠ other) (h : Reads objects fields field term) : Reads objects (replaced other value fields) field term := by
  obtain ⟨at_, is, held⟩ := h
  exact ⟨at_, by rw [lookup_replaced, ite_eq_right apart, is], held⟩
/-- A bound function put to the others: the environment goes on in the world where it is computed so. -/
theorem Enrolled.bound {objects : List Object} {address list bound : Nat} {held : List (String × Value)} {items : List Value} {id : Int} {kind : Shortcut} {function statements : Value} {terms : List Term} (h : Enrolled world r objects)
    (is : r.counts = [(address, .record "Numbers" held), (list, .list items)]) (record : (r.seen objects)[bound]? = some (.record "BoundFunction" [("function", function), ("kind", .case kind.named []), ("statements", statements)]))
    (named : Named (r.seen objects) id function) (apart : id ≠ 0) (written : AllHeld (r.seen objects) terms statements) :
    let held' := replaced "shortcuts" (.object list) held
    let r' := r.counting address list held' (items ++ [.object bound])
    let objects' := (objects.set list (.list (items ++ [.object bound]))).set address (.record "Numbers" held')
    r'.seen objects' = r.seen objects ∧ Enrolled (world.binding id kind) r' objects' := by
  intro held' r' objects'
  have places := Roll.counting_places held' (items ++ [.object bound]) is
  have mine : list ∈ r.places .counts := by simp [Roll.places, is]
  have first : address ∈ r.places .counts := by simp [Roll.places, is]
  have else_ : ∀ place, place ∉ r.places .counts → objects'[place]? = objects[place]? := fun place other => (set_apart fun one => other (by simp only [List.mem_singleton] at one; exact one ▸ first)).trans (set_apart fun one => other (by simp only [List.mem_singleton] at one; exact one ▸ mine))
  have long : objects'.length = objects.length := by simp [objects']
  have seen : r'.seen objects' = r.seen objects := by
    have own : r'.own = r.own := Roll.counting_own _ _ is
    have := Roll.seen_same .counts long else_
    simpa only [Roll.seen, own] using this
  obtain ⟨distinct, stands⟩ := h.facts .counts
  rw [is] at distinct stands
  have listing : Listing r'.counts objects' := by
    refine ⟨distinct, fun one among => ?_⟩
    have two : address ≠ list := by simpa using distinct
    simp only [r', Roll.counting, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · exact ⟨List.getElem?_set_self (by simpa using h.inside .counts address first), by nofun⟩
    · exact ⟨(List.getElem?_set_ne two).trans (List.getElem?_set_self (h.inside .counts list mine)), by nofun⟩
  refine ⟨seen, fun p q place one two => h.single p q place (places p ▸ one) (places q ▸ two), fun p place among => long ▸ h.inside p place (places p ▸ among), fun p => ?_⟩
  rw [seen]
  by_cases one : p = .counts
  · subst one; exact listing
  have still := (h.facts p).still (fun there _ => there) fun place among => else_ place fun counts => one (h.single _ _ _ among counts)
  cases p with
  | counts => exact absurd rfl one
  | record =>
    obtain ⟨fields, there, says⟩ := still
    refine ⟨fields, there, says.log, says.kept, says.courses, says.bridges, says.promised, says.ids, says.outer, says.core, says.axioms, says.taken, says.called, says.heldAs, ?_, says.given, ?_, says.strict⟩
    · obtain ⟨literals, numbers, quotients, a, b, c, d, e, f, integers, i, j, k, l⟩ := says.speaks
      refine ⟨literals, numbers, quotients, a, b, c, d, ?_, f, integers, i, j, k, l⟩
      rcases e with ⟨none_, uncounted⟩ | ⟨counting, counted, address', words, shortcuts, truth, equality, rfl, stood, e1, e2, e3, e4, e5, at_, ⟨list', items', rfl, listed, each⟩, e6, e7, e8, e9⟩
      · exact .inl ⟨none_, uncounted⟩
      have shows : Shows r.counts (r.seen objects) objects := ⟨hide_sees, by rw [is]; exact fun one among => (stands one among).1⟩
      rcases says.rolled with ⟨none_, -⟩ | ⟨address'', held', list'', items'', numbers_at, same, shortcuts_at⟩
      · cases b.symm.trans none_
      rw [is] at same
      simp only [List.cons.injEq, Prod.mk.injEq, Object.record.injEq, Object.list.injEq, and_true, true_and] at same
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := same
      cases b.symm.trans numbers_at
      cases (stood _ shows).symm.trans (stands _ (.head _)).1
      cases at_.symm.trans shortcuts_at
      cases (listed _ shows).symm.trans (stands _ (.tail _ (.head _))).1
      refine .inr ⟨counting, counted, address, held', _, truth, equality, rfl, fun _ shows => shows.roll _ (.head _), e1.replaced _ (by decide), e2.replaced _ (by decide), e3.replaced _ (by decide), e4.replaced _ (by decide), e5.replaced _ (by decide), by rw [lookup_replaced, ite_eq_left rfl], ⟨list, items ++ [.object bound], rfl, fun _ shows => shows.roll _ (.tail _ (.head _)), fun item among => ?_⟩, e6.replaced _ (by decide), e7.replaced _ (by decide), e8, e9⟩
      rcases List.mem_append.mp among with before | now
      · obtain ⟨bound, function, statements, id, shortcut, is, record, named, apart, known, held⟩ := each item before
        exact ⟨bound, function, statements, id, shortcut, is, record, named, apart, .inr known, held⟩
      · exact ⟨bound, function, statements, id, kind, List.mem_singleton.mp now, record, named, apart, .inl ⟨rfl, rfl⟩, terms, written⟩
    · rcases says.rolled with ⟨-, none_⟩ | ⟨address'', held', list'', items'', numbers_at, same, shortcuts_at⟩
      · rw [is] at none_; cases none_
      · rw [is] at same
        simp only [List.cons.injEq, Prod.mk.injEq, Object.record.injEq, Object.list.injEq, and_true, true_and] at same
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := same
        exact .inr ⟨address, held', list, _, numbers_at, rfl, by rw [lookup_replaced, ite_eq_left rfl]⟩
  | _ => exact still
rests_on Enrolled.bound
end Language.Kernel
