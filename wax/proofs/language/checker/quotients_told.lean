/- The statement that declares the quotients: it stands once, on an equality of the right shape, and adds four well-formed constants. -/
import quotients_noted
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
variable {world : World} {r : Roll} {equality : Int}

macro "quotients_key% " : term => `(key% "quotients_declared (Environment, Term) -> ø")
/-- The names the four constants get. -/
def Quotients.names : List String := ["quotient", "quotient.of", "quotient.lift", "quotient.induct"]
/-- The four declarations, for these ids. -/
def Quotients.Told (equality : Int) (ids : List Int) (entries : List Entry) (_ : List Object) (value : Value) : Prop :=
  (∃ address, value = .object address) ∧ ∃ a b c d, ids = [a, b, c, d] ∧ entries = Quotients.entries equality a b
/-- With each of the four the world stays settled. -/
theorem Quotients.granted (settled : world.Settled) (equal : world.Knows equality 1) : Grants true world Quotients.names (Quotients.Told equality) fun world declared => world.Settled ∧ Fit world [] 0 declared.type := by
  rintro ids entries objects value done entry - ⟨-, a, b, c, d, rfl, rfl⟩ is opens -
  have now := Quotients.settles (quotient := a) (maker := b) (lifter := c) (inducter := d) settled equal (done + 1) opens
  refine ⟨now, ?_⟩
  obtain ⟨id, there⟩ : ∃ id, (Quotients.parts equality a b c d)[done]? = some (id, entry) := by
    have low := (List.getElem?_eq_some_iff.mp is).1
    simp only [Quotients.entries, List.length_cons, List.length_nil] at low
    match done, is, low with
    | 0, is, _ | 1, is, _ | 2, is, _ | 3, is, _ => cases is; exact ⟨_, rfl⟩
  refine now.whole.types id _ ?_
  show (world.grown ((Quotients.parts equality a b c d).take (done + 1))).declared id = _
  rw [World.grown_next there]; exact World.with_here
rests_on Quotients.granted

/-- The check of one of the four: its type is typed, and what it rests on is noted. -/
theorem quotient_check (depth : Nat) {entry : Entry} {id : Int} {kept : Rests} {d : Value} {now : State} (settled : world.Settled) (fits : Fit world [] 0 entry.1.type) (h : Enrolled world (r.exactly kept) now.objects) (equipped : Equipped (r.exactly kept) now.globals now.objects) (says : Declares (r.seen now.objects) entry.1 d) :
    Calls (checking depth) (key% "λ (fn λ<Environment>, Declaration, int) -> int" ∈ "quotients_declared (Environment, Term) -> ø") [d, .int id] now (Right fun _ after => Goes world (r.noted kept id entry.Rests) now after) [((variable% "e" ∈ "quotients_declared (Environment, Term) -> ø"), .object r.record)] := by
  obtain ⟨locals, globals, objects, output⟩ := now
  obtain ⟨address, name, levels, type, kind, rfl, there, named, held, k⟩ := _root_.id says
  have raw := hide_sees there (by nofun)
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is raw, List.lookup]
  onward checker_comes (own := r.own) (state := State.mk _ _ _ _) (by exact h.ready equipped) (by exact named)
  rintro _ _ ⟨s, more, rfl, -, -, shares, rfl, stands, sees, outside⟩
  have h2 : Beside world [] s [] (objects ++ more) := .nothing (Stands.with_fewer (places := s.beside) stands (by simp) (by simp))
  have to2 : Sees (hide r.own objects) ((s.by []).seen (objects ++ more)) := Sees.then sees (Site.with_sees (places := s.beside) (fewer := []) (by simp))
  straight [part_is (Sees.more _ raw (by nofun)), List.lookup]
  onward Beside.level_known settled.whole depth (state := State.mk _ _ _ _) (by exact h2) (by exact shares.symm) (by exact held.seen to2) (by exact fits.known)
  rintro _ _ ⟨types3, objects3, rfl, since3, h3, level, rfl, -, -⟩
  have raw3 : Sees objects objects3 := h3.outlasts outside (Sees.then to2 since3.sees)
  have went := h.unchanged (state := State.mk locals globals objects output) (after := State.mk locals globals objects3 output) raw3 rfl rfl
  straight []
  ending rested_is (r := r) (entry := entry) (kept := kept) depth (now := State.mk _ _ _ _) (by exact went.enrolled) (by exact says.seen went.sees)
  rintro _ _ goes
  exact ⟨goes.globals, goes.output, Sees.then went.sees goes.sees, goes.enrolled⟩
rests_on quotient_check

/-- The four made for the ids given. -/
theorem quotient_entries (depth : Nat) {others : List Level} {x : Value} {now : State} {ids : List Int} {given : Nat} (h : Enrolled world r now.objects) (equipped : Equipped r now.globals now.objects) (kept : LevelsKept (r.seen now.objects) now.globals) (hx : Held (r.seen now.objects) (.constant equality others) x) (equal : world.Knows equality 1)
    (ids_there : (r.seen now.objects)[given]? = some (.list (ids.map .int))) (long : ids.length = Quotients.names.length) (free : ∀ id ∈ ids, world.declared id = none) :
    Calls (checking depth) (key% "λ (fn λ<Environment, Term>, list<int>) -> list<Declaration>") [.object given] now (Right fun value after => ∃ objects', after = { now with objects := objects' } ∧ Sees now.objects objects' ∧
      ∃ entries items, Items (r.seen objects') items value ∧ Paired (Readied (r.seen objects')) entries items ∧ Quotients.Told equality ids entries (r.seen objects') value)
      [((variable% "e" ∈ "quotients_declared (Environment, Term) -> ø"), .object r.record), ((variable% "equality" ∈ "quotients_declared (Environment, Term) -> ø"), x)] := by
  obtain ⟨locals, globals, objects, output⟩ := now
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, ids = [a, b, c, d] := by
    match ids, long with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  refine (ends_as_before (by rfl)).mpr (Calls.plainly (function := _) (by known) (by rfl) ?_)
  straight []
  ending quotient_parts_told depth (own := r.own) (quotient := a) (maker := b) (lifter := c) (inducter := d) (state := State.mk _ _ _ _) (by exact h.ready equipped) (by exact hx) (fun declared is => by obtain ⟨_, there, one⟩ := equal; rw [is] at there; cases there; exact one.symm) (by exact ids_there) (free a (by simp)) (free b (by simp)) (by exact kept)
  rintro value _ ⟨objects', rfl, sees, items, listed, paired⟩
  exact ⟨objects', rfl, sees, _, items, listed, paired, (let ⟨address, is, _⟩ := listed; ⟨address, is⟩), a, b, c, d, rfl, rfl⟩
rests_on quotient_entries

/-- What `quotients_declared` leaves: the first quotients of this world, on a family of the shape of equality, their four constants after all that were given, and the environment in the world with them. -/
def QuotientsLetIn (world : World) (r : Roll) (equality : Int) (state after : State) : Prop :=
  world.made = none ∧ (∃ block, world.block equality = some block ∧ block.Equates equality) ∧ ∃ added, added = Quotients.parts equality (world.given + 1) (world.given + 2) (world.given + 3) (world.given + 4) ∧
    world.Opens added ∧ ((world.grown added).making (world.given + 2)).Settled ∧ ((world.grown added).making (world.given + 2)).Counted ∧ world.Within ((world.grown added).making (world.given + 2)) ∧
    world.Fresh added ∧ Goes ((world.grown added).making (world.given + 2)) ((r.noting Entry.Rests added).having added) state after

/-- A family of the shape of equality takes one level. -/
theorem Block.Equates.knows (counted : world.Counted) (settled : world.Settled) {block : Block} (is : world.block equality = some block) (h : block.Equates equality) : world.Knows equality 1 := by
  obtain ⟨family, among, own⟩ := settled.owned _ _ is
  obtain ⟨-, ⟨declared, known, long, -⟩, -⟩ := counted _ _ is _ among own
  obtain ⟨_, _, _, levels, -⟩ := h
  exact ⟨declared, own ▸ known, by rw [long, levels]; rfl⟩

theorem kept_after {state after : State} (kept : LevelsKept (r.seen state.objects) state.globals) (goes : Goes world r state after) : LevelsKept (r.seen after.objects) after.globals := by
  obtain ⟨address, is, there⟩ := kept
  exact ⟨address, by rw [goes.globals]; exact is, goes.sees there (by nofun)⟩
/-- A constant made of an id, with no levels: it names the id. -/
theorem constant_named {own : Nat → Bool} {state : State} {list : Nat} (id : Int) (name : String) (old : Old own state.objects) (there : (hide own state.objects)[list]? = some (.list [])) :
    Calls exported (key% "constant (int, text, list<Level>) -> Term") [.int id, .text name, .object list] state (Right fun value after => ∃ more, after = { state with objects := state.objects ++ more } ∧ Named (hide own after.objects) id value) := by
  refine Calls.rightly (Calls.adds (own := own) (holds := fun objects value => Held objects (.constant id []) value) (Calls.among (places := own) (constant_made (levels := []) id name (State.hiding own state) ⟨list, rfl, there⟩) (fun sees held => held.seen sees) old)) ?_
  rintro value _ ⟨more, rfl, held⟩
  exact ⟨more, rfl, Named.is.mpr ⟨[], held⟩⟩
rests_on constant_named
/-- The record of the quotients. -/
theorem quotients_new (former made : Value) (state : State) :
    Calls exported (key% "Quotients (Term, Term) -> Quotients") [former, made] state (Right fun value after => value = .object state.objects.length ∧ after = { state with objects := state.objects ++ [.record "Quotients" [("former", former), ("made", made)]] }) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
/-- Where no promise waits under any of these names, what was given for them is new. -/
theorem Roll.Meant.free {names : List String} {ids : List Int} (h : r.Meant world names ids) (clear_ : ∀ name ∈ names, ∀ id, r.waits id → ¬ r.means name id) (long : ids.length = names.length) : ∀ id ∈ ids, world.declared id = none := fun id among => by
  obtain ⟨place, is⟩ := List.getElem?_of_mem among
  have name_is := List.getElem?_eq_getElem (show place < names.length by rw [← long]; exact (List.getElem?_eq_some_iff.mp is).1)
  exact (h place _ _ name_is is).resolve_right fun ⟨waits, means⟩ => clear_ _ (List.mem_of_getElem? name_is) _ waits means
/-- The statement adds the quotients once, as the rules allow. -/
theorem quotients_declared_goes (settled : world.Settled) (counted : world.Counted) (clear_ : ∀ name ∈ Quotients.names, ∀ id, r.waits id → ¬ r.means name id) (depth : Nat) {others : List Level} {x : Value} {state : State} (h : Enrolled world r state.objects) (equipped : Equipped r state.globals state.objects) (kept : LevelsKept (r.seen state.objects) state.globals)
    (hx : Held (r.seen state.objects) (.constant equality others) x) : Calls (checking depth) (quotients_key%) [.object r.record, x] state (Right fun _ after => QuotientsLetIn world r equality state after) := by
  obtain ⟨locals0, globals, objects, output⟩ := state
  obtain ⟨fields, record_there, is⟩ := h.facts .record
  obtain ⟨-, -, quotients, -, -, quotients_is, -, -, unmade, -⟩ := id is.speaks
  have rule_text : Gives exported (key% "QUOTIENTS () -> text") [] (.text "quotients") := by word_does []
  have former_text : Gives exported (key% "QUOTIENT () -> text") [] (.text "quotient") := by word_does []
  have maker_text : Gives exported (key% "QUOTIENT_OF () -> text") [] (.text "quotient.of") := by word_does []
  have lift_text : Gives exported (key% "QUOTIENT_LIFT () -> text") [] (.text "quotient.lift") := by word_does []
  have induct_text : Gives exported (key% "QUOTIENT_INDUCT () -> text") [] (.text "quotient.induct") := by word_does []
  refine Calls.right (function := function% "quotients_declared (Environment, Term) -> ø") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is record_there, quotients_is]
  obtain ⟨rfl, unmade⟩ | ⟨address, _, _, _, rfl, -⟩ := unmade
  rotate_left
  · straight [↓(quotients_missing (.inr ⟨⟨address, rfl⟩, rfl⟩)).calls, ↓(inverted _).calls]
    exact ⟨refused_never (by rfl), by easily⟩
  straight [↓(quotients_missing (.inl ⟨rfl, rfl⟩)).calls, ↓(inverted _).calls, ↓rule_text.calls]
  have ready := h.ready equipped
  obtain ⟨prop, prop_is, prop_held⟩ := equipped.constants.prop
  onward equality_checked_told depth (State.mk _ _ _ _) (by exact Shows.rolled) (by exact ready.tells) hx (by exact prop_is) (by exact prop_held.seen hide_sees)
  rintro _ _ ⟨more, rfl, block, block_is, equates⟩
  have equal := Block.Equates.knows counted settled block_is equates
  straight [↓former_text.calls, ↓maker_text.calls, ↓lift_text.calls, ↓induct_text.calls]
  have went : Goes world r (State.mk locals0 globals objects output) (State.mk locals0 globals (objects ++ more ++ [.list (Quotients.names.map .text)]) output) := h.grows (more ++ [.list (Quotients.names.map .text)]) (by simp)
  have names_there : (r.seen (objects ++ more ++ [.list (Quotients.names.map .text)]))[objects.length + more.length]? = some (.list (Quotients.names.map .text)) := by
    rw [List.append_assoc, Roll.seen, hide_more fun address is => let ⟨p, among⟩ := Roll.own_is.mp is; h.inside p _ among, List.getElem?_append_right (by simp [hide])]; simp [hide]
  onward (declared_together_goes depth true (names := Quotients.names) (says := Quotients.Told equality) (lets := fun world declared => world.Settled ∧ Fit world [] 0 declared.type) (on := Entry.Rests) (state := State.mk _ _ _ _) (fun _ is => is) (fun is => is.1) (by exact went.enrolled) (by exact names_there)
    (fun less _ now ids given goes long free ids_there => by
      have goes := went.then goes.wherever
      exact quotient_entries less goes.enrolled (equipped.after goes) (kept_after kept goes) (hx.seen goes.sees) equal ids_there long (free.free clear_ long))
    (Quotients.granted settled equal)
    (fun less _ world waits now entry id kept d told goes says => quotient_check (r := { r with waits }) less told.1 told.2 goes.enrolled ((Equipped.seen (r := { r with waits }) (state := State.mk locals0 globals objects output) (equipped.keeping (keeps := r.keeps)) (went.anew goes.wherever).globals (went.anew goes.wherever).sees).keeping) says)).keeps
  rintro _ ⟨_, globals', objects2, output'⟩ ⟨⟨ids, entries, -, long, ⟨-, a, b, c, d, rfl, rfl⟩, opens, next, meant, vacant, goes⟩, rfl⟩
  have fresh_ := vacant.fresh fun one among => meant.free clear_ long _ (List.of_mem_zip among).1
  have so_far := went.anew goes.wherever
  obtain ⟨given_is, each⟩ := next rfl
  have given_is : (world.grown ([a, b, c, d].zip (Quotients.entries equality a b))).given = world.given + 4 := given_is
  obtain rfl : a = world.given + 1 := by have := each 0 a (by simp [Quotients.entries]) rfl; omega
  obtain rfl : b = world.given + 2 := by have := each 1 b (by simp [Quotients.entries]) rfl; omega
  obtain rfl : c = world.given + 3 := by have := each 2 c (by simp [Quotients.entries]) rfl; omega
  obtain rfl : d = world.given + 4 := by have := each 3 d (by simp [Quotients.entries]) rfl; omega
  obtain ⟨rfl, rfl⟩ : globals' = globals ∧ output' = output := ⟨so_far.globals, so_far.output⟩
  dsimp only at so_far
  obtain ⟨fields2, there2, is2⟩ := so_far.enrolled.facts .record
  obtain ⟨items, log_there, -, -, -, log_long⟩ := so_far.enrolled.facts .log
  have size_is : ∀ locals, Calls exported (key% "size (Environment) -> int") [.object r.record] (State.mk locals globals' objects2 output') (Right fun value after => value = .int (world.given + 4) ∧ after = State.mk locals globals' objects2 output') := fun locals => by
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is there2, is2.log]
    refine (declaration_list_count _ (by exact log_there) _).mpr ?_
    have : ((items.length : Nat) : Int) = world.given + 4 := by omega
    exact ⟨by rw [this], rfl⟩
  straight []
  onward size_is _
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  refine (text_list_count _ (by exact hide_sees (goes.sees names_there (by nofun)) (by nofun)) _).mpr ?_
  straight [↓(added _ _).calls, ↓(subtracted _ _).calls, ↓former_text.calls, ↓maker_text.calls]
  have old {world : World} {r : Roll} {objects : List Object} (h : Enrolled world r objects) : Old r.own objects := fun address is => let ⟨p, among⟩ := Roll.own_is.mp is; h.inside p _ among
  have fresh {world : World} {r : Roll} {objects : List Object} (h : Enrolled world r objects) {at_ : Nat} (object : Object) (is : at_ = objects.length) : (r.seen (objects ++ [object]))[at_]? = some object := by
    subst is
    rw [Roll.seen, hide_more fun address is => old h address is, List.getElem?_append_right (by simp [hide])]; simp [hide]
  have went1 := so_far.enrolled.grows (state := State.mk locals0 globals' objects2 output') [.list []] rfl
  onward constant_named (own := r.own) (state := State.mk _ _ _ _) _ _ (by exact (old went1.enrolled :)) (by exact fresh so_far.enrolled _ (by simp))
  rintro former _ ⟨more1, rfl, -⟩
  have went2 := went1.enrolled.grows (state := State.mk locals0 globals' _ output') more1 rfl
  straight [↓(added _ _).calls, ↓maker_text.calls]
  have went3 := went2.enrolled.grows (state := State.mk locals0 globals' _ output') [.list []] rfl
  onward constant_named (own := r.own) (state := State.mk _ _ _ _) _ _ (by exact (old went3.enrolled :)) (by exact fresh went2.enrolled _ (by simp; omega))
  rintro made _ ⟨more2, rfl, made_named⟩
  rw [show (world.given : Int) + 4 - Quotients.names.length + 2 = world.given + 2 by simp only [Quotients.names, List.length_cons, List.length_nil]; omega] at made_named
  have went4 := went3.enrolled.grows (state := State.mk locals0 globals' _ output') more2 rfl
  straight []
  onward quotients_new former made _
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  have went5 := went4.enrolled.grows (state := State.mk locals0 globals' _ output') [.record "Quotients" [("former", former), ("made", made)]] rfl
  obtain ⟨fields5, there5, is5⟩ := went5.enrolled.facts .record
  have there5 : (objects2 ++ [Object.list []] ++ more1 ++ [Object.list []] ++ more2 ++ [Object.record "Quotients" [("former", former), ("made", made)]])[r.record]? = some (.record "Environment" fields5) := there5
  rw [changed_is there5 _ _ _ rfl]
  have went6 : Goes _ ((r.noting _ _).having _) (State.mk locals0 globals' (objects2 ++ [Object.list []] ++ more1 ++ [Object.list []] ++ more2 ++ [Object.record "Quotients" [("former", former), ("made", made)]]) output') (State.mk locals0 globals' ((objects2 ++ [Object.list []] ++ more1 ++ [Object.list []] ++ more2 ++ [Object.record "Quotients" [("former", former), ("made", made)]]).set r.record (.record "Environment" (replaced "quotients" (.object (objects2.length + 1 + more1.length + 1 + more2.length)) fields5))) output') :=
    went5.enrolled.quotiented (former := former) (made := made) (maker := world.given + 2) is5 (by exact fresh (at_ := objects2.length + 1 + more1.length + 1 + more2.length) went4.enrolled _ (by simp; try omega)) (by have := made_named.seen went5.sees; exact this) rfl
  revert went6
  generalize (objects2 ++ [Object.list []] ++ more1 ++ [Object.list []] ++ more2 ++ [Object.record "Quotients" [("former", former), ("made", made)]]).set r.record _ = objects6
  intro went6
  obtain ⟨fields6, there6, is6⟩ := went6.enrolled.facts .record
  have carrier : Gives exported (key% "QUOTIENT_CARRIER () -> int") [] (.int 1) := by word_does []
  straight [part_is there6, is6.heldAs, ↓carrier.calls, ↓(added _ _).calls]
  onward carrier_put (r := (r.noting Entry.Rests _).having _) depth _ _ (State.mk _ _ _ _) (by exact went6.enrolled)
  rintro _ ⟨_, _, _, _⟩ went7
  have last := so_far.then (went1.then (went2.then (went3.then (went4.then (went5.then (went6.then went7.wherever)))))).wherever
  straight []
  have settled' := settled.each (added := Quotients.parts equality (world.given + 1) (world.given + 2) (world.given + 3) (world.given + 4)) opens (fun place one is => let ⟨a, b, c⟩ := Quotients.formed (count := 4) equal opens place one is; ⟨a, b.1, b.2, c _⟩) 4
  have within := opens.within
  refine ⟨unmade, ⟨block, block_is, equates⟩, _, rfl, opens, World.Settled.making settled' _, ?_, within.then (World.making_within ?_ _), fresh_, last.globals, last.output, last.sees, last.enrolled⟩
  · exact counted.each opens (by simp [Quotients.entries]) 4
  · exact World.grown_made.trans unmade
rests_on quotients_declared_goes
end Language.Kernel
