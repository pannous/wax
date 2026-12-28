/- Objects that change beside a checker at work and are not the checker's own: hidden like those, they leave all as it stands; and no function of the checker changes them. -/
import standing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World} {types types' : List Term} {s : Site} {objects after : List Object}

/-- The same checker, with these objects changing beside it. -/
def Site.with (s : Site) (places : List Nat) : Site := { s with beside := places }
theorem Site.with_owned {s : Site} {places : List Nat} : (s.with places).owned = (s.with []).owned ++ places := by simp [Site.with, Site.owned, Site.naming]
/-- All that stands is told by the objects that do not change and by the checker's own. -/
theorem Stands.moved (h : Stands world types s objects) {places : List Nat} (sees : Sees (s.seen objects) ((s.with places).seen after)) (same : ∀ address ∈ (s.with []).owned, after[address]? = objects[address]?)
    (apart : (s.with places).owned.Nodup) (inside : ∀ address ∈ (s.with places).owned, address < after.length) (maps : ∀ map ∈ s.maps, (s.with places).own map = false) : Stands world types (s.with places) after := by
  have stays {address : Nat} {object : Object} (out : s.own address = false) (there : objects[address]? = some object) (shown : object ≠ .hidden) : after[address]? = some object :=
    hide_sees (sees (by simp [Site.seen, hide, there, out]) shown) shown
  have maps_ {kind : String} {keys : List Int} {values : List Value} {map : Nat} {held : Nat × Nat × Nat} (h : MapOf kind objects keys values map held) (out : s.own map = false)
      (same : ∀ address ∈ among held, after[address]? = objects[address]?) : MapOf kind after keys values map held := by
    obtain ⟨a, b, c, ⟨slots, all, d⟩, rest⟩ := h
    exact ⟨stays out a (by nofun), (same _ (by simp)).trans b, (same _ (by simp)).trans c, ⟨slots, all, (same _ (by simp)).trans d⟩, rest⟩
  have remembers {good : Term → Term → Prop} {memory map : Nat} {held : Nat × Nat × Nat} (h : Remembers s.own objects good memory map held) (out : s.own map = false)
      (mine : ∀ address ∈ among held, address ∈ (s.with []).owned) : Remembers (s.with places).own after good memory map held := by
    obtain ⟨there, ⟨keys, values, mapped, each⟩, _⟩ := h
    have own (address : Nat) (at_ : address ∈ among held) : (s.with places).own address = true := Site.own_is.mpr (by rw [Site.with_owned]; exact List.mem_append_left _ (mine _ at_))
    refine ⟨sees there (by nofun), ⟨keys, values, maps_ mapped out fun address at_ => same _ (mine _ at_), fun value is => ?_⟩, own _ (by simp), own _ (by simp), own _ (by simp)⟩
    obtain ⟨address, items, rfl, listed, all⟩ := (each value is).seen sees
    exact ⟨address, items, rfl, listed, all⟩
  have checking := h.checking
  have out := checking.maps
  refine ⟨⟨apart, inside, maps, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h.tells.seen sees, let ⟨rows, is, there⟩ := h.rows; ⟨rows, is, there.seen sees⟩, h.constants.seen sees, let ⟨names, is⟩ := h.levels; ⟨names, is.seen sees⟩⟩
  · obtain ⟨steps, budget, depth, fields, there, is⟩ := checking.recorded
    exact ⟨steps, budget, depth, fields, (same s.checker (by simp [Site.owned, Site.with])).trans there, is⟩
  · obtain ⟨⟨items, there, long, each⟩, before⟩ := checking.supposed
    refine ⟨⟨items, (same s.hypotheses (by simp [Site.owned, Site.with])).trans there, long, fun place value is => ?_⟩, before⟩
    obtain ⟨type, address, binder, x, at_, rfl, record, held⟩ := each place value is
    exact ⟨type, address, binder, x, at_, rfl, sees record (by nofun), held.seen sees⟩
  · obtain ⟨items, there, each⟩ := checking.judging
    refine ⟨items, (same s.judgements (by simp [Site.owned, Site.with])).trans there, fun value is => ?_⟩
    obtain ⟨term, type, ⟨address, x, y, rfl, record, hx, hy⟩, rest⟩ := each value is
    exact ⟨term, type, ⟨address, x, y, rfl, sees record (by nofun), hx.seen sees, hy.seen sees⟩, rest⟩
  · exact remembers checking.heads (out s.headsMap (by simp [Site.maps])) fun address at_ => (s.with []).heads_owned at_
  · exact remembers checking.equalities (out s.equalitiesMap (by simp [Site.maps])) fun address at_ => (s.with []).equalities_owned at_
  · obtain ⟨keys, values, mapped, each⟩ := checking.indexed
    exact ⟨keys, values, maps_ mapped (out s.judgedMap (by simp [Site.maps])) fun address at_ => same _ ((s.with []).judged_owned at_), fun value is => let ⟨address, ints, at_, there⟩ := each value is; ⟨address, ints, at_, sees there (by nofun)⟩⟩
  · have naming := checking.naming
    refine ⟨?_, fun one among => (same one.1 ((s.with []).naming_owned (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem among))))).trans (naming.2 one among)⟩
    show match s.named with | none => True | some (map, held) => ∃ keys values, MapOf "map<int, bool>" after keys values map held
    rcases named : s.named with _ | ⟨map, held⟩
    · trivial
    · simp only [Naming, named] at naming
      obtain ⟨⟨keys, values, mapped⟩, -⟩ := naming
      exact ⟨keys, values, maps_ mapped (out map (by simp [Site.maps, named])) fun address at_ => same address ((s.with []).naming_owned (by simp only [Site.naming, Site.with, named, List.mem_append]; exact .inl at_))⟩
rests_on Stands.moved
/-- A checker still stands when an object that changes is made beside it. -/
theorem Stands.with {places : List Nat} (h : Stands world types (s.with places) objects) (more : List Object) {place : Nat} (high : objects.length ≤ place) (low : place < (objects ++ more).length) : Stands world types (s.with (place :: places)) (objects ++ more) := by
  have old := h.checking.inside
  have owns {address : Nat} : (s.with (place :: places)).own address = ((s.with places).own address || decide (address = place)) := by
    have : address ∈ (s.with (place :: places)).owned ↔ address ∈ (s.with places).owned ∨ address = place := by
      rw [Site.with_owned (places := place :: places), Site.with_owned (places := places)]; simp only [List.mem_append, List.mem_cons, or_assoc]; exact or_congr_right (or_comm)
    simp only [Site.own, this, Bool.decide_or]
  refine Stands.moved (s := s.with places) h (places := place :: places) ?_ (fun address at_ => List.getElem?_append_left (old address (by rw [Site.with_owned]; exact List.mem_append_left _ at_))) ?_ ?_ ?_
  · intro address object there shown
    have within := (List.getElem?_eq_some_iff.mp there).1
    have within : address < objects.length := by simpa [Site.seen, hide] using within
    simp only [Site.seen, hide, List.getElem?_mapIdx, List.getElem?_append_left within] at there ⊢
    show Option.map (fun object => if (s.with (place :: places)).own address = true then _ else object) _ = _
    rw [owns, decide_eq_false (by omega), Bool.or_false]; exact there
  · show (s.with (place :: places)).owned.Nodup
    have apart := h.checking.apart
    rw [Site.with_owned] at old apart ⊢
    rw [List.nodup_append] at apart ⊢
    exact ⟨apart.1, List.nodup_cons.mpr ⟨fun at_ => by have := old place (List.mem_append_right _ at_); omega, apart.2.1⟩, fun address at_ other is => by
      rcases List.mem_cons.mp is with rfl | is
      · have := old address (List.mem_append_left _ at_); omega
      · exact apart.2.2 address at_ other is⟩
  · show ∀ address ∈ (s.with (place :: places)).owned, _
    rw [Site.with_owned]; rw [Site.with_owned] at old; intro address at_
    have wide : (objects ++ more).length = objects.length + more.length := List.length_append
    rcases List.mem_append.mp at_ with at_ | at_
    · have := old address (List.mem_append_left _ at_); omega
    · rcases List.mem_cons.mp at_ with rfl | at_
      · exact low
      · have := old address (List.mem_append_right _ at_); omega
  · intro map among
    show (s.with (place :: places)).own map = false
    rw [owns, h.checking.maps map among, Bool.false_or]
    have : map < objects.length := by
      have checking := h.checking
      have before {map : Nat} {object : Object} (there : objects[map]? = some object) := (List.getElem?_eq_some_iff.mp there).1
      simp only [Site.maps, List.mem_cons] at among
      rcases among with rfl | rfl | rfl | among
      · obtain ⟨_, ⟨_, _, mapped, _⟩, _⟩ := checking.heads; exact before mapped.1
      · obtain ⟨_, ⟨_, _, mapped, _⟩, _⟩ := checking.equalities; exact before mapped.1
      · obtain ⟨_, _, mapped, _⟩ := checking.indexed; exact before mapped.1
      · have naming := checking.naming.1
        split at naming
        · next none => rw [none] at among; simp at among
        · next map' _ some_ => rw [some_] at among; obtain rfl : map = map' := by simpa using among
                               obtain ⟨_, _, mapped⟩ := naming; exact before mapped.1
    exact decide_eq_false (by omega)
theorem Site.with_fewer {fewer places : List Nat} (within : ∀ place ∈ fewer, place ∈ places) {address : Nat} (is : (s.with fewer).own address = true) : (s.with places).own address = true := by
  rw [Site.own_is, Site.with_owned, List.mem_append] at is ⊢; exact is.imp_right (within address)
theorem Site.with_sees {fewer places : List Nat} (within : ∀ place ∈ fewer, place ∈ places) : Sees ((s.with places).seen objects) ((s.with fewer).seen objects) := by
  intro address object there shown
  simp only [Site.seen, hide, List.getElem?_mapIdx, Option.map_eq_some_iff] at there ⊢
  obtain ⟨object', at_, is⟩ := there
  refine ⟨object', at_, ?_⟩
  split at is
  · exact absurd is.symm shown
  · next no => exact (ite_eq_right (c := (s.with fewer).own address = true) fun yes => no (Site.with_fewer within yes)).trans is
/-- And when fewer of them change. -/
theorem Stands.with_fewer {fewer places : List Nat} (h : Stands world types (s.with places) objects) (within : ∀ place ∈ fewer, place ∈ places) (apart : fewer.Nodup) : Stands world types (s.with fewer) objects := by
  refine Stands.moved (s := s.with places) h (places := fewer) (Site.with_sees within) (fun _ _ => rfl) ?_ ?_ ?_
  · have old := h.checking.apart; rw [Site.with_owned, List.nodup_append] at old
    show (s.with fewer).owned.Nodup
    rw [Site.with_owned, List.nodup_append]
    exact ⟨old.1, apart, fun address at_ other is => old.2.2 address at_ other (within other is)⟩
  · intro address at_; exact h.checking.inside address (Site.own_is.mp (Site.with_fewer within (Site.own_is.mpr at_)))
  · intro map among
    have := h.checking.maps map among
    rcases own : (s.with fewer).own map
    · exact own
    · rw [Site.with_fewer within own] at this; cases this
/-- One of them changes: all stands. -/
theorem Stands.changes {places : List Nat} {place : Nat} (h : Stands world types (s.with places) objects) (among_ : place ∈ places) (object : Object) : Since world types (s.with places) objects types (objects.set place object) := by
  have mine : place ∈ (s.with places).owned := by rw [Site.with_owned]; exact List.mem_append_right _ among_
  have grown : Grown (State.mk [] [] objects {}) (State.mk [] [] (objects.set place object) {}) [place] := ⟨rfl, rfl, rfl, by simp, fun address _ is => by simp at is; exact List.getElem?_set_ne (Ne.symm is)⟩
  have ours : ∀ address ∈ [place], address ∈ (s.with places).owned := by simpa using mine
  have apart : ∀ address ∈ (s.with []).owned, address ∉ [place] := by
    have := h.checking.apart; rw [Site.with_owned, List.nodup_append] at this
    exact fun address at_ is => this.2.2 _ at_ _ among_ (by simpa using is)
  have next := h.checking.but [] (h.checking.still rfl grown ours) (.inl (apart _ (by simp [Site.owned, Site.with]))) (.inl ⟨apart _ (by simp [Site.owned, Site.with]), rfl⟩) (.inl (apart _ (by simp [Site.owned, Site.with])))
    (.inl fun address at_ => apart _ ((s.with []).heads_owned at_)) (.inl fun address at_ => apart _ ((s.with []).equalities_owned at_)) (.inl fun address at_ => apart _ ((s.with []).judged_owned at_)) (.inr ?_)
  · simpa using Since.of (more := []) h grown ours rfl next
  · have naming := h.checking.naming
    unfold Naming at naming ⊢
    refine ⟨?_, fun one among => (List.getElem?_set_ne fun same => apart one.1 ((s.with []).naming_owned (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem among)))) (by simp [same])).trans (naming.2 one among)⟩
    replace naming := naming.1
    split at naming
    · trivial
    · next map held is =>
      obtain ⟨keys, values, a, b, c, ⟨slots, all, d⟩, rest⟩ := naming
      have at_ : ∀ address ∈ among held, (objects.set place object)[address]? = objects[address]? := fun address at_ => List.getElem?_set_ne fun same => apart address ((s.with []).naming_owned (by
        have : s.named = some (map, held) := is
        simp only [Site.naming, this, Site.with, List.mem_append]; exact .inl at_)) (by simp [same])
      exact ⟨keys, values, (List.getElem?_set_ne (fun same => by have := h.checking.maps map (by simp [Site.maps, is]); rw [← same, (s.with places).own_is.mpr mine] at this; cases this)).trans a, (at_ _ (by simp)).trans b, (at_ _ (by simp)).trans c, ⟨slots, all, (at_ _ (by simp)).trans d⟩, rest⟩
/-- What a call leaves is all that any account of it says. -/
theorem _root_.Language.Forms.Calls.both {program : Program} {key : String} {values : List Value} {state : State} {post post' : Post} {held : List (String × Value)} (h : Calls program key values state post held) (g : Calls program key values state post' held) :
    Calls program key values state (fun outcome after => post outcome after ∧ post' outcome after) held := by
  rcases h with far | ⟨function, after, outcome, known, fits, ends, ended, holds⟩
  · exact .inl far
  rcases g with far | ⟨function', after', outcome', known', _, ends', _, holds'⟩
  · exact .inl far
  cases known.symm.trans known'
  obtain ⟨rfl, rfl⟩ := ends_once ends ends'
  exact .inr ⟨function, after, outcome, known, fits, ends, ended, holds, holds'⟩

/-! ### Objects beside, each as it is now -/

/-- The checker with these objects changing beside it. -/
abbrev Site.by (s : Site) (held : List (Nat × Object)) : Site := s.with (held.map (·.1))
/-- These objects change beside the checker, and are this now. -/
structure Beside (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (objects : List Object) : Prop where
  stands : Stands world types (s.by held) objects
  there : ∀ one ∈ held, objects[one.1]? = some one.2
  shown : ∀ one ∈ held, one.2 ≠ .hidden
/-- What a function of the checker comes to beside them: as before, and they are as they were. -/
def ComesBeside (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (state : State) (gives : List Term → List Object → Value → Prop) : Post := Right fun value after =>
  ∃ types' objects', after = { state with objects := objects' } ∧ Since world types (s.by held) state.objects types' objects' ∧ Beside world types' s held objects' ∧ gives types' ((s.by held).seen objects') value
variable {held : List (Nat × Object)}
theorem Beside.is (h : Beside world types s held objects) {place : Nat} {object : Object} (among : (place, object) ∈ held) : objects[place]? = some object := h.there _ among
theorem Beside.free (h : Beside world types s held objects) {one : Nat × Object} (among : one ∈ held) : (s.with []).own one.1 = false := by
  have := h.stands.checking.apart; rw [Site.with_owned, List.nodup_append] at this
  rcases own : (s.with []).own one.1
  · rfl
  · exact absurd rfl (this.2.2 _ (Site.own_is.mp own) one.1 (List.mem_map_of_mem among))
theorem Beside.nothing (h : Stands world types (s.with []) objects) : Beside world types s [] objects := ⟨h, by simp, by simp⟩
/-- A function that keeps the checker standing, whatever changes beside it, lets these objects be. -/
theorem Beside.goes {program : Program} {key : String} {values : List Value} {state : State} {caught : List (String × Value)} {gives : List Term → List Object → Value → Prop} (h : Beside world types s held state.objects)
    (comes : ∀ places, Stands world types (s.with places) state.objects → Sees ((s.by held).seen state.objects) ((s.with places).seen state.objects) → Calls program key values state (Comes world types (s.with places) state gives) caught) :
    Calls program key values state (ComesBeside world types s held state gives) caught := by
  refine ((comes _ h.stands fun there _ => there).both (comes [] (h.stands.with_fewer (by simp) (by simp)) (Site.with_sees (by simp)))).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) after ⟨given, other⟩ <;> first | exact given.elim | trivial | skip
  obtain ⟨types', objects', rfl, since, holds⟩ := given
  obtain ⟨_, objects'', same, since', _⟩ := other
  obtain rfl : objects' = objects'' := congrArg State.objects same
  exact ⟨types', objects', rfl, since, ⟨since.stands, fun one among => hide_sees (since'.sees (by simp [Site.seen, hide, h.there one among, h.free among]) (h.shown one among)) (h.shown one among), h.shown⟩, holds⟩
/-- New objects let them be too. -/
theorem Beside.makes (h : Beside world types s held objects) (more : List Object) : Since world types (s.by held) objects types (objects ++ more) ∧ Beside world types s held (objects ++ more) :=
  have since := h.stands.beside more
  ⟨since, since.stands, fun one among => (List.getElem?_append_left (List.getElem?_eq_some_iff.mp (h.there one among)).1).trans (h.there one among), h.shown⟩
/-- An object made changes from now on. -/
theorem Beside.more (h : Beside world types s held objects) (more : List Object) {place : Nat} {object : Object} (high : objects.length ≤ place) (there : (objects ++ more)[place]? = some object) (shown : object ≠ .hidden) :
    Beside world types s ((place, object) :: held) (objects ++ more) :=
  ⟨h.stands.with more high (List.getElem?_eq_some_iff.mp there).1, List.forall_mem_cons.mpr ⟨there, (h.makes more).2.there⟩, List.forall_mem_cons.mpr ⟨shown, h.shown⟩⟩
/-- Only these change from now on. -/
theorem Beside.fewer {fewer : List (Nat × Object)} (h : Beside world types s held objects) (within : ∀ one ∈ fewer, one ∈ held) (apart : (fewer.map (·.1)).Nodup) : Beside world types s fewer objects :=
  ⟨h.stands.with_fewer (fun place at_ => by obtain ⟨one, among, rfl⟩ := List.mem_map.mp at_; exact List.mem_map_of_mem (within one among)) apart, fun one among => h.there one (within one among), fun one among => h.shown one (within one among)⟩
/-- One of them changes. -/
theorem Beside.changes {after : List (Nat × Object)} (h : Beside world types s held objects) {place : Nat} {object : Object} (among : place ∈ held.map (·.1)) (shown : object ≠ .hidden) (same : after.map (·.1) = held.map (·.1))
    (is : ∀ one ∈ after, one = (place, object) ∨ one.1 ≠ place ∧ one ∈ held) : Since world types (s.by held) objects types (objects.set place object) ∧ Beside world types s after (objects.set place object) := by
  have since := h.stands.changes among object
  refine ⟨since, by simpa only [Site.by, same] using since.stands, fun one at_ => ?_, fun one at_ => ?_⟩
  · rcases is one at_ with rfl | ⟨other, at_⟩
    · obtain ⟨one, among', rfl⟩ := List.mem_map.mp among
      simp [(List.getElem?_eq_some_iff.mp (h.there one among')).1]
    · rw [List.getElem?_set_ne (Ne.symm other)]; exact h.there one at_
  · rcases is one at_ with rfl | ⟨_, at_⟩
    · exact shown
    · exact h.shown one at_

/-- The one after these changes. -/
theorem Beside.changes_at (before : List (Nat × Object)) {rest : List (Nat × Object)} {place : Nat} {old : Object} (h : Beside world types s (before ++ (place, old) :: rest) objects) (object : Object) (shown : object ≠ .hidden) :
    Since world types (s.with (before.map Prod.fst ++ place :: rest.map Prod.fst)) objects types (objects.set place object) ∧ Beside world types s (before ++ (place, object) :: rest) (objects.set place object) := by
  have apart := h.stands.checking.apart
  rw [Site.with_owned, List.nodup_append] at apart
  have apart := apart.2.1
  simp only [List.map_append, List.map_cons] at apart
  have ones := (List.nodup_append.mp apart).2.2
  have others := (List.nodup_cons.mp (List.nodup_append.mp apart).2.1).1
  have both := h.changes (place := place) (object := object) (after := before ++ (place, object) :: rest) (by simp) shown (by simp) (by
    intro one at_
    rcases List.mem_append.mp at_ with at_ | at_
    · exact .inr ⟨fun is => ones _ (List.mem_map_of_mem at_) _ (List.mem_cons_self) is, List.mem_append_left _ at_⟩
    · rcases List.mem_cons.mp at_ with rfl | at_
      · exact .inl rfl
      · exact .inr ⟨fun is => others (is ▸ List.mem_map_of_mem at_), List.mem_append_right _ (List.mem_cons_of_mem _ at_)⟩)
  refine ⟨?_, both.2⟩
  have := both.1
  simp only [Site.by, List.map_append, List.map_cons] at this
  exact this

/-! ### What less deep calls come to, with these beside -/
theorem Beside.computed {depth : Nat} {state : State} {term : Term} {x : Value} (h : Beside world types s held state.objects) (kernel : Kernel world depth) (shares : state.globals = s.shared)
    (hx : Held ((s.by held).seen state.objects) term x) (fits : Fit world types 0 term) :
    Calls (checking depth) (key% "computed (Checker, Term) -> Term") [.object s.checker, x] state (ComesBeside world types s held state (Result world term)) :=
  h.goes fun places stands sees => kernel.computed (s := s.with places) stands shares (hx.seen sees) fits
theorem Beside.typed {depth : Nat} {state : State} {term : Term} {x : Value} (h : Beside world types s held state.objects) (kernel : Kernel world depth) (shares : state.globals = s.shared)
    (hx : Held ((s.by held).seen state.objects) term x) (fits : Fit world types 0 term) :
    Calls (checking depth) (key% "type_of (Checker, Term) -> Term") [.object s.checker, x] state (ComesBeside world types s held state (Types world term)) :=
  h.goes fun places stands sees => kernel.typed (s := s.with places) stands shares (hx.seen sees) fits
theorem Beside.equal {depth : Nat} {state : State} {one other : Term} {x y : Value} (h : Beside world types s held state.objects) (kernel : Kernel world depth) (shares : state.globals = s.shared)
    (hx : Held ((s.by held).seen state.objects) one x) (hy : Held ((s.by held).seen state.objects) other y) (fits : Fit world types 0 one) (fits' : Fit world types 0 other) :
    Calls (checking depth) (key% "equal (Checker, Term, Term) -> bool") [.object s.checker, x, y] state (ComesBeside world types s held state (Equals world one other)) :=
  h.goes fun places stands sees => kernel.equal (s := s.with places) stands shares (hx.seen sees) (hy.seen sees) fits fits'
rests_on Beside.goes
rests_on Beside.more
rests_on Beside.fewer
rests_on Beside.changes
end Language.Kernel
