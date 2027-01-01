/- What stands of a checker between two calls of the kernel: what it keeps is good, wherever a check has come. -/
import fitting
import pairs
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- Where a checker's objects stand: what of it stays, and the lists that change. -/
structure Site where
  checker : Nat
  environment : Value
  levels : Value
  /-- the names of the declaration's level parameters -/
  names : List String
  hypotheses : Nat
  judgements : Nat
  headsAt : Nat
  headsMap : Nat
  heads : Nat × Nat × Nat
  equalitiesAt : Nat
  equalitiesMap : Nat
  equalities : Nat × Nat × Nat
  judgedMap : Nat
  judged : Nat × Nat × Nat
  named : Option (Nat × Nat × Nat × Nat)
  /-- what the module's shared variables hold -/
  shared : List (String × Value)
  /-- what else changes while the checker is at work, and is not its own -/
  beside : List Nat := []
  /-- what stands outside the check, each as it is: the environment's own places -/
  outside : List (Nat × Object) := []
def Site.naming (s : Site) : List Nat := (match s.named with | some (_, places) => among places | none => []) ++ (s.outside.map (·.1) ++ s.beside)
/-- The records of the maps, which stay. -/
def Site.maps (s : Site) : List Nat := s.headsMap :: s.equalitiesMap :: s.judgedMap :: match s.named with | some (map, _) => [map] | none => []
/-- The objects that change. -/
def Site.owned (s : Site) : List Nat := s.checker :: s.hypotheses :: s.judgements :: (among s.heads ++ among s.equalities ++ among s.judged ++ s.naming)
def Site.own (s : Site) (address : Nat) : Bool := decide (address ∈ s.owned)
theorem Site.own_is {s : Site} {address : Nat} : s.own address = true ↔ address ∈ s.owned := by simp [Site.own]
theorem Site.past (s : Site) {address : Nat} (at_ : address ∈ among s.heads ++ among s.equalities ++ among s.judged ++ s.naming) : address ∈ s.owned := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ at_))
theorem Site.heads_owned (s : Site) {address : Nat} (at_ : address ∈ among s.heads) : address ∈ s.owned := s.past (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ at_)))
theorem Site.equalities_owned (s : Site) {address : Nat} (at_ : address ∈ among s.equalities) : address ∈ s.owned := s.past (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ at_)))
theorem Site.judged_owned (s : Site) {address : Nat} (at_ : address ∈ among s.judged) : address ∈ s.owned := s.past (List.mem_append_left _ (List.mem_append_right _ at_))
theorem Site.naming_owned (s : Site) {address : Nat} (at_ : address ∈ s.naming) : address ∈ s.owned := s.past (List.mem_append_right _ at_)
/-- The objects that do not change. -/
abbrev Site.seen (s : Site) (objects : List Object) : List Object := hide s.own objects
def Site.fields (s : Site) (steps budget depth : Int) : List (String × Value) :=
  [("environment", s.environment), ("levels", s.levels), ("hypotheses", .object s.hypotheses), ("filled_in", .function (key% "λ (fn λ, Term) -> Term" ∈ "checker (Environment, list<text>) -> Checker") []), ("steps", .int steps), ("budget", .int budget), ("depth", .int depth),
   ("heads", .object s.headsAt), ("equalities", .object s.equalitiesAt), ("judgements", .object s.judgements), ("judged", .object s.judgedMap), ("named", match s.named with | some (map, _) => .object map | none => .nothing), ("by_equations", .truth false)]

variable (world : World) (types : List Term) (s : Site) (objects : List Object)
def Recorded : Prop := ∃ steps budget depth fields, objects[s.checker]? = some (.record "Checker" fields) ∧ ∀ name, fields.lookup name = (s.fields steps budget depth).lookup name
/-- Each variable's type stands in the checker's list, and is whole among the variables before it. -/
def Supposed (world : World) (types : List Term) (s : Site) (objects : List Object) : Prop := (∃ items, objects[s.hypotheses]? = some (.list items) ∧ items.length = types.length ∧
    ∀ (place : Nat) value, items[place]? = some value → ∃ type address binder x, types[place]? = some type ∧ value = .object address ∧ (s.seen objects)[address]? = some (.record "Hypothesis" [("binder", .text binder), ("type", x)]) ∧ Held (s.seen objects) type x) ∧
  ∀ (place : Nat) type, types[place]? = some type → Fit world (types.take place) 0 type
/-- The value is a judgement that keeps to the rules. -/
def Judged (term type : Term) (value : Value) : Prop := (∃ address x y, value = .object address ∧ (s.seen objects)[address]? = some (.record "Checked" [("term", x), ("type", y)]) ∧ Held (s.seen objects) term x ∧ Held (s.seen objects) type y) ∧
  Typed world (typedBy types) term type ∧ Fit world types 0 term ∧ Fit world types 0 type ∧ term.Owns s.names
def Judging : Prop := ∃ items, objects[s.judgements]? = some (.list items) ∧ ∀ value ∈ items, ∃ term type, Judged world types s objects term type value
/-- A variable or a universe: there is nothing in it to compute. -/
def Term.Idle : Term → Prop
  | .free _ | .sort _ => True
  | _ => False
theorem Term.Idle.of_applied {function : Term} {given : List Term} (h : (function.applied given).Idle) : function.Idle := by
  induction given generalizing function with
  | nil => exact h
  | cons value given ih => exact (ih (function := .apply function value) h).elim
/-- What a term computes to: what it becomes, of variables that have types and that the term reaches; one with nothing to compute stays as it is. -/
structure Computes (of result : Term) : Prop where
  becomes : Becomes world (typedBy types) of result
  fits : Fit world types 0 result
  within : result.Within (typedBy types) of
  stays : of.Idle → result = of
def Indexed : Prop := ∃ keys values, MapOf "map<int, list<int>>" objects keys values s.judgedMap s.judged ∧ ∀ value ∈ values, ∃ address ints, value = .object address ∧ (s.seen objects)[address]? = some (.list (List.map Value.int ints))
/-- What the checker names for a while, and what stands outside. -/
def Naming : Prop := (match s.named with | none => True | some (map, places) => ∃ keys values, MapOf "map<int, bool>" objects keys values map places) ∧ ∀ one ∈ s.outside, objects[one.1]? = some one.2
/-- What stands of a checker. -/
structure Checking : Prop where
  apart : s.owned.Nodup
  inside : ∀ address ∈ s.owned, address < objects.length
  maps : ∀ map ∈ s.maps, s.own map = false
  recorded : Recorded s objects
  supposed : Supposed world types s objects
  judging : Judging world types s objects
  heads : Remembers s.own objects (Computes world types) s.headsAt s.headsMap s.heads
  equalities : Remembers s.own objects (Equal world (typedBy types)) s.equalitiesAt s.equalitiesMap s.equalities
  indexed : Indexed s objects
  naming : Naming s objects

variable {world types s objects} {after : List Object}
/-- Between these objects and those after, of the ones that change only these have; the others stand as they were, new ones beside them. -/
structure Still (s : Site) (objects after : List Object) (places : List Nat) : Prop where
  long : objects.length ≤ after.length
  sees : Sees (s.seen objects) (s.seen after)
  same : ∀ address ∈ s.owned, address ∉ places → after[address]? = objects[address]?
theorem Checking.still (h : Checking world types s objects) {state next : State} {places : List Nat} (is : state.objects = objects) (grown : Grown state next places) (among : ∀ address ∈ places, address ∈ s.owned) : Still s objects next.objects places := by
  subst is
  exact ⟨grown.long, grown.sees fun address at_ => s.own_is.mpr (among _ at_), fun address owned apart => grown.same _ (h.inside _ owned) apart⟩

theorem Supposed.on (h : Supposed world types s objects) (sees : Sees (s.seen objects) (s.seen after)) (same : after[s.hypotheses]? = objects[s.hypotheses]?) : Supposed world types s after := by
  obtain ⟨⟨items, there, long, each⟩, before⟩ := h
  refine ⟨⟨items, same.trans there, long, fun place value is => ?_⟩, before⟩
  obtain ⟨type, address, binder, x, at_, rfl, record, held⟩ := each place value is
  exact ⟨type, address, binder, x, at_, rfl, sees record (by nofun), held.seen sees⟩
theorem Judged.on {term type : Term} {value : Value} (h : Judged world types s objects term type value) (sees : Sees (s.seen objects) (s.seen after)) (more : List Term) : Judged world (types ++ more) s after term type value := by
  obtain ⟨⟨address, x, y, rfl, there, hx, hy⟩, typed, one, two, owns⟩ := h
  exact ⟨⟨address, x, y, rfl, sees there (by nofun), hx.seen sees, hy.seen sees⟩, typed.later (typedBy_later _ _), one.later _, two.later _, owns⟩
theorem Judging.on (h : Judging world types s objects) (sees : Sees (s.seen objects) (s.seen after)) (same : after[s.judgements]? = objects[s.judgements]?) (more : List Term) : Judging world (types ++ more) s after := by
  obtain ⟨items, there, each⟩ := h
  exact ⟨items, same.trans there, fun value is => let ⟨term, type, judged⟩ := each value is; ⟨term, type, judged.on sees more⟩⟩
theorem seen_stays {address : Nat} {object : Object} (out : s.own address = false) (sees : Sees (s.seen objects) (s.seen after)) (there : objects[address]? = some object) (shown : object ≠ .hidden) : after[address]? = some object :=
  hide_sees (sees (by simp [Site.seen, hide, there, out]) shown) shown
theorem MapOf.on {kind : String} {keys : List Int} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (h : MapOf kind objects keys values map places) (out : s.own map = false) (sees : Sees (s.seen objects) (s.seen after))
    (same : ∀ address ∈ among places, after[address]? = objects[address]?) : MapOf kind after keys values map places := by
  obtain ⟨a, b, c, ⟨slots, all, d⟩, rest⟩ := h
  exact ⟨seen_stays out sees a (by nofun), (same _ (by simp)).trans b, (same _ (by simp)).trans c, ⟨slots, all, (same _ (by simp)).trans d⟩, rest⟩
theorem Remembers.on {good good' : Term → Term → Prop} {memory map : Nat} {places : Nat × Nat × Nat} (h : Remembers s.own objects good memory map places) (sees : Sees (s.seen objects) (s.seen after))
    (same : ∀ address ∈ among places, after[address]? = objects[address]?) (out : s.own map = false) (better : ∀ of result, good of result → good' of result) : Remembers s.own after good' memory map places := by
  obtain ⟨there, ⟨keys, values, mapped, each⟩, a, b, c⟩ := h
  refine ⟨sees there (by nofun), ⟨keys, values, mapped.on out sees same, fun value is => ?_⟩, a, b, c⟩
  obtain ⟨address, items, rfl, listed, all⟩ := (each value is).seen sees
  exact ⟨address, items, rfl, listed, fun item among => let ⟨of, result, keeps, well⟩ := all item among; ⟨of, result, keeps, better _ _ well⟩⟩
theorem Indexed.on (h : Indexed s objects) (sees : Sees (s.seen objects) (s.seen after)) (same : ∀ address ∈ among s.judged, after[address]? = objects[address]?) (out : s.own s.judgedMap = false) : Indexed s after := by
  obtain ⟨keys, values, mapped, each⟩ := h
  exact ⟨keys, values, mapped.on out sees same, fun value is => let ⟨address, ints, at_, there⟩ := each value is; ⟨address, ints, at_, sees there (by nofun)⟩⟩
theorem Naming.on (h : Naming s objects) (sees : Sees (s.seen objects) (s.seen after)) (same : ∀ address ∈ s.naming, after[address]? = objects[address]?) (out : ∀ map ∈ s.maps, s.own map = false) : Naming s after := by
  unfold Naming at h ⊢
  unfold Site.naming at same; unfold Site.maps at out
  obtain ⟨h, outside⟩ := h
  refine ⟨?_, fun one among => (same _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem among)))).trans (outside one among)⟩
  split at h
  · trivial
  · next map places is =>
    rw [is] at same out
    obtain ⟨keys, values, mapped⟩ := h
    exact ⟨keys, values, mapped.on (out map (by simp)) sees fun address at_ => same address (List.mem_append_left _ at_)⟩

/-- A checker still stands where what changed stands again and the rest was let be. -/
theorem Checking.but (h : Checking world types s objects) {places : List Nat} (more : List Term) (still : Still s objects after places)
    (recorded : s.checker ∉ places ∨ Recorded s after) (supposed : (s.hypotheses ∉ places ∧ more = []) ∨ Supposed world (types ++ more) s after) (judging : s.judgements ∉ places ∨ Judging world (types ++ more) s after)
    (heads : (∀ address ∈ among s.heads, address ∉ places) ∨ Remembers s.own after (Computes world (types ++ more)) s.headsAt s.headsMap s.heads)
    (equalities : (∀ address ∈ among s.equalities, address ∉ places) ∨ Remembers s.own after (Equal world (typedBy (types ++ more))) s.equalitiesAt s.equalitiesMap s.equalities)
    (indexed : (∀ address ∈ among s.judged, address ∉ places) ∨ Indexed s after) (naming : (∀ address ∈ s.naming, address ∉ places) ∨ Naming s after) :
    Checking world (types ++ more) s after := by
  have better : ∀ of result, Computes world types of result → Computes world (types ++ more) of result := fun _ _ ⟨equal, known, within, stays⟩ => ⟨equal.later (typedBy_later _ _), known.later _, within.later (typedBy_later _ _), stays⟩
  have out := h.maps
  refine ⟨h.apart, fun address at_ => Nat.lt_of_lt_of_le (h.inside address at_) still.long, h.maps, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine recorded.elim (fun apart => ?_) id
    obtain ⟨steps, budget, depth, fields, there, is⟩ := h.recorded
    exact ⟨steps, budget, depth, fields, (still.same _ (by simp [Site.owned]) apart).trans there, is⟩
  · refine supposed.elim (fun ⟨apart, no_more⟩ => ?_) id
    subst no_more; rw [List.append_nil]
    exact h.supposed.on still.sees (still.same _ (by simp [Site.owned]) apart)
  · exact judging.elim (fun apart => h.judging.on still.sees (still.same _ (by simp [Site.owned]) apart) more) id
  · exact heads.elim (fun apart => h.heads.on still.sees (fun address at_ => still.same _ (s.heads_owned at_) (apart _ at_)) (out _ (by simp [Site.maps])) better) id
  · exact equalities.elim (fun apart => h.equalities.on still.sees (fun address at_ => still.same _ (s.equalities_owned at_) (apart _ at_)) (out _ (by simp [Site.maps])) fun _ _ equal => equal.later (typedBy_later _ _)) id
  · exact indexed.elim (fun apart => h.indexed.on still.sees (fun address at_ => still.same _ (s.judged_owned at_) (apart _ at_)) (out _ (by simp [Site.maps]))) id
  · exact naming.elim (fun apart => h.naming.on still.sees (fun address at_ => still.same _ (s.naming_owned at_) (apart _ at_)) out) id
end Language.Kernel
