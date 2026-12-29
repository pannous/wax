/- Types that stand in a row, each over those before: what is typed of variables of these types is typed as a function of them, with nothing supposed; and each type of a function type of so many that is typed is a type over those before it, whatever variables stand for these.
   This is said of the kernel's rules themselves, so it is checked beside them: test/wax/test_checker_proof.sh. -/
import history
import levels_still
import renamed
namespace Language.Kernel
variable {world : World} {h : Hypotheses} {types : Nat → Term} {body : Term} {count : Nat}

/-! ### Variables put for binders, some first and the others then -/

theorem gathered_more {function : Bool} : Term.gathered function (count + 1) types body = (if function then Term.lambda else Term.pi) (types 0) (.gathered function count (fun place => types (place + 1)) body) := by
  simp only [Term.gathered, List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
theorem gathered_placed {function : Bool} {values : List Term} : ∀ {count : Nat} {types : Nat → Term} {depth : Nat}, (Term.gathered function count types body).placed values depth = .gathered function count (fun place => (types place).placed values (depth + place)) (body.placed values (depth + count)) := by
  intro count
  induction count with
  | zero => intros; rfl
  | succ count ih =>
    intro types depth
    rw [gathered_more, gathered_more]
    cases function <;> simp only [Bool.false_eq_true, ↓reduceIte, Term.placed, ih, Nat.add_zero] <;> simp only [Nat.add_assoc, Nat.add_comm 1]
/-- So many of a row and then the others are the whole row. -/
theorem gathered_both {function : Bool} {more : Nat} {others : Nat → Term} : ∀ {count : Nat} {types : Nat → Term}, Term.gathered function count types (.gathered function more others body) = .gathered function (count + more) (fun place => if place < count then types place else others (place - count)) body := by
  intro count
  induction count with
  | zero => intro types; simp [Term.gathered]
  | succ count ih =>
    intro types
    rw [gathered_more, ih, Nat.add_right_comm, gathered_more]
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.succ_lt_succ_iff, Nat.add_sub_add_right]
/-- Values without binders of their own put for the first and then for the last are put for all. -/
theorem placed_both {one other : List Term} (closed : ∀ value ∈ one, value.loose = 0) (t : Term) {depth : Nat} : (t.placed one (depth + other.length)).placed other depth = t.placed (one ++ other) depth := by
  induction one generalizing t with
  | nil => rw [Term.placed_empty]; rfl
  | cons value rest ih =>
    have ih := ih fun value among => closed value (List.mem_cons_of_mem _ among)
    rw [List.cons_append, Term.placed_cons (closed value (List.mem_cons_self ..)), Term.placed_cons (closed value (List.mem_cons_self ..)) t depth, ih, List.length_append, Nat.add_assoc, Nat.add_comm other.length]
theorem free_closed {keys : List Int} : ∀ value ∈ keys.map Term.free, value.loose = 0 := fun value among => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; rfl
/-- These variables for the binders outside, the last for the nearest. -/
abbrev Term.standing (t : Term) (keys : List Int) (depth : Nat := 0) : Term := t.placed (keys.map .free) depth
theorem standing_both {t : Term} {one other : List Int} {depth : Nat} : (t.standing one (depth + other.length)).standing other depth = t.standing (one ++ other) depth := by
  have := placed_both (one := one.map .free) (other := other.map .free) free_closed t (depth := depth)
  rwa [List.length_map, ← List.map_append] at this
theorem standing_read {t : Term} {keys : List Int} {key : Int} : (t.standing keys 1).read key = t.standing (keys ++ [key]) := by
  change _ = t.placed ((keys ++ [key]).map .free) 0
  rw [List.map_append]; exact placed_both (other := [.free key]) free_closed t (depth := 0)
theorem standing_frees {t : Term} (bare : t.frees = []) {keys : List Int} {depth : Nat} {id : Int} (at_ : id ∈ (t.standing keys depth).frees) : id ∈ keys := by
  rcases frees_placed_all at_ with is | ⟨_, among, is⟩
  · rw [bare] at is; cases is
  · obtain ⟨_, inside, rfl⟩ := List.mem_map.mp among; cases List.mem_singleton.mp is; exact inside
/-- A variable put for the nearest binder is taken out again. -/
theorem enclosed_standing {key : Int} {keys : List Int} (apart : key ∉ keys) : ∀ {t : Term} {depth : Nat}, t.frees = [] → t.loose ≤ keys.length + 1 + depth → (t.standing (keys ++ [key]) depth).enclosed key false depth = t.standing keys (depth + 1) := by
  intro t
  induction t with
  | bound index =>
    intro depth _ low
    simp only [Term.loose] at low
    simp only [Term.standing, Term.placed, List.length_map, List.length_append, List.length_singleton]
    by_cases near : index < depth
    · rw [ite_eq_left near, ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right near, ite_eq_left (by omega)]
      by_cases here : index = depth
      · subst here
        rw [ite_eq_left (by omega), List.getElem?_map, Nat.sub_self, Nat.sub_zero, Nat.add_sub_cancel, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        simp [Term.enclosed]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), List.getElem?_map, List.getElem?_map, show keys.length + 1 - 1 - (index - depth) = keys.length - 1 - (index - (depth + 1)) by omega, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
        have : keys[keys.length - 1 - (index - (depth + 1))]'(by omega) ≠ key := fun same => apart (same ▸ List.getElem_mem _)
        simp [Term.enclosed, this]
  | free => intro _ bare; cases bare
  | lambda _ _ ih jh | pi _ _ ih jh =>
    intro depth bare low
    simp only [Term.frees, List.append_eq_nil_iff, Term.loose] at bare low
    simp only [Term.standing, Term.placed, Term.enclosed] at ih jh ⊢; rw [ih bare.1 (by omega), jh bare.2 (by omega)]
  | apply _ _ ih jh =>
    intro depth bare low
    simp only [Term.frees, List.append_eq_nil_iff, Term.loose] at bare low
    simp only [Term.standing, Term.placed, Term.enclosed] at ih jh ⊢; rw [ih bare.1 (by omega), jh bare.2 (by omega)]
  | letIn _ _ _ ih jh kh =>
    intro depth bare low
    simp only [Term.frees, List.append_eq_nil_iff, Term.loose] at bare low
    simp only [Term.standing, Term.placed, Term.enclosed] at ih jh kh ⊢; rw [ih bare.1.1 (by omega), jh bare.1.2 (by omega), kh bare.2 (by omega)]
  | projection _ _ _ ih => intro depth bare low; simp only [Term.standing, Term.placed, Term.enclosed] at ih ⊢; rw [ih bare low]
  | constant => intros; simp [Term.placed, Term.enclosed]
  | _ => intros; rfl
theorem gathered_frees {function : Bool} : ∀ {count : Nat} {types : Nat → Term}, (∀ place, place < count → (types place).frees = []) → body.frees = [] → (Term.gathered function count types body).frees = [] := by
  intro count
  induction count with
  | zero => exact fun _ is => is
  | succ count ih =>
    intro types each last
    rw [gathered_more]
    cases function <;> simp only [Bool.false_eq_true, ↓reduceIte, Term.frees, List.append_eq_nil_iff] <;> exact ⟨each 0 (by omega), ih (fun place low => each (place + 1) (by omega)) last⟩
theorem gathered_loose {function : Bool} : ∀ {count outer : Nat} {types : Nat → Term}, (∀ place, place < count → (types place).loose ≤ outer + place) → body.loose ≤ outer + count → (Term.gathered function count types body).loose ≤ outer := by
  intro count
  induction count with
  | zero => exact fun _ is => is
  | succ count ih =>
    intro outer types each last
    have first := each 0 (by omega)
    have rest := ih (outer := outer + 1) (types := fun place => types (place + 1)) (fun place low => by have := each (place + 1) (by omega); omega) (by omega)
    rw [gathered_more]
    cases function <;> simp only [Bool.false_eq_true, ↓reduceIte, Term.loose] <;> omega

/-! ### Variables in a row -/

/-- Each of these variables is of the type at its place in the row, given those before it; no two are one, and the types name nothing else. -/
structure InRow (h : Hypotheses) (types : Nat → Term) (keys : List Int) : Prop where
  distinct : keys.Nodup
  known : ∀ (place : Nat) key, keys[place]? = some key → h key = some ((types place).standing (keys.take place))
  bare : ∀ place, place < keys.length → (types place).frees = []
  closed : ∀ place, place < keys.length → (types place).loose ≤ place
namespace InRow
variable {keys : List Int} (row : InRow h types keys)
include row
/-- So do the first so many. -/
theorem first (some_ : Nat) : InRow h types (keys.take some_) where
  distinct := row.distinct.sublist (List.take_sublist ..)
  known place key is := by
    rw [List.getElem?_take] at is
    split at is
    · rw [List.take_take, Nat.min_eq_left (by omega)]; exact row.known place key is
    · cases is
  bare place low := row.bare place (by rw [List.length_take] at low; omega)
  closed place low := row.closed place (by rw [List.length_take] at low; omega)
/-- What the first so many reach is among them. -/
theorem inside (some_ : Nat) : Closed h (· ∈ keys.take some_) := fun key type among is other at_ => by
  obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
  rw [List.length_take] at low
  rw [List.getElem_take, row.known place _ (List.getElem?_eq_getElem (by omega))] at is
  cases is
  have := standing_frees (row.bare place (by omega)) at_
  exact (List.take_subset_take_left keys (by omega : place ≤ some_)) this
theorem apart {place : Nat} {key : Int} (at_ : keys[place]? = some key) : key ∉ keys.take place := fun among => by
  obtain ⟨before, low, is⟩ := List.getElem_of_mem among
  rw [List.length_take] at low
  rw [List.getElem_take] at is
  obtain ⟨there, same⟩ := List.getElem?_eq_some_iff.mp at_
  exact List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp row.distinct) before place (by omega) there (by omega) (is.trans same.symm)
omit row in
theorem more {place : Nat} {key : Int} (at_ : keys[place]? = some key) : keys.take (place + 1) = keys.take place ++ [key] := by rw [List.take_add_one, at_]; rfl
/-- The next is one that a binder of the first ones may be read with. -/
theorem fresh {place : Nat} {key : Int} (at_ : keys[place]? = some key) {domain : Term} {terms : List Term} (all : ∀ term ∈ domain :: terms, Inside (· ∈ keys.take place) term) : Fresh h key domain terms where
  apart term among other reached := by
    have := (reached.stays (row.inside place) (all term among)).1
    refine ⟨fun same => row.apart at_ (same ▸ this), ?_⟩
    obtain ⟨before, low, rfl⟩ := List.getElem_of_mem this
    rw [List.length_take] at low
    rw [List.getElem_take]; exact ⟨_, row.known before _ (List.getElem?_eq_getElem (by omega))⟩
theorem only_more {place : Nat} {key : Int} (at_ : keys[place]? = some key) : h.only (· ∈ keys.take (place + 1)) = (h.only (· ∈ keys.take place)).with key ((types place).standing (keys.take place)) := by
  funext id
  simp only [Hypotheses.only, Hypotheses.with, more at_, List.mem_append, List.mem_singleton]
  by_cases is : id = key
  · subst is; simp [row.known place _ at_]
  · simp [is]
/-- What is typed of variables in a row, of types each of some level, is typed as a function of them, with nothing supposed. -/
theorem function (bare : world.Bare) (ranks : ∀ place, place < keys.length → ∃ sort level, Typed world h ((types place).standing (keys.take place)) sort ∧ Becomes world h sort (.sort level)) {type : Term} (body_ : body.frees = []) (type_ : type.frees = []) (low : type.loose ≤ keys.length)
    (typed : Typed world h (body.standing keys) (type.standing keys)) : Typed world .none (.gathered true keys.length types body) (.gathered false keys.length types type) := by
  suffices ∀ left at_, at_ + left = keys.length → Typed world (h.only (· ∈ keys.take at_)) ((Term.gathered true left (fun place => types (at_ + place)) body).standing (keys.take at_)) ((Term.gathered false left (fun place => types (at_ + place)) type).standing (keys.take at_)) by
    have := this keys.length 0 (Nat.zero_add _)
    simp only [List.take_zero, List.not_mem_nil, Nat.zero_add, Term.standing, List.map_nil, Term.placed_empty] at this
    rwa [Hypotheses.only_none] at this
  intro left
  induction left with
  | zero =>
    intro at_ all
    obtain rfl : at_ = keys.length := by omega
    rw [List.take_length]
    exact (typed.alone bare (List.take_length (l := keys) ▸ row.inside keys.length) fun id is => standing_frees body_ is).1
  | succ left ih =>
    intro at_ all
    have there : keys[at_]? = some keys[at_] := List.getElem?_eq_getElem (by omega)
    have ih := ih (at_ + 1) (by omega)
    have shift : (fun place => types (at_ + 1 + place)) = fun place => types (at_ + (place + 1)) := funext fun place => by rw [Nat.add_assoc, Nat.add_comm 1]
    rw [row.only_more there, more there, shift, ← standing_read] at ih
    obtain ⟨sort, level, domain, becomes⟩ := ranks at_ (by omega)
    have named : Inside (· ∈ keys.take at_) ((types at_).standing (keys.take at_)) := fun id is => standing_frees (row.bare at_ (by omega)) is
    have domain := domain.alone bare (row.inside at_) named
    have free : ∀ {function : Bool} {last : Term}, last.frees = [] → (Term.gathered function left (fun place => types (at_ + (place + 1))) last).frees = [] := fun is => gathered_frees (fun place low => row.bare _ (by omega)) is
    have inner : Inside (· ∈ keys.take at_) ((Term.gathered true left (fun place => types (at_ + (place + 1))) body).standing (keys.take at_) 1) := fun id is => standing_frees (free body_) is
    have made := Typed.lambda domain.1 (becomes.alone bare (row.inside at_) domain.2 (Inside.bare rfl)) ((row.fresh there (terms := [_]) fun term among => by
      rcases List.mem_cons.mp among with rfl | among
      · exact named
      · cases List.mem_singleton.mp among; exact inner).only (row.inside at_) named fun term among => by cases List.mem_singleton.mp among; exact inner) ih
    rw [enclosed_standing (row.apart there) (free type_) (gathered_loose (fun place few => by have := row.closed (at_ + (place + 1)) (by omega); rw [List.length_take]; omega) (by rw [List.length_take]; omega))] at made
    rw [gathered_more, gathered_more]
    exact made
/-- Two called by each other's name. -/
def _root_.Language.Kernel.swapped (one other : Int) (id : Int) : Int := if id = one then other else if id = other then one else id
omit row in
theorem _root_.Language.Kernel.swapped_calls {one other : Int} : Calls (swapped one other) (swapped one other) := by
  constructor <;> intro id <;> unfold swapped <;> split <;> (try split) <;> simp_all
omit row in
theorem _root_.Language.Kernel.called_same {new : Int → Int} : ∀ {t : Term}, (∀ id ∈ t.frees, new id = id) → t.called new = t := by
  intro t; induction t <;> simp_all [Term.called, Term.frees, or_imp, forall_and]
/-- Where a function type of a row is typed, each type of the row is one of some level, given variables for those before. -/
theorem ranked (bare : world.Bare) (nameless : world.Nameless) {last : Term} (last_ : last.frees = []) {sort : Term} (typed : Typed world h (.gathered false keys.length types last) sort) :
    ∀ place, place < keys.length → ∃ sort level, Typed world h ((types place).standing (keys.take place)) sort ∧ Becomes world h sort (.sort level) := by
  have parted {domain body sort : Term} (typed : Typed world h (.pi domain body) sort) : ∃ key sort level sort', Typed world h domain sort ∧ Becomes world h sort (.sort level) ∧ Fresh h key domain [body] ∧ Typed world (h.with key domain) (body.read key) sort' := by
    generalize same : Term.pi domain body = one at typed
    cases typed with
    | pi a b c d => cases same; exact ⟨_, _, _, _, a, b, c, d⟩
    | number is => subst same; cases is
    | _ => cases same
  have each : ∀ at_ left, at_ + left = keys.length → ∃ sort, Typed world h ((Term.gathered false left (fun place => types (at_ + place)) last).standing (keys.take at_)) sort := by
    intro at_
    induction at_ with
    | zero => intro left all; obtain rfl : left = keys.length := by omega
              exact ⟨sort, by simpa [Term.standing, Term.placed_empty] using typed⟩
    | succ at_ ih =>
      intro left all
      obtain ⟨_, whole⟩ := ih (left + 1) (by omega)
      rw [gathered_more] at whole
      obtain ⟨key, _, _, sort', _, _, fresh, inner⟩ := parted whole
      have there : keys[at_]? = some keys[at_] := List.getElem?_eq_getElem (by omega)
      generalize keys[at_] = own at there
      have shift : (fun place => types (at_ + 1 + place)) = fun place => types (at_ + (place + 1)) := funext fun place => by rw [Nat.add_assoc, Nat.add_comm 1]
      refine ⟨sort'.called (swapped key own), ?_⟩
      rw [more there, shift, ← standing_read]
      -- the variable the binder was read with is called as the row's own, and what no term here reaches is left out
      let domain := (types at_).standing (keys.take at_)
      let body := (Term.gathered false left (fun place => types (at_ + (place + 1))) last).standing (keys.take at_) 1
      have named : ∀ term ∈ [domain, body], Inside (· ∈ keys.take at_) term := fun term among id is => by
        rcases List.mem_cons.mp among with rfl | among
        · exact standing_frees (row.bare at_ (by omega)) is
        · cases List.mem_singleton.mp among; exact standing_frees (gathered_frees (fun place few => row.bare _ (by omega)) last_) is
      have still {term : Term} (among : term ∈ [domain, body]) {id : Int} (reached : Reached h term id) : swapped key own id = id := by
        have one : id ≠ key := (fresh.apart term among id reached).1
        have other : id ≠ own := fun same => row.apart there (same ▸ (reached.stays (row.inside at_) (named term among)).1)
        simp [swapped, one, other]
      have same {term : Term} (among : term ∈ [domain, body]) : term.called (swapped key own) = term := called_same fun id at_ => still among (.named at_)
      let these : Int → Prop := fun id => id = key ∨ ∃ term ∈ [domain, body], Reached h term id
      have closed : Closed (h.with key domain) these := fun id type among is other at_ => by
        unfold Hypotheses.with at is
        split at is
        · cases is; exact .inr ⟨domain, List.mem_cons_self .., .named at_⟩
        · next apart => obtain ⟨term, among, reached⟩ := among.resolve_left apart; exact .inr ⟨term, among, .typed reached is at_⟩
      have here : body ∈ [domain, body] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
      have alone := (inner.alone bare closed fun id at_ => (frees_placed_all at_).elim (fun at_ => .inr ⟨body, here, .named at_⟩) fun ⟨_, among, at_⟩ => by cases List.mem_singleton.mp among; cases List.mem_singleton.mp at_; exact .inl rfl).1
      have called := alone.called nameless (swapped_calls (one := key) (other := own))
      rw [called_read, show Term.called _ _ = body from same here, show swapped key own key = own by simp [swapped]] at called
      refine called.later fun {id type} known => ?_
      obtain ⟨old, is, rfl⟩ := Option.map_eq_some_iff.mp known
      simp only [Hypotheses.only, Hypotheses.with] at is
      split at is
      · next among =>
        split at is
        · next at_key =>
          cases is
          have : id = own := by rw [← (swapped_calls (one := key) (other := own)).forth id, at_key]; simp [swapped]
          exact this ▸ (row.known at_ own there).trans (congrArg some (same (List.mem_cons_self ..)).symm)
        · next apart =>
          obtain ⟨term, among, reached⟩ := among.resolve_left apart
          have : swapped key own id = id := by have := still among reached; rw [(swapped_calls (one := key) (other := own)).forth] at this; exact this.symm
          rw [this] at is reached
          rw [called_same fun other at_ => still among (.typed reached is at_)]; exact is
      · cases is
  intro place low
  obtain ⟨_, whole⟩ := each place (keys.length - place) (by omega)
  rw [show keys.length - place = keys.length - place - 1 + 1 by omega, gathered_more] at whole
  obtain ⟨_, sort, level, _, typed, becomes, _⟩ := parted whole
  exact ⟨sort, level, typed, becomes⟩
#print axioms function
#print axioms ranked
end InRow
end Language.Kernel
