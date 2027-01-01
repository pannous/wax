/- Types that stand in a row, each over those before: what is typed of variables of these types is typed as a function of them, with nothing supposed; and each type of a function type of so many that is typed is a type over those before it, whatever variables stand for these.
   This is said of the kernel's rules themselves, so it is checked beside them: test/wax/test_checker_proof.sh. -/
import history
import whole
import levels_still
import renamed
namespace Language.Kernel
variable {world : World} {h : Hypotheses} {types : Nat → Term} {body : Term} {count : Nat}

/-! ### Variables put for binders, some first and the others then -/

theorem gathered_more {function : Bool} : Term.gathered function (count + 1) types body = (if function then Term.lambda else Term.pi) (types 0) (.gathered function count (fun place => types (place + 1)) body) := by
  simp only [Term.gathered, List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
theorem gathered_none {function : Bool} : Term.gathered function 0 types body = body := rfl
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
/-- A closed term of these variables is one without any, given them. -/
theorem put_back {keys : List Int} : ∀ {t : Term} {depth : Nat}, (∀ id ∈ t.frees, id ∈ keys) → t.loose ≤ depth → ∃ s : Term, s.frees = [] ∧ s.loose ≤ depth + keys.length ∧ s.standing keys depth = t := by
  intro t
  induction t with
  | bound index =>
    intro depth _ low
    exact ⟨.bound index, rfl, by omega, by simp only [Term.loose] at low; simp only [Term.standing, Term.placed]; exact ite_eq_left (by omega)⟩
  | free id =>
    intro depth inside _
    obtain ⟨place, low, rfl⟩ := List.getElem_of_mem (inside id (List.mem_singleton_self _))
    refine ⟨.bound (depth + (keys.length - 1 - place)), rfl, by simp only [Term.loose]; omega, ?_⟩
    simp only [Term.standing, Term.placed, List.length_map]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show keys.length - 1 - (depth + (keys.length - 1 - place) - depth) = place by omega, List.getElem?_map, List.getElem?_eq_getElem low]; rfl
  | apply _ _ ih jh =>
    intro depth inside low
    simp only [Term.loose] at low
    obtain ⟨a, bare, loose, is⟩ := ih (depth := depth) (fun id at_ => inside id (List.mem_append_left _ at_)) (by omega)
    obtain ⟨b, bare', loose', is'⟩ := jh (depth := depth) (fun id at_ => inside id (List.mem_append_right _ at_)) (by omega)
    exact ⟨.apply a b, by simp [Term.frees, bare, bare'], by simp only [Term.loose]; omega, by simp only [Term.standing, Term.placed] at is is' ⊢; rw [is, is']⟩
  | lambda _ _ ih jh =>
    intro depth inside low
    simp only [Term.loose] at low
    obtain ⟨a, bare, loose, is⟩ := ih (depth := depth) (fun id at_ => inside id (List.mem_append_left _ at_)) (by omega)
    obtain ⟨b, bare', loose', is'⟩ := jh (depth := depth + 1) (fun id at_ => inside id (List.mem_append_right _ at_)) (by omega)
    exact ⟨.lambda a b, by simp [Term.frees, bare, bare'], by simp only [Term.loose]; omega, by simp only [Term.standing, Term.placed] at is is' ⊢; rw [is, is']⟩
  | pi _ _ ih jh =>
    intro depth inside low
    simp only [Term.loose] at low
    obtain ⟨a, bare, loose, is⟩ := ih (depth := depth) (fun id at_ => inside id (List.mem_append_left _ at_)) (by omega)
    obtain ⟨b, bare', loose', is'⟩ := jh (depth := depth + 1) (fun id at_ => inside id (List.mem_append_right _ at_)) (by omega)
    exact ⟨.pi a b, by simp [Term.frees, bare, bare'], by simp only [Term.loose]; omega, by simp only [Term.standing, Term.placed] at is is' ⊢; rw [is, is']⟩
  | letIn _ _ _ ih jh kh =>
    intro depth inside low
    simp only [Term.loose] at low
    obtain ⟨a, bare, loose, is⟩ := ih (depth := depth) (fun id at_ => inside id (List.mem_append_left _ (List.mem_append_left _ at_))) (by omega)
    obtain ⟨b, bare', loose', is'⟩ := jh (depth := depth) (fun id at_ => inside id (List.mem_append_left _ (List.mem_append_right _ at_))) (by omega)
    obtain ⟨c, bare'', loose'', is''⟩ := kh (depth := depth + 1) (fun id at_ => inside id (List.mem_append_right _ at_)) (by omega)
    exact ⟨.letIn a b c, by simp [Term.frees, bare, bare', bare''], by simp only [Term.loose]; omega, by simp only [Term.standing, Term.placed] at is is' is'' ⊢; rw [is, is', is'']⟩
  | projection owner field _ ih =>
    intro depth inside low
    obtain ⟨a, bare, loose, is⟩ := ih (depth := depth) inside low
    exact ⟨.projection owner field a, bare, loose, by simp only [Term.standing, Term.placed] at is ⊢; rw [is]⟩
  | sort level => exact fun _ _ => ⟨.sort level, rfl, Nat.zero_le _, rfl⟩
  | constant id levels => exact fun _ _ => ⟨.constant id levels, rfl, Nat.zero_le _, rfl⟩
  | numeral value => exact fun _ _ => ⟨.numeral value, rfl, Nat.zero_le _, rfl⟩
  | large limbs => exact fun _ _ => ⟨.large limbs, rfl, Nat.zero_le _, rfl⟩
  | quoted value => exact fun _ _ => ⟨.quoted value, rfl, Nat.zero_le _, rfl⟩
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
/-- What so many binders of closed types are around names what they do. -/
theorem gathered_named {function : Bool} {id : Int} : ∀ {count : Nat} {types : Nat → Term}, (∀ place, place < count → (types place).frees = []) → id ∈ (Term.gathered function count types body).frees → id ∈ body.frees := by
  intro count
  induction count with
  | zero => exact fun _ is => is
  | succ count ih =>
    intro types each is
    rw [gathered_more] at is
    have := each 0 (by omega)
    refine ih (types := fun place => types (place + 1)) (fun place low => each (place + 1) (by omega)) ?_
    cases function <;> simpa [Term.frees, this] using is
theorem gathered_same {function : Bool} {body' : Term} (last : body = body') : ∀ {count : Nat} {types others : Nat → Term}, (∀ place, place < count → types place = others place) → Term.gathered function count types body = .gathered function count others body' := by
  intro count
  induction count with
  | zero => exact fun _ => last
  | succ count ih => intro types others same; rw [gathered_more, gathered_more, same 0 (by omega), ih fun place low => same (place + 1) (by omega)]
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

/-- A term whose binders are numbered anew, given what stands for them there, is the term given what stands for them here. -/
theorem renumbered_placed {new : Nat → Nat} {there here : List Term} (same : ∀ index, index < here.length → new index < there.length ∧ there[there.length - 1 - new index]? = here[here.length - 1 - index]?) : ∀ {t : Term} {depth : Nat}, t.loose ≤ depth + here.length → (t.renumbered new depth).placed there depth = t.placed here depth := by
  intro t
  induction t with
  | bound index =>
    intro depth low
    simp only [Term.loose] at low
    simp only [Term.renumbered, Term.placed]
    by_cases near : index < depth
    · simp only [near, ↓reduceIte]
    · obtain ⟨inside, is⟩ := same (index - depth) (by omega)
      rw [ite_eq_right near, ite_eq_right near, ite_eq_right (by omega), Nat.add_sub_cancel, ite_eq_left inside, ite_eq_left (by omega), is, List.getElem?_eq_getElem (by omega)]; rfl
  | lambda _ _ ih jh | pi _ _ ih jh => intro depth low; simp only [Term.loose] at low; simp only [Term.renumbered, Term.placed]; rw [ih (by omega), jh (by omega)]
  | apply _ _ ih jh => intro depth low; simp only [Term.loose] at low; simp only [Term.renumbered, Term.placed]; rw [ih (by omega), jh (by omega)]
  | letIn _ _ _ ih jh kh => intro depth low; simp only [Term.loose] at low; simp only [Term.renumbered, Term.placed]; rw [ih (by omega), jh (by omega), kh (by omega)]
  | projection _ _ _ ih => intro depth low; simp only [Term.renumbered, Term.placed]; rw [ih low]
  | _ => intros; rfl
/-- A term seen from one binder further in, given a variable for that too, is what it is without. -/
theorem raised_standing {t : Term} {keys : List Int} {key : Int} (low : t.loose ≤ keys.length) : (t.raised 1 0).standing (keys ++ [key]) = t.standing keys := by
  refine renumbered_placed (fun index less => ?_) (by simpa using low)
  simp only [List.length_map, List.length_append, List.length_singleton] at less ⊢
  exact ⟨by omega, by rw [List.map_append, List.getElem?_append_left (by simp; omega), show keys.length + 1 - 1 - (index + 1) = keys.length - 1 - index by omega]⟩
theorem applied_placed {values : List Term} {depth : Nat} : ∀ {arguments : List Term} {f : Term}, (f.applied arguments).placed values depth = (f.placed values depth).applied (arguments.map (·.placed values depth)) := fun {arguments} => by
  induction arguments with
  | nil => intro; rfl
  | cons one rest ih => intro f; exact ih (f := .apply f one)
/-- So many binders, given a row of variables, are those that stand so far within it. -/
theorem binders_within {front middle more : List Int} {depth : Nat} : (binders middle.length (more.length + depth)).map (·.standing (front ++ middle ++ more) depth) = middle.map .free := by
  refine List.ext_getElem? fun place => ?_
  rw [binders, List.map_map, List.getElem?_map, List.getElem?_map]
  by_cases low : place < middle.length
  · rw [List.getElem?_range low, List.getElem?_eq_getElem low]
    simp only [Option.map_some, Function.comp, Term.standing, Term.placed, List.length_map, List.length_append]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), List.getElem?_map, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), show front.length + middle.length + more.length - 1 - (more.length + depth + (middle.length - 1 - place) - depth) - front.length = place by omega, List.getElem?_eq_getElem low]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]; rfl
theorem binders_standing {first more : List Int} {depth : Nat} : (binders first.length (more.length + depth)).map (·.standing (first ++ more) depth) = first.map .free := binders_within (front := [])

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
omit row in
theorem alike {others : Nat → Term} (row : InRow h types keys) (same : ∀ place, place < keys.length → types place = others place) : InRow h others keys where
  distinct := row.distinct
  known place key is := by rw [← same place (List.getElem?_eq_some_iff.mp is).1]; exact row.known place key is
  bare place low := same place low ▸ row.bare place low
  closed place low := same place low ▸ row.closed place low
/-- One variable more, of the next type given these, stands in the row after them. -/
theorem next {key : Int} (new : key ∉ keys) (known : h key = some ((types keys.length).standing keys)) (last : (types keys.length).frees = [] ∧ (types keys.length).loose ≤ keys.length) : InRow h types (keys ++ [key]) where
  distinct := List.nodup_append.mpr ⟨row.distinct, by simp, fun a among b among' => by cases List.mem_singleton.mp among'; exact fun same => new (same ▸ among)⟩
  known place key is := by
    by_cases low : place < keys.length
    · rw [List.getElem?_append_left low] at is
      rw [List.take_append_of_le_length (by omega)]; exact row.known place key is
    · obtain rfl : place = keys.length := by have := (List.getElem?_eq_some_iff.mp is).1; simp at this; omega
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at is
      cases is; rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]; exact known
  bare place low := by
    by_cases less : place < keys.length
    · exact row.bare place less
    · obtain rfl : place = keys.length := by simp at low; omega
      exact last.1
  closed place low := by
    by_cases less : place < keys.length
    · exact row.closed place less
    · obtain rfl : place = keys.length := by simp at low; omega
      exact last.2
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
/-- Two terms that are equal of variables in a row are equal as the types of functions of them, with nothing supposed. -/
theorem equal (bare : world.Bare) {one other : Term} (one_ : one.frees = []) (other_ : other.frees = []) (same : Equal world h (one.standing keys) (other.standing keys)) : Equal world .none (.gathered false keys.length types one) (.gathered false keys.length types other) := by
  suffices ∀ left at_, at_ + left = keys.length → Equal world (h.only (· ∈ keys.take at_)) ((Term.gathered false left (fun place => types (at_ + place)) one).standing (keys.take at_)) ((Term.gathered false left (fun place => types (at_ + place)) other).standing (keys.take at_)) by
    have := this keys.length 0 (Nat.zero_add _)
    simp only [List.take_zero, List.not_mem_nil, Nat.zero_add, Term.standing, List.map_nil, Term.placed_empty] at this
    rwa [Hypotheses.only_none] at this
  intro left
  induction left with
  | zero =>
    intro at_ all
    obtain rfl : at_ = keys.length := by omega
    rw [List.take_length]
    exact same.alone bare (List.take_length (l := keys) ▸ row.inside keys.length) (fun id is => standing_frees one_ is) fun id is => standing_frees other_ is
  | succ left ih =>
    intro at_ all
    have there : keys[at_]? = some keys[at_] := List.getElem?_eq_getElem (by omega)
    have ih := ih (at_ + 1) (by omega)
    have shift : (fun place => types (at_ + 1 + place)) = fun place => types (at_ + (place + 1)) := funext fun place => by rw [Nat.add_assoc, Nat.add_comm 1]
    rw [row.only_more there, more there, shift, ← standing_read, ← standing_read] at ih
    have named : Inside (· ∈ keys.take at_) ((types at_).standing (keys.take at_)) := fun id is => standing_frees (row.bare at_ (by omega)) is
    have inner {last : Term} (is : last.frees = []) : Inside (· ∈ keys.take at_) ((Term.gathered false left (fun place => types (at_ + (place + 1))) last).standing (keys.take at_) 1) := fun id at_ => standing_frees (gathered_frees (fun place low => row.bare _ (by omega)) is) at_
    have both : ∀ term ∈ [(Term.gathered false left (fun place => types (at_ + (place + 1))) one).standing (keys.take at_) 1, (Term.gathered false left (fun place => types (at_ + (place + 1))) other).standing (keys.take at_) 1], Inside (· ∈ keys.take at_) term := both_so (inner one_) (inner other_)
    rw [gathered_more, gathered_more]
    exact .pi (.here _) ((row.fresh there fun term among => (List.mem_cons.mp among).elim (fun is => is ▸ named) (both term)).only (row.inside at_) named both) ih
/-- What is typed of variables in a row, of types each of some level, as of a level once that is computed is so as a function of them, with nothing supposed. -/
theorem rank (bare : world.Bare) (closed : world.Closed) (ranks : ∀ place, place < keys.length → ∃ sort level, Typed world h ((types place).standing (keys.take place)) sort ∧ Becomes world h sort (.sort level)) {term sort : Term} {level : Level} (term_ : term.frees = [])
    (typed : Typed world h (term.standing keys) sort) (becomes : Becomes world h sort (.sort level)) : term.Ranked world (.gathered · keys.length types) level := by
  have all : Closed h (· ∈ keys) := List.take_length (l := keys) ▸ row.inside keys.length
  obtain ⟨alone, inside⟩ := typed.alone bare all fun id is => standing_frees term_ is
  have whole : ∀ id type, h.only (· ∈ keys) id = some type → type.loose = 0 := fun id type is => by
    simp only [Hypotheses.only] at is; split at is
    · next among =>
      obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
      cases (row.known place _ (List.getElem?_eq_getElem low)).symm.trans is
      obtain ⟨_, _, typed, _⟩ := ranks place low; exact typed.whole
    · cases is
  obtain ⟨sort', bare', low, is⟩ := put_back (depth := 0) inside (Nat.le_of_eq (alone.type_whole closed whole))
  rw [← is] at typed becomes
  exact ⟨sort', row.function bare ranks term_ bare' (by omega) typed, row.equal bare bare' rfl (.computed (by simp [Term.frees]) becomes (.here _))⟩
/-- Two called by each other's name. -/
def _root_.Language.Kernel.swapped (one other : Int) (id : Int) : Int := if id = one then other else if id = other then one else id
omit row in
theorem _root_.Language.Kernel.swapped_calls {one other : Int} : Calls (swapped one other) (swapped one other) := by
  constructor <;> intro id <;> unfold swapped <;> split <;> (try split) <;> simp_all
omit row in
theorem _root_.Language.Kernel.called_same {new : Int → Int} : ∀ {t : Term}, (∀ id ∈ t.frees, new id = id) → t.called new = t := by
  intro t; induction t <;> simp_all [Term.called, Term.frees, or_imp, forall_and]
omit row in
/-- What a function type that is typed is typed by: its domain is of some level, and so is what is in it, read with a variable that is new. -/
theorem _root_.Language.Kernel.Typed.pi_parted {domain body sort : Term} (typed : Typed world h (.pi domain body) sort) : ∃ key sort' level inner level' whole, sort = .sort whole ∧ Typed world h domain sort' ∧ Becomes world h sort' (.sort level) ∧ Fresh h key domain [body] ∧
    Typed world (h.with key domain) (body.read key) inner ∧ Becomes world (h.with key domain) inner (.sort level') ∧ whole.Same (.imax level level') := by
  generalize same : Term.pi domain body = one at typed
  cases typed with
  | pi a b c d e f => cases same; exact ⟨_, _, _, _, _, _, rfl, a, b, c, d, e, f⟩
  | number is => subst same; cases is
  | _ => cases same
omit row in
/-- What is in a binder may be read with any variable of the binder's type that nothing here reaches, among whatever hypotheses that give what is reached the same types. -/
theorem _root_.Language.Kernel.Typed.reopened (bare : world.Bare) (nameless : world.Nameless) {after : Hypotheses} {key own : Int} {domain body inner : Term} (fresh : Fresh h key domain [body]) (apart : ∀ term ∈ [domain, body], ¬ Reached h term own) (known : after own = some domain)
    (same : ∀ term ∈ [domain, body], ∀ id type, Reached h term id → h id = some type → after id = some type) (typed : Typed world (h.with key domain) (body.read key) inner) :
    ∃ inner', Typed world after (body.read own) inner' ∧ ∀ level, Becomes world (h.with key domain) inner (.sort level) → Becomes world after inner' (.sort level) := by
  have still {term : Term} (among : term ∈ [domain, body]) {id : Int} (reached : Reached h term id) : swapped key own id = id := by
    have one : id ≠ key := (fresh.apart term among id reached).1
    have other : id ≠ own := fun same => apart term among (same ▸ reached)
    simp [swapped, one, other]
  have kept {term : Term} (among : term ∈ [domain, body]) : term.called (swapped key own) = term := called_same fun id at_ => still among (.named at_)
  let these : Int → Prop := fun id => id = key ∨ ∃ term ∈ [domain, body], Reached h term id
  have closed : Closed (h.with key domain) these := fun id type among is other at_ => by
    unfold Hypotheses.with at is
    split at is
    · cases is; exact .inr ⟨domain, List.mem_cons_self .., .named at_⟩
    · next apart => obtain ⟨term, among, reached⟩ := among.resolve_left apart; exact .inr ⟨term, among, .typed reached is at_⟩
  have here : body ∈ [domain, body] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  obtain ⟨alone, inside⟩ := typed.alone bare closed fun id at_ => (frees_placed_all at_).elim (fun at_ => .inr ⟨body, here, .named at_⟩) fun ⟨_, among, at_⟩ => by cases List.mem_singleton.mp among; cases List.mem_singleton.mp at_; exact .inl rfl
  -- the variable the binder was read with is called as this one, and what nothing here reaches is left out
  have more : Later (((h.with key domain).only these).called (swapped key own) (swapped key own)) after := fun {id type} known_ => by
    obtain ⟨old, is, rfl⟩ := Option.map_eq_some_iff.mp known_
    simp only [Hypotheses.only, Hypotheses.with] at is
    split at is
    · next among =>
      split at is
      · next at_key =>
        cases is
        have : id = own := by rw [← (swapped_calls (one := key) (other := own)).forth id, at_key]; simp [swapped]
        exact this ▸ known.trans (congrArg some (kept (List.mem_cons_self ..)).symm)
      · next apart =>
        obtain ⟨term, among, reached⟩ := among.resolve_left apart
        have : swapped key own id = id := by have := still among reached; rw [(swapped_calls (one := key) (other := own)).forth] at this; exact this.symm
        rw [this] at is reached
        rw [called_same fun other at_ => still among (.typed reached is at_)]; exact same term among id _ reached is
    · cases is
  refine ⟨inner.called (swapped key own), ?_, fun level is => ((is.alone bare closed inside (Inside.bare rfl)).called nameless swapped_calls).later more⟩
  have called := alone.called nameless (swapped_calls (one := key) (other := own))
  rw [called_read, show Term.called _ _ = body from kept here, show swapped key own key = own by simp [swapped]] at called
  exact called.later more
/-- A function type of a row is typed gone into so far, given its own variables, whatever others apart from these its last term names. -/
theorem entered (bare : world.Bare) (nameless : world.Nameless) {outer : Int → Prop} (outside : Closed h outer) (apart_ : ∀ key ∈ keys, ¬ outer key) {last : Term} (last_ : Inside outer last) {sort : Term} (typed : Typed world h (.gathered false keys.length types last) sort) :
    ∀ at_ left, at_ + left = keys.length → ∃ sort', Typed world h ((Term.gathered false left (fun place => types (at_ + place)) last).standing (keys.take at_)) sort' ∧ ((∃ level, Becomes world h sort (.sort level)) → ∃ level, Becomes world h sort' (.sort level)) := by
  intro at_
  induction at_ with
  | zero => intro left all; obtain rfl : left = keys.length := by omega
            exact ⟨sort, by simpa [Term.standing, Term.placed_empty] using typed, id⟩
  | succ at_ ih =>
    intro left all
    obtain ⟨_, whole, _⟩ := ih (left + 1) (by omega)
    rw [gathered_more] at whole
    obtain ⟨key, _, _, _, _, _, _, _, _, fresh, inner, inner_, _⟩ := whole.pi_parted
    have there : keys[at_]? = some keys[at_] := List.getElem?_eq_getElem (by omega)
    generalize keys[at_] = own at there
    have shift : (fun place => types (at_ + 1 + place)) = fun place => types (at_ + (place + 1)) := funext fun place => by rw [Nat.add_assoc, Nat.add_comm 1]
    rw [more there, shift, ← standing_read]
    have all_ : Closed h fun id => id ∈ keys.take at_ ∨ outer id := fun id type among is other at_ => among.imp (row.inside _ id type · is other at_) (outside id type · is other at_)
    refine (inner.reopened bare nameless fresh (fun term among reached => ?_) (row.known at_ own there) fun _ _ _ _ _ is => is).imp fun _ is => ⟨is.1, fun _ => ⟨_, is.2 _ inner_⟩⟩
    have named : Inside (fun id => id ∈ keys.take at_ ∨ outer id) term := fun id is => by
      rcases List.mem_cons.mp among with rfl | among
      · exact .inl (standing_frees (row.bare at_ (by omega)) is)
      · cases List.mem_singleton.mp among
        refine (frees_placed_all is).elim (fun is => .inr ?_) fun ⟨_, among, is⟩ => .inl ?_
        · exact last_ id (gathered_named (fun place few => row.bare _ (by omega)) is)
        · obtain ⟨_, inside, rfl⟩ := List.mem_map.mp among; cases List.mem_singleton.mp is; exact inside
    exact (reached.stays all_ named).1.elim (row.apart there) (apart_ own (List.mem_of_getElem? there))
/-- Where a function type of a row is typed, each type of the row is one of some level, given variables for those before. -/
theorem ranked (bare : world.Bare) (nameless : world.Nameless) {outer : Int → Prop} (outside : Closed h outer) (apart_ : ∀ key ∈ keys, ¬ outer key) {last : Term} (last_ : Inside outer last) {sort : Term} (typed : Typed world h (.gathered false keys.length types last) sort) :
    ∀ place, place < keys.length → ∃ sort level, Typed world h ((types place).standing (keys.take place)) sort ∧ Becomes world h sort (.sort level) := by
  intro place low
  obtain ⟨_, whole, _⟩ := row.entered bare nameless outside apart_ last_ typed place (keys.length - place) (by omega)
  rw [show keys.length - place = keys.length - place - 1 + 1 by omega, gathered_more] at whole
  obtain ⟨_, sort, level, _, _, _, _, typed, becomes, _⟩ := whole.pi_parted
  exact ⟨sort, level, typed, becomes⟩
omit row in
theorem _root_.Language.Kernel.none_outside : Closed h fun _ => False := fun _ _ is => is.elim
omit row in
/-- There is always a variable that is none of these. -/
theorem _root_.Language.Kernel.another (keys : List Int) : ∃ key : Int, key ∉ keys := by
  suffices ∃ most : Int, ∀ key ∈ keys, key < most from this.imp fun most all among => Int.lt_irrefl _ (all _ among)
  induction keys with
  | nil => exact ⟨0, nofun⟩
  | cons key keys ih =>
    obtain ⟨most, all⟩ := ih
    refine ⟨max most (key + 1), fun other among => ?_⟩
    rcases List.mem_cons.mp among with rfl | among
    · omega
    · have := all _ among; omega
omit row in
/-- A row is made longer by what a function type of further types is gone into with, where its last term names one variable at most beside the row's, which stays what it is. Each further type is of a level no higher than the function's, where what is in it lies above Prop. -/
theorem longer (bare : world.Bare) (nameless : world.Nameless) (zeroed : world.Zeroed) {last : Term} {named : Int} {type : Term} (last_ : ∀ id ∈ last.frees, id = named) (type_ : type.frees = []) : ∀ (count : Nat) {h : Hypotheses} {keys : List Int} {sort : Term} {level : Level} {rank : Nat → Level},
    InRow h types keys → (∀ place, place < keys.length → ∃ sort, Typed world h ((types place).standing (keys.take place)) sort ∧ Becomes world h sort (.sort (rank place))) → h named = some type →
    (∀ place, place < count → (types (keys.length + place)).frees = [] ∧ (types (keys.length + place)).loose ≤ keys.length + place) →
    Typed world h ((Term.gathered false count (fun place => types (keys.length + place)) last).standing keys) sort → Becomes world h sort (.sort level) →
    ∃ (after : Hypotheses) (more : List Int) (rank' : Nat → Level) (sort' : Term) (level' : Level), more.length = count ∧ InRow after types (keys ++ more) ∧
      (∀ place, place < (keys ++ more).length → ∃ sort, Typed world after ((types place).standing ((keys ++ more).take place)) sort ∧ Becomes world after sort (.sort (rank' place))) ∧ (∀ place, place < keys.length → rank' place = rank place) ∧
      after named = some type ∧ named ∉ more ∧ Typed world after (last.standing (keys ++ more)) sort' ∧ Becomes world after sort' (.sort level') ∧
      ∀ given, level'.value given ≠ 0 → level.value given ≠ 0 ∧ ∀ place, place < count → (rank' (keys.length + place)).value given ≤ level.value given := by
  intro count
  induction count with
  | zero =>
    intro h keys sort level rank row ranks known _ typed becomes
    exact ⟨h, [], rank, sort, level, rfl, by rwa [List.append_nil], by rwa [List.append_nil], fun _ _ => rfl, known, List.not_mem_nil, by rwa [List.append_nil], becomes, fun _ some_ => ⟨some_, nofun⟩⟩
  | succ count ih =>
    intro h keys sort level rank row ranks known further typed becomes
    rw [gathered_more] at typed
    obtain ⟨key, sort_, first, inner, level', whole_, rfl, domain, domain_, fresh, body_, inner_, same⟩ := typed.pi_parted
    cases becomes.sort_still zeroed rfl
    obtain ⟨own, new⟩ := another (named :: keys)
    obtain ⟨new_named, new⟩ := not_or.mp fun is => new (List.mem_cons.mpr is)
    have shift : (fun place => types (keys.length + 1 + place)) = fun place => types (keys.length + (place + 1)) := funext fun place => by rw [Nat.add_assoc, Nat.add_comm 1]
    let these : Int → Prop := fun id => id ∈ keys ∨ id = named
    have all : Closed h (· ∈ keys) := List.take_length (l := keys) ▸ row.inside keys.length
    have closed : Closed h these := fun id held among is other at_ => by
      rcases among with among | rfl
      · exact .inl (all id held among is other at_)
      · cases known.symm.trans is; rw [type_] at at_; cases at_
    let after := (h.only these).with own ((types keys.length).standing keys)
    have stays {id : Int} {held : Term} (inside : these id) (is : h id = some held) : after id = some held := by
      have : id ≠ own := fun same => inside.elim (fun among => new (same ▸ among)) fun other => new_named (same.symm.trans other)
      simp [after, Hypotheses.with, Hypotheses.only, this, inside, is]
    have own_ : after own = some ((types keys.length).standing keys) := by simp [after, Hypotheses.with]
    have first_ := further 0 (by omega)
    rw [Nat.add_zero] at first_ domain fresh body_ inner_
    have inside : ∀ term ∈ [(types keys.length).standing keys, (Term.gathered false count (fun place => types (keys.length + (place + 1))) last).standing keys 1], Inside these term := fun term among id is => by
      rcases List.mem_cons.mp among with rfl | among
      · exact .inl (standing_frees first_.1 is)
      · cases List.mem_singleton.mp among
        refine (frees_placed_all is).elim (fun is => .inr (last_ id ?_)) fun ⟨_, among, is⟩ => .inl ?_
        · exact gathered_named (fun place few => (further (place + 1) (by omega)).1) is
        · obtain ⟨_, inside, rfl⟩ := List.mem_map.mp among; cases List.mem_singleton.mp is; exact inside
    obtain ⟨inner', typed', becomes'⟩ := body_.reopened bare nameless fresh (after := after) (own := own) (fun term among reached => (reached.stays closed (inside term among)).1.elim new new_named) own_ fun term among id held reached is => stays (reached.stays closed (inside term among)).1 is
    have becomes' := becomes' _ inner_
    rw [show ((Term.gathered false count (fun place => types (keys.length + (place + 1))) last).standing keys 1).read own = _ from standing_read, ← shift] at typed'
    have later : Later (h.only (· ∈ keys)) after := fun {id held} is => by
      simp only [Hypotheses.only] at is; split at is
      · next among => exact stays (.inl among) is
      · cases is
    have kept : InRow after types keys := { row with known := fun place key is => stays (.inl (List.mem_of_getElem? is)) (row.known place key is) }
    have row' := kept.next new own_ first_
    have moved {term sort : Term} {level : Level} (bare_ : ∀ id ∈ term.frees, id ∈ keys) (typed : Typed world h term sort) (is : Becomes world h sort (.sort level)) : Typed world after term sort ∧ Becomes world after sort (.sort level) :=
      let ⟨typed, inside⟩ := typed.alone bare all bare_
      ⟨typed.later later, (is.alone bare all inside (Inside.bare rfl)).later later⟩
    have long : (keys ++ [own]).length = keys.length + 1 := by simp
    obtain ⟨last_after, more, rank', sort', level'', count_, longer_, ranks', before, known', new', typed'', becomes'', levels⟩ := ih (keys := keys ++ [own]) (rank := fun place => if place < keys.length then rank place else first) row' (fun place low => by
        rw [long] at low
        by_cases less : place < keys.length
        · obtain ⟨sort, typed, is⟩ := ranks place less
          rw [ite_eq_left less, List.take_append_of_le_length (by omega)]
          exact ⟨sort, moved (fun id is => List.take_subset _ _ (standing_frees (row.bare place less) is)) typed is⟩
        · obtain rfl : place = keys.length := by omega
          rw [ite_eq_right less, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
          exact ⟨_, moved (fun id is => standing_frees first_.1 is) domain domain_⟩)
      (stays (.inr rfl) known)
      (fun place low => by have := further (place + 1) (by omega); rw [long, show keys.length + 1 + place = keys.length + (place + 1) by omega]; exact this) (by rw [long]; exact typed') becomes'
    rw [List.append_assoc, List.singleton_append] at longer_ ranks' typed''
    refine ⟨last_after, own :: more, rank', sort', level'', by simp [count_], longer_, ranks', fun place low => ?_, known', fun among => (List.mem_cons.mp among).elim (fun same => new_named same.symm) new', typed'', becomes'', fun given some_ => ?_⟩
    · rw [before place (by omega), ite_eq_left low]
    · obtain ⟨some_, each⟩ := levels given some_
      have value : level.value given = Nat.max (first.value given) (level'.value given) := (same given).trans (ite_eq_right some_)
      have left : first.value given ≤ level.value given := value ▸ Nat.le_max_left _ _
      have right : level'.value given ≤ level.value given := value ▸ Nat.le_max_right _ _
      refine ⟨by omega, fun place low => ?_⟩
      cases place with
      | zero => rw [Nat.add_zero, before _ (by omega), ite_eq_right (Nat.lt_irrefl _)]; exact left
      | succ place => have := each place (by omega); rw [long, show keys.length + 1 + place = keys.length + (place + 1) by omega] at this; exact Nat.le_trans this right
#print axioms function
#print axioms ranked
#print axioms rank
#print axioms longer
end InRow
end Language.Kernel
