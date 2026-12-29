/- What a type with parameters says as wax declares it is read as what MetaLean's says. -/
import links_stand
import grounded
import parametric
import branches
namespace Language.Kernel
open Metalean

variable {ζ ζ' : Sigs} {ℓ ℓ' n m : Nat}
/-! ### Terms under other levels, and in a larger environment -/

theorem inward_instL {bound : Nat → Expr ζ ℓ n} {put_ : Param ℓ → Metalean.Level ℓ'} : (fun index => (inward bound index){put_}) = inward fun index => (bound index){put_} := by
  funext index; cases index <;> simp [inward]
/-- What these constants are read as at some levels is, with others put for the parameters of these, what they are read as at what the levels become; so are literals and fields. -/
structure Meanings.Steady (M : Meanings ζ) (among : Int → Prop) : Prop where
  constant : ∀ id, among id → ∀ {ℓ ℓ' : Nat} (levels : List (Metalean.Level ℓ)) (put_ : Param ℓ → Metalean.Level ℓ'), (M.constant id levels){put_} = M.constant id (levels.map (·{put_}))
  number : ∀ count {ℓ ℓ' : Nat} (put_ : Param ℓ → Metalean.Level ℓ'), (M.number count : Expr ζ ℓ 0){put_} = M.number count
  text : ∀ value {ℓ ℓ' : Nat} (put_ : Param ℓ → Metalean.Level ℓ'), (M.text value : Expr ζ ℓ 0){put_} = M.text value
  projection : ∀ owner field {ℓ ℓ' n : Nat} (put_ : Param ℓ → Metalean.Level ℓ') (e : Expr ζ ℓ n), (M.projection owner field e){put_} = M.projection owner field (e{put_})
theorem Meanings.Steady.literal {M : Meanings ζ} {among : Int → Prop} (steady : M.Steady among) (put_ : Param ℓ → Metalean.Level ℓ') (t : Term) : (M.literal t : Expr ζ ℓ 0){put_} = M.literal t := by
  unfold Meanings.literal; cases t.count <;> simp [steady.number]
/-- A term that names no others keeps so. -/
theorem Term.meant_instL {M : Meanings ζ} {among : Int → Prop} (steady : M.Steady among) {t : Term} {given_ : String → Metalean.Level ℓ} {put_ : Param ℓ → Metalean.Level ℓ'} : (∀ id, t.uses id → among id) → ∀ {n : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n},
    (t.meant M given_ free bound){put_} = t.meant M (fun name => (given_ name){put_}) (fun id => (free id){put_}) fun index => (bound index){put_} := by
  induction t with
  | lambda _ _ ih jh | pi _ _ ih jh => intro names; intros; simp [Term.meant, ih fun id is => names id (.inl is), jh fun id is => names id (.inr is), inward_instL]
  | letIn _ _ _ ih jh kh => intro names; intros; simp [Term.meant, ih fun id is => names id (.inl is), jh fun id is => names id (.inr (.inl is)), kh fun id is => names id (.inr (.inr is)), inward_instL]
  | apply _ _ ih jh => intro names; intros; simp [Term.meant, ih fun id is => names id (.inl is), jh fun id is => names id (.inr is)]
  | sort => intros; simp [Term.meant, Level.meant_given]
  | constant id levels => intro names; intros; simp [Term.meant, steady.constant id (names id rfl), List.map_map, Function.comp_def, Level.meant_given]
  | projection owner _ _ ih => intro names; intros; simp [Term.meant, steady.projection owner, ih fun id is => names id (.inr is)]
  | numeral | large => intros; simp [Term.meant, steady.literal]
  | quoted => intros; simp [Term.meant, steady.text]
  | bound | free => intros; rfl
theorem inward_map {bound : Nat → Expr ζ ℓ n} {within : ζ ≤ ζ'} : (fun index => (inward bound index).map within) = inward fun index => (bound index).map within := by
  funext index; cases index <;> simp [inward]
/-- These constants, literals and fields are read alike in both environments. -/
structure Meanings.Alike (within : ζ ≤ ζ') (M : Meanings ζ) (M' : Meanings ζ') (among : Int → Prop) : Prop where
  constant : ∀ id, among id → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), (M.constant id levels).map within = M'.constant id levels
  number : ∀ count {ℓ : Nat}, (M.number count : Expr ζ ℓ 0).map within = M'.number count
  text : ∀ value {ℓ : Nat}, (M.text value : Expr ζ ℓ 0).map within = M'.text value
  projection : ∀ owner, among owner → ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), (M.projection owner field e).map within = M'.projection owner field (e.map within)
theorem Term.meant_map {M : Meanings ζ} {M' : Meanings ζ'} {among : Int → Prop} {within : ζ ≤ ζ'} (alike : M.Alike within M' among) {t : Term} {given_ : String → Metalean.Level ℓ} : (∀ id, t.uses id → among id) → ∀ {n : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n},
    (t.meant M given_ free bound).map within = t.meant M' given_ (fun id => (free id).map within) fun index => (bound index).map within := by
  have literal : ∀ t : Term, (M.literal t : Expr ζ ℓ 0).map within = M'.literal t := fun t => by unfold Meanings.literal; cases t.count <;> simp [alike.number]
  induction t with
  | lambda _ _ ih jh | pi _ _ ih jh => intro names; intros; simp [Term.meant, ih fun id is => names id (.inl is), jh fun id is => names id (.inr is), inward_map]
  | letIn _ _ _ ih jh kh => intro names; intros; simp [Term.meant, ih fun id is => names id (.inl is), jh fun id is => names id (.inr (.inl is)), kh fun id is => names id (.inr (.inr is)), inward_map]
  | apply _ _ ih jh => intro names; intros; simp [Term.meant, ih fun id is => names id (.inl is), jh fun id is => names id (.inr is)]
  | sort => intros; simp [Term.meant]
  | constant id levels => intro names; intros; simp [Term.meant, alike.constant id (names id rfl)]
  | projection owner _ _ ih => intro names; intros; simp [Term.meant, alike.projection owner (names owner (.inl rfl)), ih fun id is => names id (.inr is)]
  | numeral | large => intros; simp [Term.meant, literal]
  | quoted => intros; simp [Term.meant, alike.text]
  | bound | free => intros; rfl
/-- The reading rests on the level parameters the term names alone. -/
theorem Level.meant_named {level : Level} {given_ given_' : String → Metalean.Level ℓ} (same : ∀ name ∈ level.parameters, given_ name = given_' name) : level.meant given_ = level.meant given_' := by
  induction level <;> simp_all [Level.meant, Level.parameters]
theorem Term.meant_levels {t : Term} {M : Meanings ζ} {given_ given_' : String → Metalean.Level ℓ} : (∀ name ∈ t.parameters, given_ name = given_' name) → ∀ {n : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n}, t.meant M given_ free bound = t.meant M given_' free bound := by
  induction t with
  | sort level => intro same; intros; simp only [Term.meant]; rw [Level.meant_named same]
  | constant id levels =>
    intro same; intros; simp only [Term.meant]
    rw [List.map_congr_left fun level among => Level.meant_named fun name is => same name (List.mem_flatMap.mpr ⟨level, among, is⟩)]
  | lambda _ _ ih jh | pi _ _ ih jh | apply _ _ ih jh => intro same; intros; simp only [Term.meant]; rw [ih fun _ is => same _ (List.mem_append_left _ is), jh fun _ is => same _ (List.mem_append_right _ is)]
  | letIn _ _ _ ih jh kh => intro same; intros; simp only [Term.meant]; rw [ih fun _ is => same _ (List.mem_append_left _ (List.mem_append_left _ is)), jh fun _ is => same _ (List.mem_append_left _ (List.mem_append_right _ is)), kh fun _ is => same _ (List.mem_append_right _ is)]
  | projection _ _ _ ih => intro same; intros; simp only [Term.meant]; rw [ih same]
  | _ => intros; rfl
/-- A term whose binders stand elsewhere is read with these found there. -/
theorem Term.renumbered_meant {t : Term} {new : Nat → Nat} {M : Meanings ζ} {given_ : String → Metalean.Level ℓ} : ∀ {n depth : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n},
    (t.renumbered new depth).meant M given_ free bound = t.meant M given_ free fun index => bound (if index < depth then index else new (index - depth) + depth) := by
  have inner {n depth : Nat} {bound : Nat → Expr ζ ℓ n} : (fun index => inward bound (if index < depth + 1 then index else new (index - (depth + 1)) + (depth + 1))) = inward fun index => bound (if index < depth then index else new (index - depth) + depth) := by
    funext index; cases index with
    | zero => simp [inward]
    | succ index => by_cases low : index < depth <;> simp [low, inward, ← Nat.add_assoc]
  induction t <;> intros <;> first | rfl | simp_all [Term.renumbered, Term.meant]
/-- With more binders between it and what is outside, it is read past them. -/
theorem Term.raised_meant {t : Term} {by_ depth : Nat} {M : Meanings ζ} {given_ : String → Metalean.Level ℓ} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n} :
    (t.raised by_ depth).meant M given_ free bound = t.meant M given_ free fun index => bound (if index < depth then index else index + by_) :=
  Term.renumbered_meant.trans (congrArg _ (funext fun index => by by_cases low : index < depth <;> simp only [low, ↓reduceIte]; congr 1; omega))
theorem Term.renumbered_still {t : Term} {new : Nat → Nat} (still : ∀ index, new index = index) : ∀ {depth : Nat}, t.renumbered new depth = t := by
  induction t <;> intros <;> first | rfl | simp_all [Term.renumbered]

/-- Where a term is read as one thing, whatever it mentions is given alike. -/
theorem Term.meant_mentions {t : Term} {M : Meanings ζ} {given_ : String → Metalean.Level ℓ} : ∀ {n depth : Nat} {free free' : Int → Expr ζ ℓ n} {bound bound' : Nat → Expr ζ ℓ n}, t.Mentions depth → t.meant M given_ free bound = t.meant M given_ free' bound' → bound depth = bound' depth := by
  have deep {n depth : Nat} {bound bound' : Nat → Expr ζ ℓ n} (same : inward bound (depth + 1) = inward bound' (depth + 1)) : bound depth = bound' depth := by
    have := congrArg (fun e : Expr ζ ℓ (n + 1) => e.inst .prop) same
    simpa [inward] using this
  induction t with
  | bound index => intro _ _ _ _ _ _ is same; cases is; exact same
  | lambda _ _ ih jh | pi _ _ ih jh => intro _ _ _ _ _ _ is same; simp only [Term.meant] at same; injection same with _ a b; exact is.elim (ih · a) fun is => deep (jh is b)
  | apply _ _ ih jh => intro _ _ _ _ _ _ is same; simp only [Term.meant] at same; injection same with _ a b; exact is.elim (ih · a) (jh · b)
  | letIn _ _ _ ih jh kh => intro _ _ _ _ _ _ is same; simp only [Term.meant] at same; injection same with _ a b c; exact is.elim (ih · a) fun is => is.elim (jh · b) fun is => deep (kh is c)
  | _ => intro _ _ _ _ _ _ is; exact is.elim

/-! ### Many binders -/

/-- A telescope of these types. -/
def tele (M : Meanings ζ) (given_ : String → Metalean.Level ℓ) (free : Int → Expr ζ ℓ n) (bound : Nat → Expr ζ ℓ n) (types : Nat → Term) (count : Nat) : Ctx ζ ℓ n (n + count) :=
  .ofEntries fun place : Fin count => (types place).meant M given_ (fun id => (free id).wkN place) (Links.deeper bound place)
variable {M : Meanings ζ} {given_ : String → Metalean.Level ℓ} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n} {types : Nat → Term}
theorem gathered_read {function : Bool} : ∀ {count : Nat} {body : Term}, (Term.gathered function count types body).meant M given_ free bound =
    (if function then Ctx.lam else Ctx.pi) (body.meant M given_ (fun id => (free id).wkN count) (Links.deeper bound count)) (tele M given_ free bound types count) := by
  intro count
  induction count with
  | zero => intro; cases function <;> rfl
  | succ count ih =>
    intro body
    rw [Term.gathered, List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, ← Term.gathered, ih]
    cases function <;> rfl
theorem app_wkN {f a : Expr ζ ℓ n} : ∀ {k : Nat}, (Expr.app f a).wkN k = .app (f.wkN k) (a.wkN k) := fun {k} => by rw [Expr.wkN_eq_subst, Expr.wkN_eq_subst, Expr.wkN_eq_subst]; rfl
theorem deeper_binder {count depth : Nat} (place : Fin count) : Links.deeper (Links.deeper bound count) depth (depth + (count - 1 - place)) = (.var (Fin.natAdd n place) : Expr ζ ℓ (n + count)).wkN depth := by
  rw [Links.deeper_past, Links.deeper_at]
/-- The binders are read as the variables they are. -/
theorem binders_read {free : Int → Expr ζ ℓ m} {bound : Nat → Expr ζ ℓ m} {count depth : Nat} : (binders count depth).map (·.meant M given_ free bound) = (List.range count).map fun place => bound (depth + (count - 1 - place)) := by
  rw [binders, List.map_map]; rfl
theorem apps_range {f : Expr ζ ℓ n} {count : Nat} {g : Nat → Expr ζ ℓ n} {xs : Fin count → Expr ζ ℓ n} (same : ∀ place : Fin count, g place = xs place) : f.appList ((List.range count).map g) = f.apps xs := by
  rw [Links.appList_range]; exact congrArg _ (funext same)
/-- A place after none is a place. -/
theorem none_before {count : Nat} (place : Fin (0 + count)) : ∃ other : Fin count, place = Fin.natAdd 0 other := ⟨place.cast (Nat.zero_add _), Fin.ext (Nat.zero_add _).symm⟩
theorem binders_long {count depth : Nat} : (binders count depth).length = count := by simp [binders]

/-! ### What such a type says -/

theorem deeper_instL {levels : Param ℓ → Metalean.Level ℓ'} {count : Nat} : (fun index => (Links.deeper bound count index){levels}) = Links.deeper (fun index => (bound index){levels}) count := by
  induction count with
  | zero => rfl
  | succ count ih => exact inward_instL.trans (congrArg inward ih)
theorem deeper_map {within : ζ ≤ ζ'} {count : Nat} : (fun index => (Links.deeper bound count index).map within) = Links.deeper (fun index => (bound index).map within) count := by
  induction count with
  | zero => rfl
  | succ count ih => exact inward_map.trans (congrArg inward ih)
namespace Shape
variable {shape : Shape} {own : Bool}
theorem places_are {place : Nat} : place ∈ shape.places own ↔ shape.turns[place]?.map Option.isSome = some own := by
  simp only [places, List.mem_filter, List.mem_range, beq_iff_eq]
  exact ⟨And.right, fun is => ⟨(by by_contra late; rw [List.getElem?_eq_none (by omega)] at is; cases is), is⟩⟩
theorem places_sorted : (shape.places own).Pairwise (· < ·) := List.pairwise_lt_range.filter _
theorem places_low (at_ : Fin (shape.places own).length) : (shape.places own)[at_] < shape.size := List.mem_range.mp (List.mem_filter.mp (List.getElem_mem at_.isLt)).1
/-- The place of one of the others, or of one of the type itself. -/
def seat (shape : Shape) : Fin shape.fields ⊕ Fin shape.holds → Fin shape.size
  | .inl at_ => ⟨(shape.places false)[at_], places_low at_⟩
  | .inr at_ => ⟨(shape.places true)[at_], places_low at_⟩
theorem seat_once : Function.Bijective shape.seat := by
  have once : ∀ {own : Bool} {one other : Fin (shape.places own).length}, (shape.places own)[one] = (shape.places own)[other] → one = other := fun {_ _ _} same => Fin.ext ((List.Nodup.getElem_inj_iff (places_sorted.imp Nat.ne_of_lt)).mp same)
  have unlike : ∀ (one : Fin (shape.places false).length) (other : Fin (shape.places true).length), (shape.places false)[one] ≠ (shape.places true)[other] := fun one other same => by
    have a := places_are.mp (List.getElem_mem one.isLt); have b := places_are.mp (List.getElem_mem other.isLt)
    rw [show (shape.places false)[one.val] = (shape.places true)[other.val] from same, b] at a; cases a
  constructor
  · rintro (one | one) (other | other) same <;> have same := congrArg Fin.val same
    · exact congrArg Sum.inl (once same)
    · exact absurd same (unlike one other)
    · exact absurd same.symm (unlike other one)
    · exact congrArg Sum.inr (once same)
  · intro place
    have there : ∀ {own}, (shape.turns[place.val]'place.isLt).isSome = own → place.val ∈ shape.places own := fun is => places_are.mpr (by rw [List.getElem?_eq_getElem place.isLt]; exact congrArg some is)
    cases is : (shape.turns[place.val]'place.isLt).isSome with
    | false =>
      obtain ⟨at_, low, same⟩ := List.getElem_of_mem (there is)
      exact ⟨.inl ⟨at_, low⟩, Fin.ext same⟩
    | true =>
      obtain ⟨at_, low, same⟩ := List.getElem_of_mem (there is)
      exact ⟨.inr ⟨at_, low⟩, Fin.ext same⟩
/-- Which value stands at a place. -/
noncomputable def turn (shape : Shape) : Fin shape.size ≃ Fin shape.fields ⊕ Fin shape.holds := (Equiv.ofBijective shape.seat seat_once).symm
theorem turn_field (at_ : Fin shape.fields) : (shape.turn.symm (.inl at_)).val = (shape.places false)[at_] := rfl
theorem turn_own (at_ : Fin shape.holds) : (shape.turn.symm (.inr at_)).val = (shape.places true)[at_] := rfl
theorem turn_early (one other : Fin shape.fields) (less : one < other) : shape.turn.symm (.inl one) < shape.turn.symm (.inl other) := List.pairwise_iff_getElem.mp places_sorted _ _ one.isLt other.isLt less
theorem sorted_before {numbers : List Nat} (sorted : numbers.Pairwise (· < ·)) (at_ : Nat) (low : at_ < numbers.length) : (numbers.filter (· < numbers[at_])).length = at_ := by
  have split : ∀ last : Nat, numbers.filter (· < last) = (numbers.take at_).filter (· < last) ++ (numbers.drop at_).filter (· < last) := fun last => by rw [← List.filter_append, List.take_append_drop]
  rw [split, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil, List.length_take, Nat.min_eq_left (Nat.le_of_lt low)]
  · intro place among
    obtain ⟨index, low', rfl⟩ := List.getElem_of_mem among
    simp only [List.length_drop] at low'
    rw [List.getElem_drop]
    simp only [decide_eq_true_eq, Nat.not_lt]
    rcases Nat.eq_zero_or_pos index with rfl | some_
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp sorted _ _ low (by omega) (by omega))
  · intro place among
    obtain ⟨index, low', rfl⟩ := List.getElem_of_mem among
    simp only [List.length_take] at low'
    rw [List.getElem_take]
    exact decide_eq_true (List.pairwise_iff_getElem.mp sorted _ _ (by omega) low (by omega))
/-- As many of a kind stand before one as its number says. -/
theorem before_at (at_ : Fin (shape.places own).length) : shape.before own ((shape.places own)[at_]) = at_ := sorted_before places_sorted at_ at_.isLt
theorem before_low {place : Nat} : shape.before own place ≤ (shape.places own).length := List.length_filter_le _ _
/-- All of them stand before the end. -/
theorem before_end : shape.before own shape.size = (shape.places own).length :=
  congrArg List.length (List.filter_eq_self.mpr fun _ among => decide_eq_true (List.mem_range.mp (List.mem_filter.mp among).1))
/-- One stands before a place where its number is among those before it. -/
theorem before_one {place : Nat} (one : Fin (shape.places own).length) (low : one.val < shape.before own place) : (shape.places own)[one] < place := by
  by_contra late
  have none_ : ((shape.places own).drop one.val).filter (· < place) = [] := List.filter_eq_nil_iff.mpr fun other among => by
    obtain ⟨index, low', rfl⟩ := List.getElem_of_mem among
    rw [List.length_drop] at low'
    rw [List.getElem_drop, decide_eq_true_eq]
    have : (shape.places own)[one.val] ≤ (shape.places own)[one.val + index] := by
      rcases Nat.eq_zero_or_pos index with rfl | some_
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp places_sorted _ _ one.isLt (by omega) (by omega))
    exact fun less => late (Nat.lt_of_le_of_lt this less)
  have split := congrArg (fun numbers => (numbers.filter (· < place)).length) (List.take_append_drop one.val (shape.places own))
  simp only [List.filter_append, none_, List.append_nil] at split
  have := List.length_filter_le (· < place) ((shape.places own).take one.val)
  rw [split, List.length_take] at this
  exact absurd low (by rw [before]; omega)
theorem own_at_is (at_ : Fin shape.holds) : shape.own_at at_ = (shape.places true)[at_] := by rw [own_at, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem at_.isLt]; rfl
theorem not_own (field : Fin shape.fields) : ¬ shape.turns[(shape.places false)[field]]?.map Option.isSome = some true := fun other => by
  have := places_are.mp (List.getElem_mem (l := shape.places false) field.isLt)
  rw [show (shape.places false)[field.val] = (shape.places false)[field] from rfl, other] at this; cases this
theorem turn_behind (one : Fin shape.holds) (field : Fin shape.fields) (low : field.val < shape.before false (shape.own_at one)) : shape.turn.symm (.inl field) < shape.turn.symm (.inr one) := by
  have := before_one field low
  rwa [own_at_is] at this
end Shape
/-- In lists after one another each entry has its place, and each place its entry. -/
theorem rows_at {α : Type} : ∀ {rows : List (List α)} {at_ : Nat} {row : List α} {one : Nat}, rows[at_]? = some row → one < row.length → rows.flatten[((rows.take at_).map List.length).sum + one]? = row[one]? := fun {rows} => by
  induction rows with
  | nil => exact fun is => by simp at is
  | cons first rest ih =>
    intro at_ row one is low
    cases at_ with
    | zero => cases is; simp [List.getElem?_append_left low]
    | succ at_ =>
      rw [List.flatten_cons, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih is low
theorem rows_cover {α : Type} : ∀ {rows : List (List α)} {place : Nat}, place < rows.flatten.length → ∃ at_ row one, rows[at_]? = some row ∧ one < row.length ∧ place = ((rows.take at_).map List.length).sum + one := fun {rows} => by
  induction rows with
  | nil => exact fun low => absurd low (Nat.not_lt_zero _)
  | cons first rest ih =>
    intro place low
    by_cases early : place < first.length
    · exact ⟨0, first, place, rfl, early, by simp⟩
    · obtain ⟨at_, row, one, is, low', same⟩ := ih (place := place - first.length) (by rw [List.flatten_cons, List.length_append] at low; omega)
      exact ⟨at_ + 1, row, one, is, low', by rw [List.take_succ_cons, List.map_cons, List.sum_cons]; omega⟩
theorem rows_once {α : Type} : ∀ {rows : List (List α)} {at_ at_' : Nat} {row row' : List α} {one one' : Nat}, rows[at_]? = some row → rows[at_']? = some row' → one < row.length → one' < row'.length →
    ((rows.take at_).map List.length).sum + one = ((rows.take at_').map List.length).sum + one' → at_ = at_' ∧ one = one' := fun {rows} => by
  induction rows with
  | nil => exact fun is => by simp at is
  | cons first rest ih =>
    intro at_ at_' row row' one one' is is' low low' same
    cases at_ <;> cases at_' <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, List.take_zero, List.take_succ_cons, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons] at is is' same
    · exact ⟨rfl, by omega⟩
    · subst is; omega
    · subst is'; omega
    · obtain ⟨a, b⟩ := ih is is' low low' (by omega); exact ⟨congrArg (· + 1) a, b⟩
namespace Pattern
variable {pattern : Pattern}
/-- Its place among all. -/
def spot (pattern : Pattern) (case : pattern.Case) : Nat := pattern.first case.1 + case.2
theorem rows_are {place : Nat} : (((pattern.kinds.mapIdx fun place kin => kin.cases.map (place, ·)).take place).map List.length).sum = pattern.first place := by
  rw [first]
  refine congrArg List.sum (List.ext_getElem? fun at_ => ?_)
  simp only [List.getElem?_map, List.getElem?_take, List.getElem?_mapIdx]
  split
  · cases pattern.kinds[at_]? <;> simp
  · rfl
theorem shapes_at (case : pattern.Case) : pattern.shapes[pattern.spot case]? = some (case.1.val, pattern.shape case) := by
  rw [shapes, spot, ← rows_are]
  refine (rows_at (row := (pattern.kin case.1).cases.map (case.1.val, ·)) ?_ (by rw [List.length_map]; exact case.2.isLt)).trans ?_
  · rw [List.getElem?_mapIdx, List.getElem?_eq_getElem case.1.isLt, kin_is case.1.isLt]; rfl
  · rw [List.getElem?_map, List.getElem?_eq_getElem case.2.isLt]; rfl
theorem spot_low (case : pattern.Case) : pattern.spot case < pattern.total := (List.getElem?_eq_some_iff.mp (shapes_at case)).1
theorem spot_once : Function.Bijective fun case : pattern.Case => (⟨pattern.spot case, spot_low case⟩ : Fin pattern.total) := by
  have row : ∀ s : Fin pattern.kinds.length, (pattern.kinds.mapIdx fun place kin => kin.cases.map (place, ·))[s.val]? = some ((pattern.kin s).cases.map (s.val, ·)) := fun s => by
    rw [List.getElem?_mapIdx, List.getElem?_eq_getElem s.isLt, kin_is s.isLt]; rfl
  constructor
  · rintro ⟨s, one⟩ ⟨s', one'⟩ same
    have same := congrArg Fin.val same
    simp only [spot, ← rows_are] at same
    obtain ⟨a, b⟩ := rows_once (row s) (row s') (by rw [List.length_map]; exact one.isLt) (by rw [List.length_map]; exact one'.isLt) same
    obtain rfl := Fin.ext a; obtain rfl := Fin.ext b; rfl
  · intro place
    obtain ⟨at_, row_, one, is, low, same⟩ := rows_cover place.isLt
    have at_low : at_ < pattern.kinds.length := by simpa using (List.getElem?_eq_some_iff.mp is).1
    obtain rfl := Option.some.inj ((row ⟨at_, at_low⟩).symm.trans is)
    rw [List.length_map] at low
    exact ⟨⟨⟨at_, at_low⟩, ⟨one, low⟩⟩, Fin.ext (by simp only [spot, ← rows_are]; exact same.symm)⟩
noncomputable def flat (pattern : Pattern) : pattern.Case ≃ Fin pattern.total := Equiv.ofBijective _ spot_once
theorem flat_is (case : pattern.Case) : (pattern.flat case).val = pattern.spot case := rfl
/-- Of which type a value a case holds is. -/
def of (pattern : Pattern) (case : pattern.Case) (own : Nat) : Fin pattern.kinds.length := if low : (pattern.shape case).kin own < pattern.kinds.length then ⟨_, low⟩ else case.1
theorem of_is (said : pattern.Says) (case : pattern.Case) (own : Fin (pattern.shape case).holds) : (pattern.of case own).val = (pattern.shape case).kin own := by
  rw [of, dite_eq_left (said.own _ (kin_among case.1) _ (shape_among case) own own.isLt)]
/-- The types in MetaLean. -/
@[reducible] noncomputable def template (pattern : Pattern) : Branching where
  levels := pattern.names.length
  params := 0 + pattern.params
  sorts := pattern.kinds.length
  indices s := (pattern.kin s).indices
  cases s := (pattern.kin s).cases.length
  fields case := (pattern.shape case).fields
  holds case := (pattern.shape case).holds
  size case := (pattern.shape case).size
  turn case := (pattern.shape case).turn
  early _ := Shape.turn_early
  of case own := pattern.of case own
  arms case own := (pattern.shape case).arms own
  ahead case own := (pattern.shape case).before false ((pattern.shape case).own_at own)
  ahead_low _ _ := Shape.before_low
  behind _ := Shape.turn_behind
  level := pattern.level.meant (own_level pattern.names)
  above := pattern.above
  total := pattern.total
  flat := pattern.flat
/-- What is read within the parameters. -/
def inside (ζ : Sigs) (ℓ params : Nat) : Nat → Expr ζ ℓ (0 + params) := Links.deeper (fun _ => .prop) params
/-- What is said over the parameters and so many of the others a case holds. -/
noncomputable def told (pattern : Pattern) (M : Meanings ζ) (count : Nat) (term : Term) : Expr ζ pattern.names.length (0 + pattern.params + count) :=
  term.meant M (own_level pattern.names) (fun _ => (((.prop : Expr ζ _ 0).wkN pattern.params).wkN count)) (Links.deeper (inside ζ _ pattern.params) count)
/-- And what is said over so many values more. -/
noncomputable def told_in (pattern : Pattern) (M : Meanings ζ) (count more : Nat) (term : Term) : Expr ζ pattern.names.length (0 + pattern.params + count + more) :=
  term.meant M (own_level pattern.names) (fun _ => ((((.prop : Expr ζ _ 0).wkN pattern.params).wkN count).wkN more)) (Links.deeper (Links.deeper (inside ζ _ pattern.params) count) more)
noncomputable def text (pattern : Pattern) (M : Meanings ζ) : pattern.template.Text ζ where
  params := tele M (own_level pattern.names) (fun _ => .prop) (fun _ => .prop) pattern.param pattern.params
  indices s := tele M (own_level pattern.names) (fun _ => (.prop : Expr ζ _ 0).wkN pattern.params) (inside ζ _ pattern.params) (pattern.kin s).index (pattern.kin s).indices
  field case place := pattern.told M place ((pattern.shape case).field place)
  rank case place := ((pattern.shape case).rank place).meant (own_level pattern.names)
  arm case own place := pattern.told_in M _ place ((pattern.shape case).arm own place)
  arm_rank case own place := ((pattern.shape case).arm_rank own place).meant (own_level pattern.names)
  aim case own i := pattern.told_in M _ _ ((pattern.shape case).aim own i)
  target case i := pattern.told M _ ((pattern.shape case).target i)
/-- What it says names only what keeps under other levels. -/
structure Spoken (pattern : Pattern) (M : Meanings ζ) : Prop extends pattern.Says where
  steady : ∃ among, M.Steady among ∧ pattern.Names among
theorem tele_instL {among : Int → Prop} {names : List String} {levels : List (Metalean.Level ℓ)} (long : levels.length = names.length) {M : Meanings ζ} (steady : M.Steady among) {free : Int → Expr ζ names.length n} {bound : Nat → Expr ζ names.length n} {types : Nat → Term} {count : Nat} (known : ∀ place, place < count → ∀ id, (types place).uses id → among id) :
    (tele M (own_level names) free bound types count){by_place names.length levels} = tele M (by_name names levels) (fun id => (free id){by_place names.length levels}) (fun index => (bound index){by_place names.length levels}) types count := by
  rw [tele, Ctx.ofEntries_instL]
  refine congrArg Ctx.ofEntries (funext fun place => ?_)
  rw [Term.meant_instL steady (known place place.isLt), deeper_instL]
  rw [show (fun name => (own_level names name){by_place names.length levels}) = by_name names levels from funext fun _ => own_level_is long]
  congr 1; funext id; exact Expr.wkN_instL ..
theorem params_at (spoken : pattern.Spoken M) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) : (pattern.text M).params{by_place pattern.template.levels levels} = tele M (by_name pattern.names levels) (fun _ => .prop) (fun _ => .prop) pattern.param pattern.params :=
  let ⟨_, steady, names⟩ := spoken.steady; (tele_instL long steady names.params).trans rfl
/-- A term over the parameters, so many of the others and so many values more, that keeps under other levels. -/
structure Known (pattern : Pattern) (M : Meanings ζ) (count more : Nat) (term : Term) : Prop where
  within : pattern.Within (count + pattern.params + more) term
  steady : ∃ among, M.Steady among ∧ ∀ id, term.uses id → among id
namespace Spoken
variable (spoken : pattern.Spoken M)
include spoken
theorem known_index (s : Fin pattern.kinds.length) (i : Fin (pattern.kin s).indices) : pattern.Known M i 0 ((pattern.kin s).index i) :=
  let ⟨_, steady, names⟩ := spoken.steady; ⟨spoken.indices _ (kin_among s) i i.isLt, _, steady, names.indices _ (kin_among s) i i.isLt⟩
theorem known_field (case : pattern.Case) (field : Fin (pattern.shape case).fields) : pattern.Known M field 0 ((pattern.shape case).field field) :=
  let ⟨_, steady, names⟩ := spoken.steady; ⟨spoken.fields _ (kin_among case.1) _ (shape_among case) field field.isLt, _, steady, names.fields _ (kin_among case.1) _ (shape_among case) field field.isLt⟩
theorem known_arm (case : pattern.Case) (own : Fin (pattern.shape case).holds) (place : Fin ((pattern.shape case).arms own)) : pattern.Known M ((pattern.shape case).before false ((pattern.shape case).own_at own)) place ((pattern.shape case).arm own place) :=
  let ⟨_, steady, names⟩ := spoken.steady; ⟨spoken.arms _ (kin_among case.1) _ (shape_among case) own own.isLt place place.isLt, _, steady, names.arms _ (kin_among case.1) _ (shape_among case) own own.isLt place place.isLt⟩
theorem known_aim (case : pattern.Case) (own : Fin (pattern.shape case).holds) (i : Fin (pattern.kin (pattern.of case own)).indices) : pattern.Known M ((pattern.shape case).before false ((pattern.shape case).own_at own)) ((pattern.shape case).arms own) ((pattern.shape case).aim own i) :=
  have low : i.val < (pattern.kin ((pattern.shape case).kin own)).indices := by rw [← of_is spoken.toSays]; exact i.isLt
  let ⟨_, steady, names⟩ := spoken.steady; ⟨spoken.aims _ (kin_among case.1) _ (shape_among case) own own.isLt i low, _, steady, names.aims _ (kin_among case.1) _ (shape_among case) own own.isLt i low⟩
theorem known_target (case : pattern.Case) (i : Fin (pattern.kin case.1).indices) : pattern.Known M (pattern.shape case).fields 0 ((pattern.shape case).target i) :=
  let ⟨_, steady, names⟩ := spoken.steady; ⟨spoken.targets _ (kin_among case.1) _ (shape_among case) i i.isLt, _, steady, names.targets _ (kin_among case.1) _ (shape_among case) i i.isLt⟩
end Spoken
/-- What is said so is read at any levels as it is at its own. -/
theorem told_at {count more : Nat} {t : Term} (known : pattern.Known M count more t) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) {free : Int → Expr ζ ℓ (0 + pattern.params + count + more)} :
    (pattern.told_in M count more t){by_place pattern.names.length levels} = t.meant M (by_name pattern.names levels) free (Links.deeper (Links.deeper (inside ζ ℓ pattern.params) count) more) := by
  obtain ⟨⟨_, bare, _⟩, _, steady, names⟩ := known
  refine (Term.meant_instL steady names).trans ?_
  refine (congrArg (fun given_ => Term.meant M given_ _ _ _) (funext fun _ => own_level_is long)).trans ?_
  exact Term.meant_congr (by simp [bare]) fun index _ => (congrFun (deeper_instL (levels := by_place pattern.names.length levels)) index).trans (congrArg (fun bound => Links.deeper bound more index) (deeper_instL.trans (congrArg (fun bound => Links.deeper bound count) deeper_instL)))
/-- And given its parameters, these others and so many values more, which stand last, it is what it says, with these in the places of its binders. -/
theorem told_given {count more k : Nat} {t : Term} (known : pattern.Known M count more t) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) {ps : Subst ζ ℓ (0 + pattern.params) n} {xs : Subst ζ ℓ k n} {low : count ≤ k} {given_ : String → Metalean.Level ℓ} (named : ∀ name ∈ pattern.names, given_ name = by_name pattern.names levels name) {free : Int → Expr ζ ℓ (n + more)} {bound : Nat → Expr ζ ℓ n}
    (early : ∀ one : Fin count, bound (count - 1 - one) = xs (one.castLE low)) (late : ∀ p : Fin pattern.params, bound (count + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) :
    t.meant M given_ free (Links.deeper bound more) = ((pattern.told_in M count more t){by_place pattern.names.length levels}).subst ((Branching.given ps xs low).liftN more) := by
  obtain ⟨loose, bare, owns⟩ := known.within
  refine Eq.symm (((congrArg (Expr.subst _) (told_at known long (free := fun _ => .prop))).trans Term.meant_subst).trans ?_)
  refine (Term.meant_levels fun name is => (named name (owns name is)).symm).trans (Term.meant_congr (by simp [bare]) fun index below => ?_)
  have reach : index < count + pattern.params + more := Nat.lt_of_lt_of_le below loose
  by_cases last : index < more
  · obtain ⟨one, rfl⟩ : ∃ one : Fin more, index = more - 1 - one := ⟨⟨more - 1 - index, by omega⟩, by simp only; omega⟩
    rw [Links.deeper_at, Links.deeper_at]; exact Subst.liftN_var _ one
  obtain ⟨index, rfl⟩ : ∃ rest, index = more + rest := ⟨index - more, by omega⟩
  rw [Links.deeper_past, Links.deeper_past, Branching.away]
  refine congrArg (Expr.wkN · more) ?_
  change (Links.deeper (inside ζ ℓ pattern.params) count index).subst (Fin.append ps fun before : Fin count => xs (before.castLE low)) = _
  by_cases inner : index < count
  · obtain ⟨one, rfl⟩ : ∃ one : Fin count, index = count - 1 - one := ⟨⟨count - 1 - index, by omega⟩, by simp only; omega⟩
    exact (congrArg (Expr.subst _) (Links.deeper_at one)).trans ((Fin.append_right _ _ one).trans (early one).symm)
  · obtain ⟨p, rfl⟩ : ∃ p : Fin pattern.params, index = count + (pattern.params - 1 - p) := ⟨⟨pattern.params - 1 - (index - count), by omega⟩, by simp only; omega⟩
    refine (congrArg (Expr.subst _) (Links.deeper_past.trans ((congrArg (Expr.wkN · count) (Links.deeper_at p)).trans (Expr.var_wkN _ _)))).trans ?_
    exact (Fin.append_left _ _ (Fin.natAdd 0 p)).trans (late p).symm
/-- Binders found elsewhere, and so many more that stand where they are. -/
theorem deeper_moved {n inner : Nat} {bound : Nat → Expr ζ ℓ n} {new : Nat → Nat} : (fun index => Links.deeper bound inner (if index < inner then index else new (index - inner) + inner)) = Links.deeper (fun index => bound (new index)) inner := funext fun index => by
  by_cases last : index < inner
  · obtain ⟨one, rfl⟩ : ∃ one : Fin inner, index = inner - 1 - one := ⟨⟨inner - 1 - index, by omega⟩, by simp only; omega⟩
    rw [ite_eq_left last, Links.deeper_at, Links.deeper_at]
  · obtain ⟨index, rfl⟩ : ∃ rest, index = inner + rest := ⟨index - inner, by omega⟩
    rw [ite_eq_right last, Nat.add_sub_cancel_left, Nat.add_comm (new index), Links.deeper_past, Links.deeper_past]
/-- So it is where it is seen from past what a case holds, and so many values more. -/
theorem seen_read {shape : Shape} {inner place depth gap count : Nat} {t : Term} (known : pattern.Known M count inner t) (here : shape.before false place = count) (low : count ≤ shape.fields) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) {ps : Subst ζ ℓ (0 + pattern.params) n} {xs : Subst ζ ℓ shape.fields n} {given_ : String → Metalean.Level ℓ} (named : ∀ name ∈ pattern.names, given_ name = by_name pattern.names levels name) {free : Int → Expr ζ ℓ (n + inner)} {bound : Nat → Expr ζ ℓ n}
    (early : ∀ one : Fin shape.fields, (shape.places false)[one] < place → bound (depth - 1 - (shape.places false)[one]) = xs one) (late : ∀ p : Fin pattern.params, bound (depth + gap + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) :
    (shape.seen_in inner place depth gap t).meant M given_ free (Links.deeper bound inner) = ((pattern.told_in M count inner t){by_place pattern.names.length levels}).subst ((Branching.given ps xs low).liftN inner) := by
  subst here
  rw [Shape.seen_in, Term.renumbered_meant]
  refine (congrArg (Term.meant M given_ t free) (deeper_moved (new := fun index => if index < shape.before false place then depth - 1 - (shape.places false).getD (shape.before false place - 1 - index) 0 else index - shape.before false place + (depth + gap)))).trans ?_
  refine told_given known long named (fun one => ?_) fun p => ?_
  · have low := Nat.lt_of_lt_of_le one.isLt low
    have less := one.isLt
    rw [ite_eq_left (by omega), show shape.before false place - 1 - (shape.before false place - 1 - one.val) = one by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem low]
    exact early ⟨one, low⟩ (Shape.before_one ⟨one, low⟩ less)
  · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.add_comm]
    exact late p
/-! ### Terms read place by place -/

/-- These terms are read as those expressions, as many. -/
def _root_.Language.Kernel.Termwise (M : Meanings ζ) (given_ : String → Metalean.Level ℓ) (free : Int → Expr ζ ℓ n) (bound : Nat → Expr ζ ℓ n) {count : Nat} (terms : List Term) (xs : Subst ζ ℓ count n) : Prop :=
  terms.length = count ∧ ∀ place : Fin count, (terms.map (·.meant M given_ free bound))[place.val]? = some (xs place)
section
variable {count more : Nat} {terms others : List Term} {xs : Subst ζ ℓ count n} {ys : Subst ζ ℓ more n} {given_ : String → Metalean.Level ℓ} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n}
theorem _root_.Language.Kernel.Termwise.append (one : Termwise M given_ free bound terms xs) (other : Termwise M given_ free bound others ys) : Termwise M given_ free bound (terms ++ others) (Fin.append xs ys) := by
  refine ⟨by rw [List.length_append, one.1, other.1], fun place => ?_⟩
  rw [List.map_append]
  induction place using Fin.addCases with
  | left place => rw [Fin.append_left, ← one.2 place]; exact List.getElem?_append_left (by rw [List.length_map, one.1]; exact place.isLt)
  | right place => rw [Fin.append_right, ← other.2 place]; exact (List.getElem?_append_right (by rw [List.length_map, one.1]; exact Nat.le_add_right _ _)).trans (by rw [List.length_map, one.1]; exact congrArg (_[·]?) (Nat.add_sub_cancel_left _ _))
theorem _root_.Language.Kernel.Termwise.applied (reads : Termwise M given_ free bound terms xs) {f : Term} : (f.applied terms).meant M given_ free bound = (f.meant M given_ free bound).apps xs := by
  rw [Links.applied_meant]; exact appList_fits (by rw [List.length_map, reads.1]) reads.2
theorem _root_.Language.Kernel.Termwise.range {g : Nat → Term} (each : ∀ place : Fin count, (g place).meant M given_ free bound = xs place) : Termwise M given_ free bound ((List.range count).map g) xs :=
  ⟨by simp, fun place => by rw [List.getElem?_map, List.getElem?_map, List.getElem?_range place.isLt]; exact congrArg some (each place)⟩
theorem _root_.Language.Kernel.Termwise.binders {depth : Nat} (each : ∀ place : Fin count, bound (depth + (count - 1 - place)) = xs place) : Termwise M given_ free bound (Kernel.binders count depth) xs := .range each
theorem _root_.Language.Kernel.Termwise.counted {depth total : Nat} (is : total = count) (each : ∀ place : Fin count, bound (depth + (total - 1 - place)) = xs place) : Termwise M given_ free bound (Kernel.binders total depth) xs := by subst is; exact .binders each
/-- The parameters among the binders. -/
theorem params_reads {ps : Subst ζ ℓ (0 + pattern.params) n} {depth : Nat} (are : ∀ p : Fin pattern.params, bound (depth + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) : Termwise M given_ free bound (Kernel.binders pattern.params depth) ps :=
  Termwise.counted (Nat.zero_add _).symm fun place => by obtain ⟨p, rfl⟩ := none_before place; rw [← are]; exact congrArg (fun at_ => bound (depth + (pattern.params - 1 - at_))) (Nat.zero_add _)
end
/-! ### Its words -/

variable {η : Head ζ (.inductive pattern.template.sig)}
/-- The levels of the type as its recursor is given them, and the level it is taken apart into. -/
def inner_levels (pattern : Pattern) (levels : List (Metalean.Level ℓ)) : List (Metalean.Level ℓ) := pattern.names.map (by_name pattern.levels levels)
def inner_into (pattern : Pattern) (levels : List (Metalean.Level ℓ)) : Metalean.Level ℓ := pattern.into.meant (by_name pattern.levels levels)
/-- Its constants are read as MetaLean's type, cases and recursor, and as nothing where they are not given as many levels as they have. A field is taken of a value where the type has one case and no more than its fields. -/
structure Read (pattern : Pattern) (M : Meanings ζ) (η : Head ζ (.inductive pattern.template.sig)) : Prop where
  type : ∀ (s : Fin pattern.kinds.length) {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant (pattern.kin s).type levels = if levels.length = pattern.names.length then Branching.type_word (pattern.text M) η (by_place _ levels) s else untyped
  case_ : ∀ (case : pattern.Case) {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant (pattern.shape case).id levels = if levels.length = pattern.names.length then Branching.case_word (pattern.text M) η (by_place _ levels) case else untyped
  recursor : ∀ (s : Fin pattern.kinds.length) {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant (pattern.kin s).recursor levels = if levels.length = pattern.levels.length then Branching.recursor (pattern.text M) η (by_place _ (pattern.inner_levels levels)) (pattern.inner_into levels) s else untyped
/-- What is taken of a value of a type of one case without indices is read as MetaLean's where these types hold nothing above them, and each other as nothing. -/
structure Fielded (pattern : Pattern) (M : Meanings ζ) : Prop where
  type : pattern.above = false → ∀ s : Fin pattern.kinds.length, (pattern.kin s).indices = 0 → ∀ shape, (pattern.kin s).cases = [shape] → ∀ place, place < shape.size → ∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection (pattern.kin s).type (place + 1) e = .proj place e
  hidden : pattern.above = true → ∀ (s : Fin pattern.kinds.length) field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection (pattern.kin s).type field e = untyped
  part : ∀ id ∈ pattern.ids, ∀ field, (∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped) ∨ ∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = .proj (field - 1).toNat e
/-- The levels a constant of its own is read at. -/
def own_levels (pattern : Pattern) (given_ : String → Metalean.Level ℓ) : List (Metalean.Level ℓ) := (pattern.names.map Level.parameter).map (·.meant given_)
theorem own_levels_long {given_ : String → Metalean.Level ℓ} : (pattern.own_levels given_).length = pattern.names.length := by simp [own_levels]
theorem at_type_read (read : pattern.Read M η) (s : Fin pattern.kinds.length) {ps : Subst ζ ℓ (0 + pattern.params) n} {is : Subst ζ ℓ (pattern.kin s).indices n} {depth : Nat} {indices : List Term} (are : ∀ p : Fin pattern.params, bound (depth + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) (spots : Termwise M given_ free bound indices is) :
    (pattern.at_type s depth indices).meant M given_ free bound = Branching.called (pattern.text M) η (by_place _ (pattern.own_levels given_)) ps s is := by
  rw [at_type, ((params_reads are).append spots).applied, word, Term.meant, read.type, ite_eq_left (by simp)]; rfl
theorem at_case_read (read : pattern.Read M η) (case : pattern.Case) {ps : Subst ζ ℓ (0 + pattern.params) n} {held : Fin (pattern.shape case).size → Expr ζ ℓ n} {depth depth' : Nat} (are : ∀ p : Fin pattern.params, bound (depth + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p))
    (held_ : ∀ place : Fin (pattern.shape case).size, bound (depth' + ((pattern.shape case).size - 1 - place)) = held place) :
    (pattern.at_case (pattern.shape case) depth depth').meant M given_ free bound = Branching.cased (pattern.text M) η (by_place _ (pattern.own_levels given_)) ps case held := by
  rw [at_case, ((params_reads are).append (.binders held_)).applied, word, Term.meant, read.case_, ite_eq_left (by simp)]; rfl
/-- What a value of the block's types is a function of, the indices it lies at, and those of a case, are read as MetaLean's. -/
theorem arms_read (spoken : pattern.Spoken M) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) (case : pattern.Case) (own : Fin (pattern.shape case).holds) {depth gap : Nat} {ps : Subst ζ ℓ (0 + pattern.params) n} {xs : Subst ζ ℓ (pattern.shape case).fields n} (named : ∀ name ∈ pattern.names, given_ name = by_name pattern.names levels name)
    (early : ∀ one : Fin (pattern.shape case).fields, ((pattern.shape case).places false)[one] < (pattern.shape case).own_at own → bound (depth - 1 - ((pattern.shape case).places false)[one]) = xs one) (late : ∀ p : Fin pattern.params, bound (depth + gap + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) :
    tele M given_ free bound ((pattern.shape case).arms_seen own depth gap) ((pattern.shape case).arms own) = (pattern.text M).arms (by_place pattern.template.levels levels) ps (case := case) xs own := by
  rw [Branching.arms_are]; exact congrArg Ctx.ofEntries (funext fun place => seen_read (spoken.known_arm case own place) rfl Shape.before_low long named early late)
theorem aims_read (spoken : pattern.Spoken M) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) (case : pattern.Case) (own : Fin (pattern.shape case).holds) {depth gap : Nat} {ps : Subst ζ ℓ (0 + pattern.params) n} {xs : Subst ζ ℓ (pattern.shape case).fields n} (named : ∀ name ∈ pattern.names, given_ name = by_name pattern.names levels name)
    (early : ∀ one : Fin (pattern.shape case).fields, ((pattern.shape case).places false)[one] < (pattern.shape case).own_at own → bound (depth - 1 - ((pattern.shape case).places false)[one]) = xs one) (late : ∀ p : Fin pattern.params, bound (depth + gap + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) {free : Int → Expr ζ ℓ (n + (pattern.shape case).arms own)} :
    Termwise M given_ free (Links.deeper bound ((pattern.shape case).arms own)) (pattern.aims (pattern.shape case) own depth gap) ((pattern.text M).aims (by_place pattern.template.levels levels) ps (case := case) xs own) := by
  rw [aims, ← of_is spoken.toSays]; exact .range fun i => seen_read (spoken.known_aim case own i) rfl Shape.before_low long named early late
/-- A value given all it is a function of, where these stand last. -/
theorem reached_read {arms at_ : Nat} {f : Expr ζ ℓ n} (is : bound at_ = f) {free : Int → Expr ζ ℓ (n + arms)} : ((Term.bound (at_ + arms)).applied (Kernel.binders arms 0)).meant M given_ free (Links.deeper bound arms) = reached f arms := by
  refine (Termwise.binders fun place => (congrArg (Links.deeper bound arms) (Nat.zero_add _)).trans (Links.deeper_at place)).applied.trans (congrArg (Expr.apps · _) ?_)
  exact (congrArg (Links.deeper bound arms) (Nat.add_comm _ _)).trans (Links.deeper_past.trans (congrArg (Expr.wkN · arms) is))
/-- The type of a value of the block's types is read as MetaLean's. -/
theorem branch_read (spoken : pattern.Spoken M) (read : pattern.Read M η) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) (own_ : pattern.own_levels given_ = levels) (case : pattern.Case) (own : Fin (pattern.shape case).holds) {depth gap : Nat} {ps : Subst ζ ℓ (0 + pattern.params) n} {xs : Subst ζ ℓ (pattern.shape case).fields n} (named : ∀ name ∈ pattern.names, given_ name = by_name pattern.names levels name)
    (early : ∀ one : Fin (pattern.shape case).fields, ((pattern.shape case).places false)[one] < (pattern.shape case).own_at own → bound (depth - 1 - ((pattern.shape case).places false)[one]) = xs one) (late : ∀ p : Fin pattern.params, bound (depth + gap + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) :
    (pattern.held (pattern.shape case) own depth gap).meant M given_ free bound = (pattern.text M).branch (Branching.calls (pattern.text M) η (by_place pattern.template.levels levels)) (by_place pattern.template.levels levels) ps (case := case) xs own := by
  rw [held, gathered_read, Branching.Text.branch, arms_read (levels := levels) spoken long case own named early late, ← of_is spoken.toSays]
  refine congrArg (Ctx.pi · _) ((at_type_read read _ (fun p => ?_) (aims_read (levels := levels) (xs := xs) spoken long case own named early late)).trans (by rw [own_]; rfl))
  rw [show depth + gap + (pattern.shape case).arms own + (pattern.params - 1 - p) = (pattern.shape case).arms own + (depth + gap + (pattern.params - 1 - p)) by omega, Links.deeper_past, late]
theorem targets_read (spoken : pattern.Spoken M) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) (case : pattern.Case) {depth gap : Nat} {ps : Subst ζ ℓ (0 + pattern.params) n} {xs : Subst ζ ℓ (pattern.shape case).fields n} (named : ∀ name ∈ pattern.names, given_ name = by_name pattern.names levels name)
    (early : ∀ one : Fin (pattern.shape case).fields, bound (depth - 1 - ((pattern.shape case).places false)[one]) = xs one) (late : ∀ p : Fin pattern.params, bound (depth + gap + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) :
    Termwise M given_ free bound (targets (pattern.kin case.1).indices (pattern.shape case) depth gap) ((pattern.text M).targets (by_place pattern.template.levels levels) ps case xs) := .range fun i => seen_read (inner := 0) (spoken.known_target case i) Shape.before_end (Nat.le_refl _) long named (fun one _ => early one) late
theorem lies_field {shape : Shape} {gap : Nat} (field : Fin shape.fields) : pattern.lies shape gap (shape.places false)[field] = shape.seen (shape.places false)[field] (shape.places false)[field] gap (shape.field field) :=
  (ite_eq_right (Shape.not_own field)).trans (by rw [Shape.before_at])
theorem lies_own {shape : Shape} {gap : Nat} (own : Fin shape.holds) : pattern.lies shape gap (shape.places true)[own] = pattern.held shape own (shape.places true)[own] gap :=
  (ite_eq_left (Shape.places_are.mp (List.getElem_mem own.isLt))).trans (by rw [Shape.before_at])
/-- What stands at a place of a case has the type MetaLean's has there, with so many binders more between what the case holds and the parameters. -/
theorem lies_read (spoken : pattern.Spoken M) (read : pattern.Read M η) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) (own : pattern.own_levels given_ = levels) (case : pattern.Case) {ps : Subst ζ ℓ (0 + pattern.params) n} {xs : Subst ζ ℓ (pattern.shape case).fields n} {gap : Nat} (named : ∀ name ∈ pattern.names, given_ name = by_name pattern.names levels name)
    (place : Fin (pattern.shape case).size) (early : ∀ one : Fin (pattern.shape case).fields, ((pattern.shape case).places false)[one] < place.val → bound (place - 1 - ((pattern.shape case).places false)[one]) = xs one) (late : ∀ p : Fin pattern.params, bound (place + gap + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) :
    (pattern.lies (pattern.shape case) gap place).meant M given_ free bound = (pattern.text M).lying η (by_place pattern.template.levels levels) ps (case := case) xs place := by
  revert early late
  refine Branching.places (t := pattern.template) (case := case) (motive := fun place : Fin (pattern.shape case).size => (∀ one : Fin (pattern.shape case).fields, ((pattern.shape case).places false)[one] < place.val → bound (place - 1 - ((pattern.shape case).places false)[one]) = xs one) → (∀ p : Fin pattern.params, bound (place + gap + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) →
    (pattern.lies (pattern.shape case) gap place).meant M given_ free bound = (pattern.text M).lying η (by_place pattern.template.levels levels) ps (case := case) xs place) (fun field early late => ?_) (fun one early late => ?_) place
  · rw [Branching.lying_field]
    refine (congrArg (Term.meant M given_ · _ _) (lies_field field)).trans ?_
    exact seen_read (inner := 0) (spoken.known_field case field) (Shape.before_at field) field.isLt.le long named early late
  · rw [Branching.lying_own]
    refine (congrArg (Term.meant M given_ · _ _) (lies_own one)).trans ?_
    refine branch_read spoken read long own case one named (fun field low => early field ?_) late
    rwa [Shape.own_at_is] at low
theorem place_read (spoken : pattern.Spoken M) (read : pattern.Read M η) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) (own : pattern.own_levels given_ = levels) (case : pattern.Case) {ps : Subst ζ ℓ (0 + pattern.params) n} {gap : Nat} (are : ∀ p : Fin pattern.params, bound (gap + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) (named : ∀ name ∈ pattern.names, given_ name = by_name pattern.names levels name)
    (place : Fin (pattern.shape case).size) {free : Int → Expr ζ ℓ (n + place)} : (pattern.lies (pattern.shape case) gap place).meant M given_ free (Links.deeper bound place) = ((pattern.text M).entry η (by_place pattern.template.levels levels) case place).subst (ps.liftN place) := by
  rw [Branching.Text.entry, Branching.lying_subst, Branching.seen_lifted, show Subst.comp (fun p : Fin (0 + pattern.params) => (.var (p.castAdd place) : Expr ζ ℓ _)) (ps.liftN place) = fun p => (ps p).wkN place from funext fun p => Subst.liftN_castAdd ..]
  exact lies_read spoken read long own case named place (fun one low => (Links.deeper_at ⟨_, low⟩).trans (Branching.seen_low (t := pattern.template) (case := case) (before := one) low).symm) fun p => by rw [Nat.add_assoc, Links.deeper_past, are]
/-- All a case holds, seen from past so many binders more. -/
theorem held_read (spoken : pattern.Spoken M) (read : pattern.Read M η) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) (own : pattern.own_levels given_ = levels) (case : pattern.Case) {ps : Subst ζ ℓ (0 + pattern.params) n} {gap : Nat} (are : ∀ p : Fin pattern.params, bound (gap + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) (named : ∀ name ∈ pattern.names, given_ name = by_name pattern.names levels name) :
    tele M given_ free bound (pattern.lies (pattern.shape case) gap) (pattern.shape case).size = (pattern.text M).held_at η (by_place pattern.template.levels levels) case ps := by
  rw [Branching.Text.held_at, Branching.Text.entries, Ctx.ofEntries_substN]
  exact congrArg Ctx.ofEntries (funext fun place => place_read spoken read long own case are named place)
theorem own_levels_is {levels : List (Metalean.Level ℓ)} (distinct : pattern.names.Nodup) (long : levels.length = pattern.names.length) : pattern.own_levels (by_name pattern.names levels) = levels := names_read distinct long
theorem inside_is (p : Fin pattern.params) : inside ζ ℓ pattern.params (0 + (pattern.params - 1 - p)) = .var (Fin.natAdd 0 p) := (congrArg (inside ζ ℓ pattern.params) (Nat.zero_add _)).trans (Links.deeper_at p)
theorem lifted_given {count : Nat} {ps : Subst ζ ℓ (0 + pattern.params) n} : ps.liftN count = Branching.given (fun p => (ps p).wkN count) (fun one : Fin count => .var (one.natAdd n)) (Nat.le_refl _) := funext fun v => by
  induction v using Fin.addCases with
  | left p => exact (Subst.liftN_castAdd ..).trans (Fin.append_left (fun p => (ps p).wkN count) _ p).symm
  | right one => exact (Subst.liftN_var ..).trans (Fin.append_right _ (fun one : Fin count => (.var (one.natAdd n) : Expr ζ ℓ _)) one).symm
/-- The indices of a type, seen from past so many binders more than the parameters. -/
theorem spots_read (spoken : pattern.Spoken M) (s : Fin pattern.kinds.length) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) {ps : Subst ζ ℓ (0 + pattern.params) n} {gap : Nat} (are : ∀ p : Fin pattern.params, bound (gap + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) (named : ∀ name ∈ pattern.names, given_ name = by_name pattern.names levels name) :
    tele M given_ free bound (fun i => ((pattern.kin s).index i).raised gap i) (pattern.kin s).indices = (pattern.text M).spots (by_place pattern.template.levels levels) ps s := by
  refine Eq.symm ((congrArg (Ctx.substN ps _) (Ctx.ofEntries_instL ..)).trans ((Ctx.ofEntries_substN ..).trans (congrArg Ctx.ofEntries (funext fun i => ?_))))
  rw [lifted_given, Term.raised_meant]
  refine (told_given (more := 0) (spoken.known_index s i) long named (fun one => ?_) fun p => ?_).symm
  · rw [ite_eq_left (by have := one.isLt; omega)]; exact Links.deeper_at one
  · rw [ite_eq_right (by omega), show i.val + (pattern.params - 1 - p) + gap = i + (gap + (pattern.params - 1 - p)) by omega, Links.deeper_past, are]
theorem spots_here (spoken : pattern.Spoken M) (s : Fin pattern.kinds.length) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) {ps : Subst ζ ℓ (0 + pattern.params) n} (are : ∀ p : Fin pattern.params, bound (0 + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) (named : ∀ name ∈ pattern.names, given_ name = by_name pattern.names levels name) :
    tele M given_ free bound (pattern.kin s).index (pattern.kin s).indices = (pattern.text M).spots (by_place pattern.template.levels levels) ps s :=
  (congrArg (tele M given_ free bound · _) (funext fun _ => (Term.renumbered_still fun _ => rfl).symm)).trans (spots_read (gap := 0) spoken s long are named)
/-- A type at parameters further out, and at the indices just before. -/
theorem at_spots_read (read : pattern.Read M η) (s : Fin pattern.kinds.length) {levels : List (Metalean.Level ℓ)} (own : pattern.own_levels given_ = levels) {ps : Subst ζ ℓ (0 + pattern.params) n} {gap : Nat} (are : ∀ p : Fin pattern.params, bound (gap + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) {free : Int → Expr ζ ℓ _} :
    (pattern.at_type s ((pattern.kin s).indices + gap) (binders (pattern.kin s).indices 0)).meant M given_ free (Links.deeper bound (pattern.kin s).indices) = Branching.called (pattern.text M) η (by_place pattern.template.levels levels) (fun p => (ps p).wkN (pattern.kin s).indices) s fun i => .var (i.natAdd n) := by
  subst own
  exact at_type_read read s (fun p => by rw [Nat.add_assoc, Links.deeper_past, are]) (.binders fun i => by rw [Nat.zero_add]; exact Links.deeper_at i)
/-- What is to be shown of a value of a type at its indices, seen from past what is to be shown of those before it. -/
theorem motive_read (spoken : pattern.Spoken M) (read : pattern.Read M η) (s : Fin pattern.kinds.length) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) (own : pattern.own_levels given_ = levels) {ps : Subst ζ ℓ (0 + pattern.params) n} (are : ∀ p : Fin pattern.params, bound (s + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) (named : ∀ name ∈ pattern.names, given_ name = by_name pattern.names levels name) :
    (pattern.motive s).meant M given_ free bound = (pattern.text M).claims (by_place pattern.template.levels levels) ps (pattern.into.meant given_) s (Branching.called (pattern.text M) η (by_place pattern.template.levels levels)) := by
  rw [motive, gathered_read, spots_read spoken s long are named]
  exact congrArg (Ctx.pi · _) (congrArg (Expr.forallE · _) (at_spots_read read s own are))
theorem all_read (s : Fin pattern.kinds.length) {levels : List (Metalean.Level ℓ)} : ((pattern.text M).all s){by_place pattern.template.levels levels} = (pattern.text M).params{by_place pattern.template.levels levels} ++ (pattern.text M).spots (by_place pattern.template.levels levels) .var s := by
  rw [Branching.Text.all, Ctx.instL_append, Branching.Text.spots]; exact congrArg (_ ++ ·) (Ctx.substN_id _).symm
theorem header_read (spoken : pattern.Spoken M) (s : Fin pattern.kinds.length) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) : (pattern.header (pattern.kin s)).means M (by_name pattern.names levels) (fun _ => (.prop : Expr ζ ℓ 0)) = (((pattern.text M).all s){by_place pattern.template.levels levels}).pi (.sort pattern.template.level{by_place pattern.template.levels levels}) := by
  rw [all_read, params_at (M := M) spoken long, Term.means, header, gathered_read, gathered_read]
  refine (congrArg (fun Δ => Ctx.pi (Ctx.pi _ Δ) _) (spots_here (ps := .var) (bound := inside ζ ℓ pattern.params) spoken s long inside_is fun _ _ => rfl)).trans ?_
  refine Eq.trans ?_ (Tele.foldr_append Expr.forallE _ _ _).symm
  refine congrArg (fun l => Ctx.pi (Ctx.pi (.sort l) _) _) ?_
  refine Eq.symm ((Level.meant_given (level := pattern.level) (given_ := own_level pattern.names) (levels := by_place pattern.names.length levels)).trans ?_)
  exact congrArg (Level.meant · pattern.level) (funext fun _ => own_level_is long)
theorem case_type_read (spoken : pattern.Spoken M) (read : pattern.Read M η) (distinct : pattern.names.Nodup) (case : pattern.Case) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) :
    (pattern.case_type case.1 (pattern.shape case)).means M (by_name pattern.names levels) (fun _ => (.prop : Expr ζ ℓ 0)) = Branching.case_type (pattern.text M) η (by_place pattern.template.levels levels) case := by
  have own := own_levels_is distinct long
  have late : ∀ p : Fin pattern.params, Links.deeper (inside ζ ℓ pattern.params) (pattern.shape case).size ((pattern.shape case).size + 0 + (pattern.params - 1 - p)) = .var ((Fin.natAdd 0 p).castAdd _) := fun p =>
    (congrArg (Links.deeper _ _) (Nat.add_assoc _ _ _)).trans (Links.deeper_past.trans ((congrArg (Expr.wkN · _) (inside_is p)).trans (Expr.var_wkN _ _)))
  rw [Term.means, case_type, gathered_read, gathered_read, Branching.case_type, Branching.Text.whole]
  refine Eq.trans ?_ (Tele.foldr_append Expr.forallE _ _ _).symm
  rw [params_at (M := M) spoken long]
  refine congrArg (fun body => Ctx.pi body _) (congrArg₂ Ctx.pi ?_ (held_read (gap := 0) (ps := .var) spoken read long own case inside_is fun _ _ => rfl))
  exact (at_type_read read case.1 late (targets_read spoken long case (fun _ _ => rfl) (fun one => Links.deeper_at ⟨_, Shape.places_low one⟩) late)).trans (congrArg (fun levels => Branching.called (pattern.text M) η (by_place _ levels) _ _ _) own)
/-- The level parameters of its recursor hold those of the type. -/
theorem names_levels {name : String} (is : name ∈ pattern.names) : name ∈ pattern.levels := by unfold Pattern.levels; split <;> simp [is]
theorem inner_named {levels : List (Metalean.Level ℓ)} : ∀ name ∈ pattern.names, by_name pattern.levels levels name = by_name pattern.names (pattern.inner_levels levels) name := fun name is => by
  have low := List.idxOf_lt_length_of_mem is
  rw [by_name.eq_1 pattern.names, inner_levels, List.getElem?_map, List.getElem?_eq_getElem low]; simp
theorem own_levels_inner {levels : List (Metalean.Level ℓ)} : pattern.own_levels (by_name pattern.levels levels) = pattern.inner_levels levels := by simp [own_levels, inner_levels, Level.meant]
theorem inner_long {levels : List (Metalean.Level ℓ)} : (pattern.inner_levels levels).length = pattern.names.length := by simp [inner_levels]
theorem params_read (spoken : pattern.Spoken M) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) (named : ∀ name ∈ pattern.names, given_ name = by_name pattern.names levels name) {free : Int → Expr ζ ℓ 0} : tele M given_ free (fun _ => .prop) pattern.param pattern.params = (pattern.text M).params{by_place pattern.template.levels levels} := by
  rw [params_at (M := M) spoken long]
  refine congrArg Ctx.ofEntries (funext fun place => ?_)
  obtain ⟨_, bare, owns⟩ := spoken.params place place.isLt
  exact (Term.meant_levels fun name is => named name (owns name is)).trans (Term.meant_congr (by simp [bare]) fun _ _ => rfl)
/-- What stands before the first case: the parameters and what is to be shown of each type. -/
def outer (ζ : Sigs) (ℓ : Nat) (pattern : Pattern) : Nat → Expr ζ ℓ (0 + pattern.params + pattern.kinds.length) := Links.deeper (inside ζ ℓ pattern.params) pattern.kinds.length
theorem outer_is (p : Fin pattern.params) : outer ζ ℓ pattern (pattern.kinds.length + (pattern.params - 1 - p)) = .var ((Fin.natAdd 0 p).castAdd _) :=
  Links.deeper_past.trans ((congrArg (Expr.wkN · _) ((congrArg (inside ζ ℓ pattern.params) (Nat.zero_add _).symm).trans (inside_is p))).trans (Expr.var_wkN _ _))
theorem outer_goal (s : Fin pattern.kinds.length) : outer ζ ℓ pattern (pattern.kinds.length - 1 - s) = .var (s.natAdd _) := Links.deeper_at s
theorem minor_read (spoken : pattern.Spoken M) (read : pattern.Read M η) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) (named : ∀ name ∈ pattern.names, given_ name = by_name pattern.names levels name) (own : pattern.own_levels given_ = levels) (case : pattern.Case) {free : Int → Expr ζ ℓ _} :
    (pattern.minor (pattern.spot case)).meant M given_ free (Links.deeper (outer ζ ℓ pattern) (pattern.spot case)) = (Branching.asked (pattern.text M) η (by_place pattern.template.levels levels) (fun p : Fin (0 + pattern.params) => .var (p.castAdd _)) (fun s => .var (s.natAdd _)) case).wkN (pattern.spot case) := by
  let shape := pattern.shape case
  let place := pattern.spot case
  let ps : Subst ζ ℓ (0 + pattern.params) (0 + pattern.params + pattern.kinds.length + place) := fun p => (Expr.var (p.castAdd _)).wkN place
  let goals : Fin pattern.kinds.length → Expr ζ ℓ (0 + pattern.params + pattern.kinds.length + place) := fun s => (Expr.var (s.natAdd (0 + pattern.params))).wkN place
  have are : ∀ p : Fin pattern.params, Links.deeper (outer ζ ℓ pattern) place (place + pattern.kinds.length + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p) := fun p =>
    (congrArg (Links.deeper (outer ζ ℓ pattern) place) (Nat.add_assoc _ _ _)).trans (Links.deeper_past.trans (congrArg (Expr.wkN · place) (outer_is p)))
  -- what each binder is, seen from past all the case holds and so many hopes
  let inner : (hopes : Nat) → Nat → Expr ζ ℓ (0 + pattern.params + pattern.kinds.length + place + shape.size + hopes) := Links.deeper (Links.deeper (Links.deeper (outer ζ ℓ pattern) place) shape.size)
  have goal_at : ∀ hopes (s : Fin pattern.kinds.length), inner hopes (shape.size + hopes + place + (pattern.kinds.length - 1 - s)) = ((goals s).wkN shape.size).wkN hopes := fun hopes s => by
    rw [show shape.size + hopes + place + (pattern.kinds.length - 1 - s) = hopes + (shape.size + (place + (pattern.kinds.length - 1 - s))) by omega]
    exact Links.deeper_past.trans (congrArg (Expr.wkN · hopes) (Links.deeper_past.trans (congrArg (Expr.wkN · shape.size) (Links.deeper_past.trans (congrArg (Expr.wkN · place) (outer_goal s))))))
  have params_at_ : ∀ hopes (p : Fin pattern.params), inner hopes (shape.size + hopes + (place + pattern.kinds.length) + (pattern.params - 1 - p)) = ((ps (Fin.natAdd 0 p)).wkN shape.size).wkN hopes := fun hopes p => by
    rw [show shape.size + hopes + (place + pattern.kinds.length) + (pattern.params - 1 - p) = hopes + (shape.size + (place + pattern.kinds.length + (pattern.params - 1 - p))) by omega]
    exact Links.deeper_past.trans (congrArg (Expr.wkN · hopes) (Links.deeper_past.trans (congrArg (Expr.wkN · shape.size) (are p))))
  have held_at_ : ∀ hopes (at_ : Fin shape.size), inner hopes (shape.size + hopes - 1 - at_) = (Expr.var (at_.natAdd (0 + pattern.params + pattern.kinds.length + place))).wkN hopes := fun hopes at_ => by
    rw [show shape.size + hopes - 1 - at_.val = hopes + (shape.size - 1 - at_) by have := at_.isLt; omega]
    exact Links.deeper_past.trans (congrArg (Expr.wkN · hopes) (Links.deeper_at at_))
  rw [Branching.asked_wkN, minor, shapes_at]
  refine gathered_read.trans ((congrArg (Ctx.pi _) (held_read spoken read long own case are named)).trans (congrArg (fun body => Ctx.pi body _) ?_))
  refine gathered_read.trans (congrArg₂ Ctx.pi ?_ (congrArg Ctx.ofEntries (funext fun one => ?_)))
  · refine Eq.trans ?_ Branching.due_wkN.symm
    refine congrArg₂ Expr.app ((targets_read spoken long case named (fun one => held_at_ shape.holds ⟨_, Shape.places_low one⟩) (params_at_ shape.holds)).applied.trans (congrArg (Expr.apps · _) (goal_at shape.holds case.1))) ?_
    refine (at_case_read read case (params_at_ shape.holds) fun at_ => ?_).trans ((congrArg (fun levels => Branching.cased (pattern.text M) η (by_place _ levels) _ case _) own).trans Branching.cased_wkN.symm)
    change inner shape.holds (shape.holds + (shape.size - 1 - at_)) = _
    rw [show shape.holds + (shape.size - 1 - at_.val) = shape.size + shape.holds - 1 - at_ by have : at_.val < shape.size := at_.isLt; omega]
    exact held_at_ shape.holds at_
  · refine Eq.trans ?_ (Branching.hoped_wkN (t := pattern.template) (text := pattern.text M) (case := case) (own := one) (k := one.val)).symm
    have goal_ := goal_at one (pattern.of case one)
    rw [of_is spoken.toSays] at goal_
    have early := fun (field : Fin shape.fields) (_ : (shape.places false)[field] < shape.own_at one) => held_at_ one ⟨_, Shape.places_low field⟩
    refine gathered_read.trans (congrArg₂ Ctx.pi (congrArg₂ Expr.app ((aims_read spoken long case one named early (params_at_ one)).applied.trans (congrArg (Expr.apps · _) ?_)) (reached_read ?_)) (arms_read spoken long case one named early (params_at_ one)))
    · change Links.deeper (inner one) (shape.arms one) (shape.size + one + shape.arms one + place + (pattern.kinds.length - 1 - shape.kin one)) = _
      rw [show shape.size + one + shape.arms one + place + (pattern.kinds.length - 1 - shape.kin one) = shape.arms one + (shape.size + one + place + (pattern.kinds.length - 1 - shape.kin one)) by omega]
      exact Links.deeper_past.trans (congrArg (Expr.wkN · _) goal_)
    · change inner one (shape.size + one - 1 - shape.own_at one) = _
      rw [Shape.own_at_is]; exact held_at_ one ⟨_, Shape.places_low one⟩
/-- A function of all they take, or the type of one, is read as such in MetaLean. -/
theorem over_read (spoken : pattern.Spoken M) (read : pattern.Read M η) {levels : List (Metalean.Level ℓ)} (function : Bool) (body : Term) : (pattern.over function body).means M (by_name pattern.levels levels) (fun _ => (.prop : Expr ζ ℓ 0)) =
    (if function then Ctx.lam else Ctx.pi) (body.meant M (by_name pattern.levels levels) (fun _ => (((.prop : Expr ζ ℓ 0).wkN pattern.params).wkN pattern.kinds.length).wkN pattern.total) (Links.deeper (outer ζ ℓ pattern) pattern.total)) (Branching.shared (pattern.text M) η (by_place pattern.template.levels (pattern.inner_levels levels)) (pattern.inner_into levels)) := by
  have params := params_read (M := M) spoken inner_long (inner_named (levels := levels)) (free := fun _ => .prop)
  have motives : tele M (by_name pattern.levels levels) (fun _ => (.prop : Expr ζ ℓ 0).wkN pattern.params) (inside ζ ℓ pattern.params) pattern.motive pattern.kinds.length = Ctx.ofTypes fun s => (pattern.text M).claims (by_place pattern.template.levels (pattern.inner_levels levels)) .var (pattern.inner_into levels) s (Branching.called (pattern.text M) η (by_place pattern.template.levels (pattern.inner_levels levels))) :=
    congrArg Ctx.ofEntries (funext fun s => (motive_read (ps := fun p => (Expr.var p).wkN s.val) spoken read s inner_long own_levels_inner (fun p => Links.deeper_past.trans (congrArg (Expr.wkN · _) ((congrArg (inside ζ ℓ pattern.params) (Nat.zero_add _).symm).trans (inside_is p)))) inner_named).trans (by
      rw [Expr.wkN_eq_subst _ s.val, Branching.claims_subst (type := fun {_} => Branching.called (pattern.text M) η (by_place pattern.template.levels (pattern.inner_levels levels))) Branching.called_subst]
      exact congrArg (fun ps => (pattern.text M).claims _ ps _ s _) (funext fun p => Expr.wkN_eq_subst _ _)))
  have minors : tele M (by_name pattern.levels levels) (fun _ => ((.prop : Expr ζ ℓ 0).wkN pattern.params).wkN pattern.kinds.length) (outer ζ ℓ pattern) pattern.minor pattern.total = Ctx.ofTypes fun at_ => Branching.asked (pattern.text M) η (by_place pattern.template.levels (pattern.inner_levels levels)) (fun p : Fin (0 + pattern.params) => .var (p.castAdd _)) (fun s => .var (s.natAdd _)) (pattern.flat.symm at_) :=
    congrArg Ctx.ofEntries (funext fun at_ => by
      obtain ⟨case, rfl⟩ := pattern.flat.surjective at_
      exact (minor_read spoken read inner_long inner_named own_levels_inner case).trans (congrArg (fun case_ => (Branching.asked (pattern.text M) η _ _ _ case_).wkN (pattern.spot case)) (pattern.flat.symm_apply_apply case).symm))
  rw [Term.means, over, gathered_read, Branching.shared, Branching.Text.goals]
  cases function with
  | true =>
    refine Eq.trans ?_ (Tele.foldr_append Expr.lam _ _ _).symm
    refine Eq.trans ?_ (Tele.foldr_append Expr.lam _ _ _).symm
    refine (congrArg (Ctx.lam _) params).trans (congrArg (fun body => Ctx.lam body _) ?_)
    exact gathered_read.trans (congrArg₂ Ctx.lam (gathered_read.trans (congrArg (Ctx.lam _) minors)) motives)
  | false =>
    refine Eq.trans ?_ (Tele.foldr_append Expr.forallE _ _ _).symm
    refine Eq.trans ?_ (Tele.foldr_append Expr.forallE _ _ _).symm
    refine (congrArg (Ctx.pi _) params).trans (congrArg (fun body => Ctx.pi body _) ?_)
    exact gathered_read.trans (congrArg₂ Ctx.pi (gathered_read.trans (congrArg (Ctx.pi _) minors)) motives)
/-- The parameters, seen from within all the shared. -/
theorem shared_params (p : Fin pattern.params) : Links.deeper (outer ζ ℓ pattern) pattern.total (pattern.gap + (pattern.params - 1 - p)) = .var (((Fin.natAdd 0 p).castAdd _).castAdd _) :=
  (congrArg (Links.deeper (outer ζ ℓ pattern) _) (Nat.add_assoc _ _ _)).trans (Links.deeper_past.trans ((congrArg (Expr.wkN · _) (outer_is p)).trans (Expr.var_wkN _ _)))
theorem shared_goal (s : Fin pattern.kinds.length) : Links.deeper (outer ζ ℓ pattern) pattern.total (pattern.total + (pattern.kinds.length - 1 - s)) = .var ((s.natAdd _).castAdd _) :=
  Links.deeper_past.trans ((congrArg (Expr.wkN · _) (outer_goal s)).trans (Expr.var_wkN _ _))
theorem recursor_type_read (spoken : pattern.Spoken M) (read : pattern.Read M η) (s : Fin pattern.kinds.length) {levels : List (Metalean.Level ℓ)} : (pattern.recursor_type s).means M (by_name pattern.levels levels) (fun _ => (.prop : Expr ζ ℓ 0)) = Branching.recursor_type (pattern.text M) η (by_place pattern.template.levels (pattern.inner_levels levels)) (pattern.inner_into levels) s := by
  refine (over_read spoken read false _).trans (Eq.trans ?_ (Tele.foldr_append Expr.forallE _ _ _).symm)
  refine congrArg (fun body => Ctx.pi body _) ?_
  rw [gathered_read, spots_read (levels := pattern.inner_levels levels) (ps := Branching.Shares.leads (t := pattern.template) .var) spoken s inner_long shared_params inner_named]
  refine congrArg (fun body => Ctx.pi body _) (congrArg₂ Expr.forallE (at_spots_read read s own_levels_inner shared_params) (congrArg (Expr.app · _) ?_))
  refine (Termwise.applied (xs := fun i : Fin (pattern.kin s).indices => (Expr.var (i.natAdd _)).wk) (.binders fun i => ?_)).trans (congrArg₂ Expr.apps ?_ (funext fun i => Chain.var_wk))
  · exact (congrArg (inward _) (Nat.add_comm _ _)).trans (congrArg Expr.wk (Links.deeper_at i))
  · exact congrArg Expr.wk (Links.deeper_past.trans (congrArg (Expr.wkN · _) (shared_goal s)))
/-- Each of the shared, seen from within them all. -/
theorem shares_is (v : Fin (0 + pattern.params + pattern.kinds.length + pattern.total)) : Links.deeper (outer ζ ℓ pattern) pattern.total (pattern.shared - 1 - v) = .var v := by
  induction v using Fin.addCases with
  | right case => exact (congrArg (Links.deeper (outer ζ ℓ pattern) _) (by simp only [shared, Fin.val_natAdd]; omega)).trans (Links.deeper_at case)
  | left v =>
    induction v using Fin.addCases with
    | right s => exact (congrArg (Links.deeper (outer ζ ℓ pattern) _) (by simp only [shared, Fin.val_castAdd, Fin.val_natAdd]; omega)).trans (shared_goal s)
    | left v =>
      obtain ⟨p, rfl⟩ := none_before v
      exact (congrArg (Links.deeper (outer ζ ℓ pattern) _) (by simp only [shared, gap, Fin.val_castAdd, Fin.val_natAdd]; omega)).trans (shared_params p)
theorem names_again {levels : List (Metalean.Level ℓ)} : pattern.inner_levels ((pattern.levels.map Level.parameter).map (·.meant (by_name pattern.levels levels))) = pattern.inner_levels levels ∧ pattern.inner_into ((pattern.levels.map Level.parameter).map (·.meant (by_name pattern.levels levels))) = pattern.inner_into levels := by
  refine ⟨List.map_congr_left fun name among => Links.names_again (names_levels among), ?_⟩
  cases anywhere : pattern.anywhere with
  | false => simp [inner_into, Pattern.into, anywhere, Level.meant]
  | true => simpa [inner_into, Pattern.into, anywhere, Level.meant] using Links.names_again (name := "motive level") (by simp [Pattern.levels, anywhere])
/-- What the recursor computes to at a case is read as MetaLean's. -/
theorem rule_read (spoken : pattern.Spoken M) (read : pattern.Read M η) (case : pattern.Case) {levels : List (Metalean.Level ℓ)} : (pattern.rule (pattern.spot case) (pattern.shape case)).means M (by_name pattern.levels levels) (fun _ => (.prop : Expr ζ ℓ 0)) = Branching.rule (pattern.text M) η (by_place pattern.template.levels (pattern.inner_levels levels)) (pattern.inner_into levels) case := by
  refine (over_read spoken read true _).trans (Eq.trans ?_ (Tele.foldr_append Expr.lam _ _ _).symm)
  refine congrArg (fun body => Ctx.lam body _) ?_
  let shape := pattern.shape case
  refine gathered_read.trans ((congrArg (Ctx.lam _) (held_read (ps := Branching.Shares.leads (t := pattern.template) .var) spoken read inner_long own_levels_inner case shared_params inner_named)).trans (congrArg (fun body => Ctx.lam body _) ?_))
  -- what each binder is, seen from within all the case holds
  have further : ∀ v : Fin (0 + pattern.params + pattern.kinds.length + pattern.total), Links.deeper (Links.deeper (outer ζ ℓ pattern) pattern.total) shape.size (shape.size + (pattern.shared - 1 - v)) = .var (v.castAdd _) := fun v =>
    Links.deeper_past.trans ((congrArg (Expr.wkN · _) (shares_is v)).trans (Expr.var_wkN _ _))
  have params_ : ∀ p : Fin pattern.params, Links.deeper (Links.deeper (outer ζ ℓ pattern) pattern.total) shape.size (shape.size + pattern.gap + (pattern.params - 1 - p)) = .var ((((Fin.natAdd 0 p).castAdd _).castAdd _).castAdd _) := fun p =>
    (congrArg (Links.deeper _ _) (Nat.add_assoc _ _ _)).trans (Links.deeper_past.trans ((congrArg (Expr.wkN · _) (shared_params p)).trans (Expr.var_wkN _ _)))
  have minor_ : Links.deeper (Links.deeper (outer ζ ℓ pattern) pattern.total) shape.size (shape.size + (pattern.total - 1 - pattern.spot case)) = .var (((pattern.flat case).natAdd (0 + pattern.params + pattern.kinds.length)).castAdd _) :=
    Links.deeper_past.trans ((congrArg (Expr.wkN · _) (Links.deeper_at (pattern.flat case))).trans (Expr.var_wkN _ _))
  have held : ∀ place : Fin shape.size, Links.deeper (Links.deeper (outer ζ ℓ pattern) pattern.total) shape.size (shape.size - 1 - place) = .var (place.natAdd _) := Links.deeper_at
  rw [Links.applied_meant, List.map_append, appList_append]
  let all : Branching.Shares pattern.template ζ ℓ (0 + pattern.params + pattern.kinds.length + pattern.total + shape.size) := fun p => .var (p.castAdd _)
  let holds : Fin (pattern.template.size case) → Expr ζ ℓ (0 + pattern.params + pattern.kinds.length + pattern.total + shape.size) := fun place => .var (place.natAdd _)
  refine (appList_fits (count := shape.holds) (xs := fun own => ((pattern.text M).arms (by_place pattern.template.levels (pattern.inner_levels levels)) all.leads (Branching.others (t := pattern.template) (case := case) holds) own).lam
    (Branching.again (pattern.text M) η (by_place pattern.template.levels (pattern.inner_levels levels)) (pattern.inner_into levels) (fun p => (all p).wkN _) (pattern.of case own) ((pattern.text M).aims (by_place pattern.template.levels (pattern.inner_levels levels)) all.leads (Branching.others (t := pattern.template) (case := case) holds) own) (reached (holds (Branching.at_own (t := pattern.template) (case := case) own)) _))) (by simp [shape]) (Termwise.range fun own => ?_).2).trans (congrArg (Expr.apps · _) ?_)
  · have early := fun (field : Fin shape.fields) (_ : (shape.places false)[field] < shape.own_at own) => held ⟨_, Shape.places_low field⟩
    refine gathered_read.trans (congrArg₂ Ctx.lam ?_ (arms_read (levels := pattern.inner_levels levels) (ps := all.leads) spoken inner_long case own inner_named early params_))
    rw [Branching.again_is]
    refine congrArg₂ Expr.app ?_ (reached_read (by rw [Shape.own_at_is]; exact held (Branching.at_own (t := pattern.template) (case := case) own)))
    refine ((Termwise.counted (xs := fun p : Fin (0 + pattern.params + pattern.kinds.length + pattern.total) => (all p).wkN _) (by simp only [shared]; omega) fun p => ?_).append (aims_read (levels := pattern.inner_levels levels) (ps := all.leads) spoken inner_long case own inner_named early params_)).applied.trans (congrArg (Expr.apps · _) ?_)
    · rw [show shape.size + shape.arms own + (pattern.shared - 1 - p) = shape.arms own + (shape.size + (pattern.shared - 1 - p)) by omega]
      exact Links.deeper_past.trans (congrArg (Expr.wkN · _) (further p))
    · rw [Term.meant, ← of_is spoken.toSays, read.recursor, ite_eq_left (by simp), names_again.1, names_again.2]
  · refine (appList_fits (count := shape.size) (xs := fun place => .var (place.natAdd _)) (by simp [Kernel.binders, shape]) (Termwise.binders fun place => ?_).2).trans (congrArg (Expr.apps · _) minor_)
    exact (congrArg (Links.deeper _ _) (Nat.zero_add _)).trans (held place)
end Pattern
end Language.Kernel
