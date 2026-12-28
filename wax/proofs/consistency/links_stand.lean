/- Each constant of a type whose cases hold nothing, or one value of the type itself, stands in an environment that declares that type. -/
import grounded
import applied
import chains
import links
import still
namespace Language.Kernel
open Metalean

/-! ### Levels -/

variable {ℓ ℓ' : Nat}
/-- Levels by their places. -/
def by_place (count : Nat) (levels : List (Metalean.Level ℓ)) : Fin count → Metalean.Level ℓ := fun place => levels[place.val]?.getD .zero
/-- Each of these level parameters read as MetaLean's of its place. -/
def own_level (names : List String) (name : String) : Metalean.Level names.length := if low : names.idxOf name < names.length then .param ⟨names.idxOf name, low⟩ else .zero
theorem Level.meant_given {level : Level} {given_ : String → Metalean.Level ℓ} {levels : Param ℓ → Metalean.Level ℓ'} : (level.meant given_){levels} = level.meant fun name => (given_ name){levels} := by
  induction level <;> simp_all [Level.meant]
theorem own_level_is {names : List String} {levels : List (Metalean.Level ℓ)} (long : levels.length = names.length) {name : String} : (own_level names name){by_place names.length levels} = by_name names levels name := by
  unfold own_level by_name
  split
  · simp [by_place]
  · rw [List.getElem?_eq_none (by omega)]; simp
theorem names_read {names : List String} {levels : List (Metalean.Level ℓ)} (distinct : names.Nodup) (long : levels.length = names.length) : (names.map Level.parameter).map (·.meant (by_name names levels)) = levels := by
  refine List.ext_getElem (by simp [long]) fun place low low' => ?_
  simp [Level.meant, by_name, distinct.idxOf_getElem, List.getElem?_eq_getElem low']

/-! ### What its words are read as -/

/-- A constant that is a type, a case or this recursor stands once what is its alone does: no other word is about it. -/
theorem stands_where {ζ : Sigs} {ℓ : Nat} {E : Env ζ} {M : Meanings ζ} {world : World} {id recursor : Int} {facts : Recursor} (kinds : ∀ known, world.declared id = some known → known.kind = .postulate ∨ (∃ of fields, known.kind = .case of fields) ∨ id = recursor ∧ known.kind = .recursor facts)
    (shortcut : ∀ kind, ¬ world.shortcut id kind) (text : world.text ≠ some (.constant id []))
    (long : ∀ declared, world.declared id = some declared → ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels A, E[Γ] ⊢ (M.constant id levels).wkClosed : A → levels.length = declared.levels.length)
    (type : ∀ declared, world.declared id = some declared → ∀ (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length → E[#t[]] ⊢ M.constant id levels : declared.type.means M (by_name declared.levels levels) fun _ => .prop)
    (iota : ∀ declared, world.declared id = some declared → declared.kind = .recursor facts → id = recursor → ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels others (before parameters fields : List (Expr ζ ℓ n)) (place : Nat) case rule A,
      before.length = facts.shared + facts.indices → facts.cases[place]? = some case → facts.fields[place]? = some fields.length → facts.rules[place]? = some rule → E[Γ] ⊢ M.call id levels (before ++ [M.call case others (parameters ++ fields)]) : A →
      E[Γ] ⊢ M.call id levels (before ++ [M.call case others (parameters ++ fields)]) ≡ (rule.means M (by_name declared.levels levels) fun _ => (.prop : Expr ζ ℓ 0)).wkClosed.appList (before.take facts.shared ++ fields) : A)
    (proofs : ∀ other declared facts, world.declared other = some declared → declared.kind = .recursor facts → facts.k = true → facts.of = id → ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels parameters l, E[Γ] ⊢ M.call id levels parameters : .sort l → l = .zero)
    (counts : ∀ counting, world.counting = some counting → counting.number = .constant id [] → ∀ (given_ : String → Metalean.Level ℓ) count, (M.number 0 = counting.zero.means M given_ fun _ => (.prop : Expr ζ ℓ 0)) ∧
      (M.number (count + 1) = .app (counting.successor.means M given_ fun _ => (.prop : Expr ζ ℓ 0)) (M.number count)) ∧ E[#t[]] ⊢ M.number count : counting.number.means M given_ fun _ => .prop)
    (single : ∀ single, world.single id = some single → ∃ level, single.Stands ℓ E M world id level)
    (part : ∀ field, (∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped) ∨ ∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = .proj (field - 1).toNat e) : Stands ℓ E M world id := by
  have never {known : Kernel.Declared} {Any : Prop} (is : world.declared id = some known) (not : known.kind ≠ .postulate ∧ (∀ of fields, known.kind ≠ .case of fields) ∧ ∀ facts, known.kind ≠ .recursor facts) : Any := by
    rcases kinds _ is with is | ⟨_, _, is⟩ | ⟨_, is⟩
    · exact absurd is not.1
    · exact absurd is (not.2.1 _ _)
    · exact absurd is (not.2.2 _)
  exact {
    long, type, counts, single, proofs, part
    value := fun _ _ is kind => never is (by simp [kind])
    iota := fun _ _ is kind => by
      rcases kinds _ is with none_ | ⟨_, _, none_⟩ | ⟨same, recurs⟩
      · rw [kind] at none_; cases none_
      · rw [kind] at none_; cases none_
      · cases kind.symm.trans recurs; exact iota _ is kind same
    quotient := fun _ _ _ is kind => never is (by simp [kind])
    joined := fun _ is kind => never is (by simp [kind])
    compared := fun _ _ _ is kind => never is (by simp [kind])
    shortcut := fun _ _ known => absurd known (shortcut _)
    texts := fun known => absurd known text }

namespace Links
variable {links : Links}
/-- The type in MetaLean. -/
def chain (links : Links) : Chain := ⟨links.names.length, links.cases.length, fun case => links.cases[case].2, links.level.meant (own_level links.names)⟩
theorem chain_level {levels : List (Metalean.Level ℓ)} (long : levels.length = links.names.length) : links.chain.level{by_place links.chain.levels levels} = links.level.meant (by_name links.names levels) := by
  refine (Level.meant_given (level := links.level) (given_ := own_level links.names) (levels := by_place links.names.length levels)).trans ?_
  exact congrArg (Level.meant · links.level) (funext fun _ => own_level_is long)
variable {ζ : Sigs}
/-- The levels of the type as its recursor is given them, and the level it is taken apart into. -/
def inner_levels (links : Links) (levels : List (Metalean.Level ℓ)) : List (Metalean.Level ℓ) := links.names.map (by_name links.levels levels)
def inner_into (links : Links) (levels : List (Metalean.Level ℓ)) : Metalean.Level ℓ := links.into.meant (by_name links.levels levels)
/-- Its constants are read as MetaLean's type, cases and recursor, and as nothing where they are not given as many levels as they have. -/
structure Read (links : Links) (M : Meanings ζ) (η : Head ζ (.inductive links.chain.sig)) : Prop where
  type : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant links.type levels = if levels.length = links.names.length then Chain.kind η (by_place _ levels) else untyped
  case_ : ∀ (place : Fin links.cases.length) {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant links.cases[place].1 levels = if levels.length = links.names.length then Chain.word η (by_place _ levels) place else untyped
  recursor : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant links.recursor levels = if levels.length = links.levels.length then Chain.recursor η (by_place _ (links.inner_levels levels)) (links.inner_into levels) else untyped
  projection : ∀ id ∈ links.ids, ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped

variable {n : Nat} {M : Meanings ζ} {η : Head ζ (.inductive links.chain.sig)}
theorem kind_closed {levels : Fin links.chain.levels → Metalean.Level ℓ} : (Chain.kind η levels : Expr ζ ℓ 0).wkClosed = (Chain.kind η levels : Expr ζ ℓ n) := by
  rw [← Expr.subst_closed _ (fun v => v.elim0), Chain.kind_subst]
theorem word_closed {levels : Fin links.chain.levels → Metalean.Level ℓ} {case} : (Chain.word η levels case : Expr ζ ℓ 0).wkClosed = (Chain.word η levels case : Expr ζ ℓ n) := by
  rw [← Expr.subst_closed _ (fun v => v.elim0), Chain.word_subst]
/-- The levels a constant of its own is read at. -/
def own_levels (links : Links) (given_ : String → Metalean.Level ℓ) : List (Metalean.Level ℓ) := (links.names.map Level.parameter).map (·.meant given_)
variable {given_ : String → Metalean.Level ℓ} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n}
theorem Read.type_word (read : links.Read M η) : (links.word links.type).meant M given_ free bound = Chain.kind η (by_place _ (links.own_levels given_)) := by
  rw [word, Term.meant, read.type, ite_eq_left (by simp)]; exact kind_closed
theorem Read.case_word (read : links.Read M η) (place : Fin links.cases.length) : (links.word links.cases[place].1).meant M given_ free bound = Chain.word η (by_place _ (links.own_levels given_)) place := by
  rw [word, Term.meant, read.case_, ite_eq_left (by simp)]; exact word_closed

/-! ### What its recursor's type is read as -/

/-- What is read for a binder's place, so many binders further in. -/
def deeper (bound : Nat → Expr ζ ℓ n) : (count : Nat) → Nat → Expr ζ ℓ (n + count)
  | 0 => bound
  | count + 1 => inward (deeper bound count)
theorem deeper_past {count index : Nat} : deeper bound count (count + index) = (bound index).wkN count := by
  induction count with
  | zero => simp [deeper, Expr.wkN]
  | succ count ih => rw [Nat.add_right_comm]; exact congrArg Expr.wk ih
theorem deeper_here {count : Nat} : deeper bound count count = (bound 0).wkN count := deeper_past (index := 0)
theorem deeper_at {count : Nat} (place : Fin count) : deeper bound count (count - 1 - place) = .var (Fin.natAdd n place) := by
  induction count with
  | zero => exact place.elim0
  | succ count ih =>
    induction place using Fin.lastCases with
    | last => simp [deeper, inward]
    | cast place =>
      have : count + 1 - 1 - place.castSucc.val = (count - 1 - place) + 1 := by simp; omega
      rw [this]
      exact (congrArg Expr.wk (ih place)).trans Chain.var_wk
theorem minor_read (read : links.Read M η) (place : Fin links.cases.length) {bound : Nat → Expr ζ ℓ (n + 1)} (at_ : bound 0 = .var (Fin.last n)) {free : Int → Expr ζ ℓ (n + 1 + place)} :
    (links.minor place).meant M given_ free (deeper bound place) = (Chain.asked η (by_place _ (links.own_levels given_)) (.var (Fin.last n)) place).wkN place := by
  obtain ⟨id, holds⟩ : ∃ id, links.cases[place] = (id, links.chain.holds place) := ⟨_, rfl⟩
  have found : links.cases[place.val]? = some (id, links.chain.holds place) := by rw [List.getElem?_eq_getElem place.isLt]; exact congrArg some holds
  have motive : deeper bound place place = (.var (Fin.last n) : Expr ζ ℓ (n + 1)).wkN place := deeper_here.trans (congrArg (Expr.wkN · place.val) at_)
  have case_ := fun {n : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n} => read.case_word (given_ := given_) (free := free) (bound := bound) place
  rw [holds] at case_
  refine Eq.trans ?_ (Chain.asked_wkN (chain := links.chain) (case := place) (motive := .var (Fin.last n))).symm
  rw [← motive, minor, found]
  unfold Chain.asked
  cases links.chain.holds place with
  | true =>
    simp only [Term.meant, read.type_word, case_, ↓reduceIte, inward, Chain.var_wk]
  | false =>
    simp only [Term.meant, case_, Bool.false_eq_true, ↓reduceIte]
theorem foldr_read (read : links.Read M η) {bound : Nat → Expr ζ ℓ (n + 1)} (at_ : bound 0 = .var (Fin.last n)) (function : Bool) : ∀ (count : Nat) (low : count ≤ links.cases.length) {free : Int → Expr ζ ℓ (n + 1)} {body : Term},
    ((List.range count).foldr (fun place body => (if function then Term.lambda else Term.pi) (links.minor place) body) body).meant M given_ free bound =
      (if function then Ctx.lam else Ctx.pi) (body.meant M given_ (fun id => (free id).wkN count) (deeper bound count)) (.ofTypes fun place : Fin count => Chain.asked η (by_place _ (links.own_levels given_)) (.var (Fin.last n)) (place.castLE low)) := by
  intro count
  induction count with
  | zero => intros; cases function <;> rfl
  | succ count ih =>
    intro low free body
    have last := minor_read (given_ := given_) read ⟨count, low⟩ at_ (free := fun id => (free id).wkN count)
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, ih (by omega)]
    cases function <;> simp only [Term.meant, Bool.false_eq_true, ↓reduceIte] at * <;> rw [last] <;> rfl
/-- A function of all it takes, or the type of one, is read as such in MetaLean. -/
theorem over_read (read : links.Read M η) (body : Term) {free : Int → Expr ζ ℓ n} : (links.over true body).meant M given_ free (fun _ => .prop) =
      Chain.over η (by_place _ (links.own_levels given_)) (links.into.meant given_) (body.meant M given_ (fun id => (free id).wk.wkN links.cases.length) (deeper (inward fun _ => .prop) links.cases.length)) ∧
    (links.over false body).meant M given_ free (fun _ => .prop) =
      Chain.over_type η (by_place _ (links.own_levels given_)) (links.into.meant given_) (body.meant M given_ (fun id => (free id).wk.wkN links.cases.length) (deeper (inward fun _ => .prop) links.cases.length)) := by
  have both := fun function => foldr_read (given_ := given_) (bound := inward fun _ => (.prop : Expr ζ ℓ n)) read rfl function links.cases.length (Nat.le_refl _) (free := fun id => (free id).wk) (body := body)
  have motive : links.motive.meant M given_ free (fun _ => .prop) = .forallE (Chain.kind η (by_place _ (links.own_levels given_))) (.sort (links.into.meant given_)) := by simp only [Links.motive, Term.meant, read.type_word]
  constructor
  · exact congrArg₂ Expr.lam motive (both true)
  · exact congrArg₂ Expr.forallE motive (both false)
theorem recursor_type_read (read : links.Read M η) {free : Int → Expr ζ ℓ n} : links.recursor_type.meant M given_ free (fun _ => .prop) = Chain.recursor_type η (by_place _ (links.own_levels given_)) (links.into.meant given_) := by
  rw [recursor_type, (over_read read _).2]
  refine congrArg (Chain.over_type η _ _) ?_
  have motive : inward (deeper (inward fun _ => (.prop : Expr ζ ℓ n)) links.cases.length) (links.cases.length + 1) = .var (Chain.motive_in n links.cases.length).castSucc := by
    rw [inward, deeper_here, inward, Expr.var_wkN]; exact Chain.var_wk
  exact congrArg₂ Expr.forallE read.type_word (congrArg₂ Expr.app motive rfl)

/-- Such a word given to itself is read as before. -/
theorem names_again {names : List String} {levels : List (Metalean.Level ℓ)} {name : String} (among : name ∈ names) : by_name names ((names.map Level.parameter).map (·.meant (by_name names levels))) name = by_name names levels name := by
  have low := List.idxOf_lt_length_of_mem among
  simp [by_name, Level.meant, List.getElem?_eq_getElem low]
theorem own_levels_is {levels : List (Metalean.Level ℓ)} (distinct : links.names.Nodup) (long : levels.length = links.names.length) : links.own_levels (by_name links.names levels) = levels := names_read distinct long
theorem own_levels_inner {levels : List (Metalean.Level ℓ)} : links.own_levels (by_name links.levels levels) = links.inner_levels levels := by simp [own_levels, inner_levels, Level.meant]
/-! ### Each stands -/

/-- What the rest of the world says of it: no other word is about its constants, and what takes each proof for its one case finds it in Prop. -/
structure Alone (links : Links) (world : World) : Prop where
  blocks : ∀ id ∈ links.ids, id ≠ links.type → world.block id = none
  shortcut : ∀ id ∈ links.ids, ∀ kind, ¬ world.shortcut id kind
  text : ∀ id ∈ links.ids, world.text ≠ some (.constant id [])
  proofs : ∀ other declared facts, world.declared other = some declared → declared.kind = .recursor facts → facts.k = true → facts.of ∈ links.ids → facts.of = links.type ∧ links.level.Same .zero
variable {E : Env ζ} {world : World}
theorem Declared.type_is (declared : links.Declared world) : world.declared links.type = some ⟨links.names, .sort links.level, .postulate⟩ := declared.each _ List.mem_cons_self
theorem Declared.case_is (declared : links.Declared world) (place : Fin links.cases.length) : world.declared links.cases[place].1 = some ⟨links.names, links.case_type links.cases[place].2, .case links.type links.cases[place].2.toNat⟩ :=
  declared.each (_, _, none) (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.getElem_mem place.isLt, rfl⟩)))
theorem Declared.recursor_is (declared : links.Declared world) : world.declared links.recursor = some ⟨links.levels, links.recursor_type, .recursor links.facts⟩ := declared.each (_, _, none) (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
theorem untyped_closed : (untyped : Expr ζ ℓ 0).wkClosed = (untyped : Expr ζ ℓ n) := by simp [untyped]
theorem Read.type_long (read : links.Read M η) (sane : E ⊢ ok) {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ (M.constant links.type levels).wkClosed : A) : levels.length = links.names.length := by
  by_contra short; rw [read.type, ite_eq_right short, untyped_closed] at typed; exact untyped_is sane good typed
theorem Read.case_long (read : links.Read M η) (sane : E ⊢ ok) {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) (place : Fin links.cases.length) {levels : List (Metalean.Level ℓ)} {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ (M.constant links.cases[place].1 levels).wkClosed : A) : levels.length = links.names.length := by
  by_contra short; rw [read.case_, ite_eq_right short, untyped_closed] at typed; exact untyped_is sane good typed
theorem Read.recursor_long (read : links.Read M η) (sane : E ⊢ ok) {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ (M.constant links.recursor levels).wkClosed : A) : levels.length = links.levels.length := by
  by_contra short; rw [read.recursor, ite_eq_right short, untyped_closed] at typed; exact untyped_is sane good typed
/-- It may be taken apart as its recursor does. -/
theorem Right.large (right : links.Right) (levels : List (Metalean.Level ℓ)) : (links.chain.block ζ).LargeElim E ∨ links.inner_into levels = .zero := by
  cases anywhere : links.anywhere with
  | false => exact .inr (by simp [inner_into, into, anywhere, Level.meant])
  | true =>
    refine .inl (links.chain.large E ?_)
    rcases right.anywhere anywhere with never | empty | ⟨id, one⟩
    · refine .inl fun ν => ?_
      exact Nat.one_le_iff_ne_zero.mpr fun zero => never _ ((Level.meant_value (l := links.level) (given_ := own_level links.names)).symm.trans zero)
    · exact .inr (.inl (by simp [chain, empty]))
    · exact .inr (.inr (decide_eq_true ⟨by simp [chain, one], fun case => by
        have none_ : ∀ one ∈ links.cases, one.2 = false := by simp [one]
        exact none_ _ (List.getElem_mem case.isLt)⟩))
theorem allowed_of {into : Metalean.Level ℓ} (large : (links.chain.block ζ).LargeElim E ∨ into = .zero) : (links.chain.block ζ).RecAllowed E into := large
/-- What is under each of its ids. -/
theorem Declared.kinds (declared : links.Declared world) {id : Int} (among : id ∈ links.ids) (known : Kernel.Declared) (is : world.declared id = some known) :
    known.kind = .postulate ∧ id = links.type ∨ (∃ of fields, known.kind = .case of fields) ∨ id = links.recursor ∧ known = ⟨links.levels, links.recursor_type, .recursor links.facts⟩ := by
  obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
  cases (declared.each _ inside).symm.trans is
  simp only [added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at inside
  rcases inside with (rfl | ⟨_, _, rfl⟩) | rfl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨_, _, rfl⟩)
  · exact .inr (.inr ⟨rfl, rfl⟩)
/-- A count is as many of the second case of the counts' type around its first. -/
structure Counted (links : Links) (M : Meanings ζ) (world : World) : Prop where
  is : ∀ counting, world.counting = some counting → ∀ id ∈ links.ids, counting.number = .constant id [] → id = links.type ∧ links.names = [] ∧
    ∃ zero successor : Fin links.cases.length, links.cases[zero].2 = false ∧ links.cases[successor].2 = true ∧ counting.zero = .constant links.cases[zero].1 [] ∧ counting.successor = .constant links.cases[successor].1 [] ∧
      ∀ {ℓ : Nat}, (M.number 0 : Expr ζ ℓ 0) = M.constant links.cases[zero].1 [] ∧ ∀ count, (M.number (count + 1) : Expr ζ ℓ 0) = .app (M.constant links.cases[successor].1 []) (M.number count)
/-- Any constant of its own stands, once what is its alone does. -/
theorem stands_so (declared : links.Declared world) (alone : links.Alone world) {id : Int} (among : id ∈ links.ids) (untold : ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped)
    (long : ∀ declared, world.declared id = some declared → ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels A, E[Γ] ⊢ (M.constant id levels).wkClosed : A → levels.length = declared.levels.length)
    (type : ∀ declared, world.declared id = some declared → ∀ (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length → E[#t[]] ⊢ M.constant id levels : declared.type.means M (by_name declared.levels levels) fun _ => .prop)
    (iota : id = links.recursor → ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels others (before parameters fields : List (Expr ζ ℓ n)) (place : Nat) case rule A,
      before.length = links.facts.shared + links.facts.indices → links.facts.cases[place]? = some case → links.facts.fields[place]? = some fields.length → links.facts.rules[place]? = some rule → E[Γ] ⊢ M.call id levels (before ++ [M.call case others (parameters ++ fields)]) : A →
      E[Γ] ⊢ M.call id levels (before ++ [M.call case others (parameters ++ fields)]) ≡ (rule.means M (by_name links.levels levels) fun _ => (.prop : Expr ζ ℓ 0)).wkClosed.appList (before.take links.facts.shared ++ fields) : A)
    (proofs : links.level.Same .zero → id = links.type → ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels parameters l, E[Γ] ⊢ M.call id levels parameters : .sort l → l = .zero)
    (counts : ∀ counting, world.counting = some counting → counting.number = .constant id [] → ∀ (given_ : String → Metalean.Level ℓ) count, (M.number 0 = counting.zero.means M given_ fun _ => (.prop : Expr ζ ℓ 0)) ∧
      (M.number (count + 1) = .app (counting.successor.means M given_ fun _ => (.prop : Expr ζ ℓ 0)) (M.number count)) ∧ E[#t[]] ⊢ M.number count : counting.number.means M given_ fun _ => .prop)
    (single : ∀ single, world.single id = some single → ∃ level, single.Stands ℓ E M world id level) : Stands ℓ E M world id := by
  have kinds := declared.kinds among
  refine stands_where (facts := links.facts) (fun known is => (kinds _ is).imp And.left (.imp_right fun ⟨same, is⟩ => ⟨same, by rw [is]⟩)) (alone.shortcut _ among) (alone.text _ among) long type (fun _ known _ same => ?_)
    (fun _ _ _ known kind k of => proofs (alone.proofs _ _ _ known kind k (of ▸ among)).2 (of ▸ (alone.proofs _ _ _ known kind k (of ▸ among)).1)) counts single fun field => .inl (untold field)
  cases (declared.recursor_is).symm.trans (same ▸ known); exact iota same
theorem recursor_among : links.recursor ∈ links.ids := List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩
theorem case_among (place : Fin links.cases.length) : links.cases[place].1 ∈ links.ids := List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.getElem_mem place.isLt, rfl⟩)), rfl⟩
theorem type_among : links.type ∈ links.ids := List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩
theorem Right.type_apart (right : links.Right) : links.recursor ≠ links.type ∧ ∀ place : Fin links.cases.length, links.cases[place].1 ≠ links.type := by
  have := right.apart
  simp only [ids, added, List.map_cons, List.map_append, List.map_map, List.cons_append, List.nodup_cons, List.mem_append, List.map_nil, List.mem_singleton] at this
  exact ⟨fun same => this.1 (.inr same.symm), fun place same => this.1 (.inl (List.mem_map.mpr ⟨_, List.getElem_mem place.isLt, same⟩))⟩
theorem Alone.single_none (alone : links.Alone world) {id : Int} (among : id ∈ links.ids) (apart : id ≠ links.type) : world.single id = none := by simp [World.single, alone.blocks _ among apart]

/-- A type of one case, which holds nothing. -/
theorem single_is (declared : links.Declared world) (right : links.Right) {single : Single} (known : world.single links.type = some single) : ∃ id, links.cases = [(id, false)] ∧ single = ⟨0, id, 0, links.names, links.word links.type, links.plain⟩ := by
  rw [World.single, declared.block, Option.bind_some, Block.single, block] at known
  simp only [List.find?_cons, decide_true] at known
  rcases cases_ : links.cases with _ | ⟨⟨id, holds⟩, _ | ⟨_, _⟩⟩
  · rw [cases_] at known; cases known
  · rw [cases_] at known
    cases holds with
    | true => exact absurd cases_ (right.single id)
    | false => cases known; exact ⟨id, rfl, rfl⟩
  · rw [cases_] at known; cases known

variable (at_ : (E.get η).block = links.chain.block ζ) (sane : E ⊢ ok) (right : links.Right) (declared : links.Declared world) (alone : links.Alone world) (read : links.Read M η) (counted : links.Counted M world)
include at_ sane right declared alone read counted
theorem case_typed (place : Fin links.cases.length) {levels : List (Metalean.Level ℓ)} (long : levels.length = links.names.length) : E[#t[]] ⊢ M.constant links.cases[place].1 levels : (links.case_type links.cases[place].2).means M (by_name links.names levels) fun _ => .prop := by
  have := Chain.word_typed (Γ := #t[]) (levels := by_place _ levels) at_ sane .nil place
  rw [read.case_, ite_eq_left long]
  convert this using 1
  rw [case_type]
  change _ = if links.cases[place].2 = true then _ else _
  split
  · rw [Term.means, Term.meant, read.type_word, own_levels_is right.distinct long]
    exact congrArg _ (read.type_word.trans (by rw [own_levels_is right.distinct long]))
  · rw [Term.means, read.type_word, own_levels_is right.distinct long]
theorem case_stands (place : Fin links.cases.length) : Stands ℓ E M world links.cases[place].1 :=
  have apart := right.type_apart.2 place
  stands_so declared alone (case_among place) (read.projection _ (case_among place))
    (fun _ known _ _ good _ _ typed => by cases (declared.case_is place).symm.trans known; exact read.case_long sane good place typed)
    (fun _ known _ long => by cases (declared.case_is place).symm.trans known; exact case_typed at_ sane right declared alone read counted place long)
    (fun same => by have := (declared.case_is place).symm.trans (same ▸ declared.recursor_is); have := congrArg Declared.kind (Option.some.inj this); cases this)
    (fun _ same => absurd same apart)
    (fun _ known is => absurd (counted.is _ known _ (case_among place) is).1 apart)
    (fun _ known => by rw [alone.single_none (case_among place) apart] at known; cases known)
theorem type_read {levels : List (Metalean.Level ℓ)} (long : levels.length = links.names.length) {arguments : List (Expr ζ ℓ n)} : M.call links.type levels arguments = (Chain.kind η (by_place _ levels)).appList arguments := by
  rw [Meanings.call, read.type, ite_eq_left long, kind_closed]
theorem type_alone {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {arguments : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ M.call links.type levels arguments : A) : levels.length = links.names.length ∧ arguments = [] := by
  obtain ⟨_, head⟩ := appList_head typed
  have long := read.type_long sane good head
  rw [type_read at_ sane right declared alone read counted long] at typed
  exact ⟨long, Chain.stuck sane good (fun _ _ => Chain.sort_no_function sane good) (Chain.kind_typed at_) typed⟩
theorem type_level {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) (zero : links.level.Same .zero) (levels : List (Metalean.Level ℓ)) (arguments : List (Expr ζ ℓ n)) (l : Metalean.Level ℓ) (typed : E[Γ] ⊢ M.call links.type levels arguments : .sort l) : l = .zero := by
  obtain ⟨long, rfl⟩ := type_alone at_ sane right declared alone read counted good typed
  rw [type_read at_ sane right declared alone read counted long] at typed
  have := (typed.uniqTy sane good (Chain.kind_typed at_)).sort_inj sane good
  rw [this, chain_level long]; exact zero.meant _
theorem number_typed {counting : Counting} (known : world.counting = some counting) (is : counting.number = .constant links.type []) (given_ : String → Metalean.Level ℓ) (count : Nat) :
    (M.number 0 = counting.zero.means M given_ fun _ => (.prop : Expr ζ ℓ 0)) ∧ (M.number (count + 1) = .app (counting.successor.means M given_ fun _ => (.prop : Expr ζ ℓ 0)) (M.number count)) ∧ E[#t[]] ⊢ M.number count : counting.number.means M given_ fun _ => .prop := by
  obtain ⟨_, names, zero, successor, holds, holds', zero_is, successor_is, numbers⟩ := counted.is _ known _ type_among is
  obtain ⟨first, next⟩ := numbers (ℓ := ℓ)
  rw [zero_is, successor_is, is]
  refine ⟨first, next count, ?_⟩
  have long : ([] : List (Metalean.Level ℓ)).length = links.names.length := by rw [names]; rfl
  change E[#t[]] ⊢ M.number count : M.constant links.type []
  have kind_ : M.constant links.type [] = (Chain.kind η (by_place _ []) : Expr ζ ℓ 0) := by rw [read.type, ite_eq_left long]
  have word_ := fun place => Chain.word_typed (Γ := #t[]) (levels := by_place links.chain.levels ([] : List (Metalean.Level ℓ))) at_ sane .nil place
  have holds : links.chain.holds zero = false := holds
  have holds' : links.chain.holds successor = true := holds'
  rw [kind_]
  induction count with
  | zero =>
    have := word_ zero
    rw [holds] at this
    rw [first, read.case_, ite_eq_left long]; exact this
  | succ count ih =>
    have := word_ successor
    rw [ite_eq_left holds'] at this
    have := this.app ih
    rw [Expr.inst, Chain.kind_subst] at this
    rw [next, read.case_, ite_eq_left long]; exact this
theorem single_stands (zeroed : world.Zeroed)
    {single : Single} (known : world.single links.type = some single) : single.Stands ℓ E M world links.type links.level := by
  obtain ⟨id, cases_, rfl⟩ := single_is declared right known
  have count : links.cases.length = 1 := by rw [cases_]; rfl
  let place : Fin links.cases.length := ⟨0, by omega⟩
  have at_place : links.cases[place] = (id, false) := by simp [place, cases_]
  have holds : links.chain.holds place = false := congrArg Prod.snd at_place
  have lone : links.chain.lone = true := decide_eq_true ⟨count, fun case => by
    have none_ : ∀ one ∈ links.cases, one.2 = false := by simp [cases_]
    exact none_ _ (List.getElem_mem case.isLt)⟩
  have alone_ := fun {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} => type_alone (Γ := Γ) at_ sane right declared alone read counted
  have reads := fun {ℓ n : Nat} {levels : List (Metalean.Level ℓ)} (long : levels.length = links.names.length) {arguments : List (Expr ζ ℓ n)} => type_read at_ sane right declared alone read counted long (arguments := arguments)
  have case_reads : ∀ {ℓ n : Nat} {levels : List (Metalean.Level ℓ)}, levels.length = links.names.length → (M.constant id levels).wkClosed = (Chain.word η (by_place _ levels) place : Expr ζ ℓ n) := fun {_ _ levels} long => by
    have := read.case_ place levels
    rw [at_place, ite_eq_left long] at this
    rw [this]; exact word_closed
  exact {
    ranks := fun other heads _ _ _ _ _ typed is => by
      have zeroed : other.Zeroed := fun counting is => zeroed counting (heads.counting counting is)
      obtain ⟨_, rfl⟩ := typed.level_is zeroed (heads.known declared.type_is).choose_spec
      cases is.sort_still zeroed rfl; exact fun _ => rfl
    proof := fun zero _ _ good levels parameters l typed => type_level at_ sane right declared alone read counted good zero _ _ _ typed
    long := fun good _ _ _ typed => by rw [(alone_ good typed).2]; rfl
    case_ := fun good levels parameters fields A none_ none_' typed => by
      obtain rfl := List.length_eq_zero_iff.mp none_; obtain rfl := List.length_eq_zero_iff.mp none_'
      have long : levels.length = links.names.length := by have := read.case_long sane good place (levels := levels) (A := A) (by rw [at_place]; exact typed); exact this
      have := Chain.word_typed (levels := by_place links.chain.levels levels) at_ sane good place
      rw [holds] at this
      rw [reads long, Meanings.call, case_reads long]; exact this
    field := fun _ _ _ _ _ _ _ _ none_ is => by rw [List.length_eq_zero_iff.mp none_] at is; cases is
    unfolds := fun _ levels parameters _ _ T _ _ unfolds => by
      exfalso
      have start : ((links.word links.type).under 0).meant M (by_name links.names levels) (fun _ => .prop) (put 0 parameters fun _ => .prop) = Chain.kind η (by_place _ (links.own_levels (by_name links.names levels))) := read.type_word
      generalize ((links.word links.type).under 0).meant M (by_name links.names levels) (fun _ => .prop) (put 0 parameters fun _ => .prop) = K at start unfolds
      cases unfolds <;> cases start
    eta := fun _ _ _ _ good levels parameters e none_ typed => by
      obtain rfl := List.length_eq_zero_iff.mp none_
      obtain ⟨_, lies⟩ := typed.regular
      have long := (alone_ good lies).1
      rw [reads long] at typed ⊢
      have := Chain.eta at_ sane good lone (case := place) (held := fun _ => .prop) typed
      have same := (Chain.word_none (chain := links.chain) (η := η) (levels := by_place _ levels) (case := place) holds) ▸ this
      rw [Meanings.call, case_reads long]; exact same }
theorem type_stands (zeroed : world.Zeroed) :
    Stands ℓ E M world links.type :=
  stands_so declared alone type_among (read.projection _ type_among)
    (fun _ known _ _ good _ _ typed => by cases declared.type_is.symm.trans known; exact read.type_long sane good typed)
    (fun _ known levels long => by
      cases declared.type_is.symm.trans known
      have := Chain.kind_typed (Γ := #t[]) (levels := by_place links.chain.levels levels) at_
      rw [chain_level long] at this
      rw [read.type, ite_eq_left long]; exact this)
    (fun same => absurd same.symm right.type_apart.1)
    (fun zero _ _ _ good levels parameters l typed => type_level at_ sane right declared alone read counted good zero levels parameters l typed)
    (fun _ known is => number_typed at_ sane right declared alone read counted known is)
    fun _ known => ⟨_, single_stands at_ sane right declared alone read counted zeroed known⟩

omit at_ sane right declared alone read counted in
theorem appList_range {f : Expr ζ ℓ n} {g : Nat → Expr ζ ℓ n} : ∀ {count : Nat}, f.appList ((List.range count).map g) = f.apps fun place : Fin count => g place := fun {count} => by
  induction count with
  | zero => rfl
  | succ count ih => rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, appList_snoc, ih, Expr.apps_last]; rfl
omit at_ sane right declared alone read counted in
theorem applied_meant {arguments : List Term} : ∀ {f : Term}, (f.applied arguments).meant M given_ free bound = (f.meant M given_ free bound).appList (arguments.map (·.meant M given_ free bound)) := by
  induction arguments with
  | nil => intro f; rfl
  | cons one rest ih => intro f; exact ih
/-- What the recursor computes to at a case is read as MetaLean's. -/
theorem rule_read (place : Fin links.cases.length) {levels : List (Metalean.Level ℓ)} : (links.rule place links.cases[place].2).means M (by_name links.levels levels) (fun _ => .prop) = (Chain.rule η (by_place _ (links.inner_levels levels)) (links.inner_into levels) place : Expr ζ ℓ n) := by
  rw [Term.means, rule, (over_read read _).1, own_levels_inner]
  refine congrArg (Chain.over η _ _) ?_
  have motive : deeper (inward fun _ => (.prop : Expr ζ ℓ n)) links.cases.length links.cases.length = .var (Chain.motive_in n links.cases.length) := by
    rw [deeper_here, inward, Expr.var_wkN]; rfl
  have minor := fun place : Fin links.cases.length => deeper_at (bound := inward fun _ => (.prop : Expr ζ ℓ n)) place
  by_cases holds : links.cases[place].2 = true
  · rw [ite_eq_left holds]
    refine Eq.trans ?_ (ite_eq_left (c := links.chain.holds place = true) holds).symm
    have past : inward (deeper (inward fun _ => (.prop : Expr ζ ℓ n)) links.cases.length) (links.cases.length + 1) = .var (Chain.motive_in n links.cases.length).castSucc := (congrArg Expr.wk motive).trans Chain.var_wk
    have further : ∀ place : Fin links.cases.length, inward (deeper (inward fun _ => (.prop : Expr ζ ℓ n)) links.cases.length) (links.cases.length - place) = .var (Fin.natAdd (n + 1) place).castSucc := fun place => by
      rw [show links.cases.length - place = links.cases.length - 1 - place + 1 by omega]; exact (congrArg Expr.wk (minor place)).trans Chain.var_wk
    have same : ((links.levels.map Level.parameter).map (·.meant (by_name links.levels levels))).length = links.levels.length := by simp
    have inner : links.inner_levels ((links.levels.map Level.parameter).map (·.meant (by_name links.levels levels))) = links.inner_levels levels :=
      List.map_congr_left fun name among => names_again (by unfold Links.levels; split <;> simp [among])
    have into_ : links.inner_into ((links.levels.map Level.parameter).map (·.meant (by_name links.levels levels))) = links.inner_into levels := by
      cases anywhere : links.anywhere with
      | false => simp [inner_into, Links.into, anywhere, Level.meant]
      | true => simpa [inner_into, Links.into, anywhere, Level.meant] using names_again (name := "motive level") (by simp [Links.levels, anywhere])
    have recursor_ : ∀ {n : Nat}, (M.constant links.recursor ((links.levels.map Level.parameter).map (·.meant (by_name links.levels levels)))).wkClosed = (Chain.recursor η (by_place _ (links.inner_levels levels)) (links.inner_into levels) : Expr ζ ℓ n) := fun {_} => by
      rw [read.recursor, ite_eq_left same, inner, into_, ← Expr.subst_closed _ (fun v => v.elim0)]; exact Chain.recursor_subst
    have again : ∀ {free : Int → Expr ζ ℓ (n + 1 + links.cases.length + 1)}, links.again.meant M (by_name links.levels levels) free (inward (deeper (inward fun _ => (.prop : Expr ζ ℓ n)) links.cases.length)) = Chain.again η (by_place _ (links.inner_levels levels)) (links.inner_into levels) := fun {_} => by
      rw [Links.again, applied_meant, List.map_append, List.map_cons, List.map_map, List.map_cons, List.map_nil, appList_snoc]
      refine congrArg₂ Expr.app ?_ rfl
      refine (appList_range (f := .app _ _)).trans ?_
      exact congrArg₂ Expr.apps (congrArg₂ Expr.app recursor_ past) (funext further)
    refine congrArg₂ Expr.lam ?_ (congrArg₂ Expr.app (congrArg₂ Expr.app (further place) rfl) again)
    rw [← own_levels_inner]; exact read.type_word
  · rw [ite_eq_right holds]
    refine Eq.trans ?_ (ite_eq_right (c := links.chain.holds place = true) holds).symm
    exact minor place
theorem recursor_computes {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) (levels others : List (Metalean.Level ℓ)) (before parameters fields : List (Expr ζ ℓ n)) (place : Nat) (case : Int) (rule : Term) (A : Expr ζ ℓ n)
    (long : before.length = links.facts.shared + links.facts.indices) (case_is : links.facts.cases[place]? = some case) (count : links.facts.fields[place]? = some fields.length) (rule_is : links.facts.rules[place]? = some rule)
    (typed : E[Γ] ⊢ M.call links.recursor levels (before ++ [M.call case others (parameters ++ fields)]) : A) :
    E[Γ] ⊢ M.call links.recursor levels (before ++ [M.call case others (parameters ++ fields)]) ≡ (rule.means M (by_name links.levels levels) fun _ => (.prop : Expr ζ ℓ 0)).wkClosed.appList (before.take links.facts.shared ++ fields) : A := by
  simp only [facts, Nat.add_zero] at long case_is count rule_is ⊢
  rw [List.getElem?_map] at case_is count
  rw [List.getElem?_mapIdx] at rule_is
  obtain ⟨one, at_place, rfl⟩ := Option.map_eq_some_iff.mp case_is
  rw [at_place] at count rule_is
  cases Option.some.inj rule_is
  have low := (List.getElem?_eq_some_iff.mp at_place).1
  let place' : Fin links.cases.length := ⟨place, low⟩
  have one_is : links.cases[place'] = one := (List.getElem?_eq_some_iff.mp at_place).2
  subst one_is
  obtain ⟨motive, minors, rfl⟩ : ∃ motive minors, before = motive :: minors := by cases before with
    | nil => simp at long; omega
    | cons motive minors => exact ⟨_, _, rfl⟩
  have minors_long : minors.length = links.cases.length := by simp at long; omega
  have taken : (motive :: minors).take (1 + links.cases.length) = motive :: minors := List.take_of_length_le (by simp; omega)
  rw [taken]
  -- the recursor, and the case, are read as MetaLean's
  have head := (appList_head typed).choose_spec
  have levels_long := read.recursor_long sane good head
  have recursor_ : (M.constant links.recursor levels).wkClosed = (Chain.recursor η (by_place _ (links.inner_levels levels)) (links.inner_into levels) : Expr ζ ℓ n) := by
    rw [read.recursor, ite_eq_left levels_long, ← Expr.subst_closed _ (fun v => v.elim0)]; exact Chain.recursor_subst
  obtain ⟨_, major⟩ := appList_each typed (M.call links.cases[place'].1 others (parameters ++ fields)) (by simp)
  have others_long := read.case_long sane good place' (appList_head major).choose_spec
  have case_ : (M.constant links.cases[place'].1 others).wkClosed = (Chain.word η (by_place _ others) place' : Expr ζ ℓ n) := by
    rw [read.case_, ite_eq_left others_long]; exact word_closed
  rw [Meanings.call, case_] at major
  obtain ⟨most, held, whole⟩ := Chain.word_inverted at_ sane good major
  have fields_long : fields.length = (links.chain.holds place').toNat := (Option.some.inj count).symm
  obtain rfl : parameters = [] := List.length_eq_zero_iff.mp (by rw [List.length_append, fields_long] at most; omega)
  rw [List.nil_append] at whole held major typed ⊢
  let shown : Fin links.chain.cases → Expr ζ ℓ n := fun place => minors[place.val]'(minors_long ▸ place.isLt)
  have shown_ : ∀ f : Expr ζ ℓ n, f.appList (motive :: minors) = (f.app motive).apps shown := fun f => by
    have : ∀ {count : Nat} (is : minors.length = count), (f.app motive).appList minors = (f.app motive).apps fun place : Fin count => minors[place.val]'(is ▸ place.isLt) := by rintro _ rfl; exact appList_apps
    exact this minors_long
  have typed' := typed
  rw [Meanings.call, recursor_, appList_snoc, shown_] at typed'
  obtain ⟨_, _, inner, major_, _⟩ := Defeq.app_inv typed'
  have allowed : (links.chain.block ζ).RecAllowed E (links.inner_into levels) := right.large levels
  obtain ⟨what, each, inner_⟩ := Chain.over_inverted sane good (Chain.recursor_typed at_ sane good allowed) inner
  rw [Expr.subst, Chain.kind_subst] at inner_
  have major_ := (((inner.uniqTy sane good inner_).forallE_inj sane good).1).conv major_
  have major_is : M.call links.cases[place'].1 others fields = (Chain.word η (by_place _ others) place').appList fields := by rw [Meanings.call, case_]
  have whole := whole fields_long
  rw [major_is] at major_
  have same : by_place links.chain.levels others = by_place links.chain.levels (links.inner_levels levels) := ((whole.uniqTy sane good major_).ind_inj sane good).1
  rw [same] at held major_is
  obtain ⟨_, computes⟩ := Chain.recursor_computes at_ sane good ⟨allowed, what, fun case => .defeqDF (Chain.asked_is at_ sane good what case).choose_spec (each case)⟩ (right.large levels) fields_long held
  have rule_ : ((links.rule place links.cases[place'].2).means M (by_name links.levels levels) fun _ => (.prop : Expr ζ ℓ 0)).wkClosed = (Chain.rule η (by_place _ (links.inner_levels levels)) (links.inner_into levels) place' : Expr ζ ℓ n) := by
    refine (congrArg (Expr.wkClosed (n := n)) (rule_read (n := 0) (levels := levels) at_ sane right declared alone read counted place')).trans ?_
    rw [← Expr.subst_closed _ (fun v => v.elim0)]; exact Chain.rule_subst
  have left_is : M.call links.recursor levels (motive :: minors ++ [M.call links.cases[place'].1 others fields]) = (((Chain.recursor η (by_place _ (links.inner_levels levels)) (links.inner_into levels)).app motive).apps shown).app ((Chain.word η (by_place _ (links.inner_levels levels)) place').appList fields) := by
    rw [Meanings.call, recursor_, appList_snoc, shown_, major_is]
  rw [left_is] at typed ⊢
  rw [rule_, appList_append, shown_]
  exact (computes.left.uniqTy sane good typed).conv computes
theorem recursor_stands : Stands ℓ E M world links.recursor :=
  stands_so declared alone recursor_among (read.projection _ recursor_among)
    (fun _ known _ _ good _ _ typed => by cases declared.recursor_is.symm.trans known; exact read.recursor_long sane good typed)
    (fun _ known levels long => by
      cases declared.recursor_is.symm.trans known
      rw [Term.means, recursor_type_read read, own_levels_inner, read.recursor, ite_eq_left long]
      exact Chain.recursor_typed at_ sane .nil (right.large levels))
    (fun _ _ _ good => recursor_computes at_ sane right declared alone read counted good)
    (fun _ same => absurd same right.type_apart.1)
    (fun _ known is => absurd (counted.is _ known _ recursor_among is).1 right.type_apart.1)
    (fun _ known => by rw [alone.single_none recursor_among right.type_apart.1] at known; cases known)
/-- Every constant it declares stands. -/
theorem all_stand (zeroed : world.Zeroed) :
    ∀ id ∈ links.ids, Stands ℓ E M world id := fun id among => by
  obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
  simp only [added, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at inside
  rcases inside with (rfl | ⟨case, inside, rfl⟩) | rfl
  · exact type_stands at_ sane right declared alone read counted zeroed
  · obtain ⟨place, low, rfl⟩ := List.getElem_of_mem inside
    exact case_stands at_ sane right declared alone read counted ⟨place, low⟩
  · exact recursor_stands at_ sane right declared alone read counted
end Links
#print axioms Links.all_stand
end Language.Kernel
