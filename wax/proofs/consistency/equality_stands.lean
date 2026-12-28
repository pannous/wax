/- Each constant of the equality stands in an environment that declares MetaLean's. -/
import equals
import equality
import links_stand
namespace Language.Kernel
open Metalean

variable {ζ : Sigs} {E : Env ζ} {world : World} {equating : Equating}
namespace Equating
/-- What the constants of the equality are read as: nothing where they are not given as many levels as they have. -/
structure Read (equating : Equating) (M : Meanings ζ) (η : Head ζ (.inductive Eq.sig)) : Prop where
  type : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant equating.type levels = if levels.length = 1 then Equals.type_word η (by_name [equating.name] levels equating.name) else untyped
  case_ : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant equating.case levels = if levels.length = 1 then Equals.case_word η (by_name [equating.name] levels equating.name) else untyped
  recursor : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant equating.recursor levels = if levels.length = 2 then Equals.recursor_word η (by_name equating.levels levels equating.name) (by_name equating.levels levels "motive level") else untyped
/-- What the rest of the world says of it. -/
structure Alone (equating : Equating) (world : World) : Prop where
  blocks : ∀ id ∈ equating.ids, id ≠ equating.type → world.block id = none
  shortcut : ∀ id ∈ equating.ids, ∀ kind, ¬ world.shortcut id kind
  text : ∀ id ∈ equating.ids, world.text ≠ some (.constant id [])
  proofs : ∀ other declared facts, world.declared other = some declared → declared.kind = .recursor facts → facts.k = true → facts.of ∈ equating.ids → facts.of = equating.type
  counts : ∀ counting, world.counting = some counting → ∀ id ∈ equating.ids, counting.number ≠ .constant id []
variable {M : Meanings ζ} {η : Head ζ (.inductive Eq.sig)} {ℓ n : Nat}
theorem word_read (id : Int) {given_ : String → Metalean.Level ℓ} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n} : (equating.word id).meant M given_ free bound = (M.constant id [given_ equating.name]).wkClosed := rfl
theorem level_is {level : Metalean.Level ℓ} : by_name [equating.name] [level] equating.name = level := by simp [by_name]
theorem equal_read (read : equating.Read M η) {given_ : String → Metalean.Level ℓ} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n} {T a b : Term} : (equating.equal T a b).meant M given_ free bound = Equals.called η (given_ equating.name) (T.meant M given_ free bound) (a.meant M given_ free bound) (b.meant M given_ free bound) := by
  simp only [equal, Term.applied, List.foldl, Term.meant, word_read, Equals.called]
  rw [read.type, ite_eq_left (show [given_ equating.name].length = 1 from rfl), level_is]
theorem itself_read (read : equating.Read M η) {given_ : String → Metalean.Level ℓ} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n} {T a : Term} : (equating.itself T a).meant M given_ free bound = Equals.made η (given_ equating.name) (T.meant M given_ free bound) (a.meant M given_ free bound) := by
  simp only [itself, Term.applied, List.foldl, Term.meant, word_read, Equals.made]
  rw [read.case_, ite_eq_left (show [given_ equating.name].length = 1 from rfl), level_is]
theorem header_read {given_ : String → Metalean.Level ℓ} : equating.header.means M given_ (fun _ => (.prop : Expr ζ ℓ 0)) = (Equals.over_type (given_ equating.name)).pi .prop := rfl
theorem case_type_read (read : equating.Read M η) {given_ : String → Metalean.Level ℓ} : equating.case_type.means M given_ (fun _ => (.prop : Expr ζ ℓ 0)) = (Equals.over_case (given_ equating.name)).pi (Equals.called η (given_ equating.name) (.var 0) (.var 1) (.var 1)) := by
  simp only [case_type, over, ↓reduceIte, Bool.false_eq_true, Term.means, Term.meant, equal_read read]; rfl
theorem recursor_type_read (read : equating.Read M η) {given_ : String → Metalean.Level ℓ} : equating.recursor_type.means M given_ (fun _ => (.prop : Expr ζ ℓ 0)) = (Equals.over_all η (given_ equating.name) (given_ "motive level")).pi (.app (.app (.var 2) (.var 4)) (.var 5)) := by
  simp only [recursor_type, shared, motive, minor, over, ↓reduceIte, Bool.false_eq_true, Term.means, Term.meant, equal_read read, itself_read read]; rfl
theorem rule_read (read : equating.Read M η) {given_ : String → Metalean.Level ℓ} : equating.rule.means M given_ (fun _ => (.prop : Expr ζ ℓ 0)) = Equals.rule_word η (given_ equating.name) (given_ "motive level") := by
  simp only [rule, shared, motive, minor, over, ↓reduceIte, Term.means, Term.meant, equal_read read, itself_read read]; rfl

/-! ### Each stands -/

theorem type_among : equating.type ∈ equating.ids := by simp [ids]
theorem case_among : equating.case ∈ equating.ids := by simp [ids]
theorem recursor_among : equating.recursor ∈ equating.ids := by simp [ids]
theorem Declared.type_is (declared : equating.Declared world) : world.declared equating.type = some ⟨[equating.name], equating.header, .postulate⟩ := declared.each (_, _, some equating.block) (by simp [added])
theorem Declared.case_is (declared : equating.Declared world) : world.declared equating.case = some ⟨[equating.name], equating.case_type, .case equating.type 0⟩ := declared.each (_, _, none) (by simp [added])
theorem Declared.recursor_is (declared : equating.Declared world) : world.declared equating.recursor = some ⟨equating.levels, equating.recursor_type, .recursor equating.facts⟩ := declared.each (_, _, none) (by simp [added])
theorem Declared.kinds (declared : equating.Declared world) {id : Int} (among : id ∈ equating.ids) (known : Kernel.Declared) (is : world.declared id = some known) : known.kind = .postulate ∨ (∃ of fields, known.kind = .case of fields) ∨ id = equating.recursor ∧ known.kind = .recursor equating.facts := by
  simp only [ids, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl
  · cases declared.type_is.symm.trans is; exact .inl rfl
  · cases declared.case_is.symm.trans is; exact .inr (.inl ⟨_, _, rfl⟩)
  · cases declared.recursor_is.symm.trans is; exact .inr (.inr ⟨rfl, rfl⟩)
theorem Right.apart (right : equating.Right) : equating.case ≠ equating.type ∧ equating.recursor ≠ equating.type ∧ equating.recursor ≠ equating.case := by
  simp only [Right, ids, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at right
  exact ⟨fun is => right.1.1 is.symm, fun is => right.1.2 is.symm, fun is => right.2.1 is.symm⟩
/-- What a constant is where it has a type: one given as many levels as it has. -/
theorem reads_long {id : Int} {count : Nat} {what : {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0} {Γ : Ctx ζ ℓ 0 n} (reads : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = if levels.length = count then what levels else untyped) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ (M.constant id levels).wkClosed : A) :
    levels.length = count ∧ M.constant id levels = what levels := by
  have long : levels.length = count := by by_contra short; rw [reads, ite_eq_right short, Links.untyped_closed] at typed; exact untyped_is sane good typed
  exact ⟨long, by rw [reads, ite_eq_left long]⟩
/-- Every constant of the equality stands. -/
theorem all_stand (at_ : (E.get η).block = Eq.block) (sane : E ⊢ ok) (right : equating.Right) (declared : equating.Declared world) (alone : equating.Alone world) (read : equating.Read M η) (untyped_ : ∀ id ∈ equating.ids, ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped) : ∀ id ∈ equating.ids, Stands E M world id := fun id among => by
  obtain ⟨case_apart, recursor_apart, both_apart⟩ := right.apart
  have single : ∀ single, world.single id = some single → ∃ level, single.Stands E M world id level := fun single known => by
    by_cases is : id = equating.type
    · subst is; simp [World.single, declared.block, block, Block.single] at known
    · simp [World.single, alone.blocks id among is] at known
  have common := stands_where (E := E) (M := M) (facts := equating.facts) (declared.kinds among) (alone.shortcut id among) (alone.text id among)
  simp only [ids, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl
  · refine common (fun _ known _ _ _ good _ _ typed => by cases declared.type_is.symm.trans known; exact (reads_long read.type sane good typed).1) (fun _ known _ levels long => ?_) (fun _ _ _ is => absurd is.symm recursor_apart)
      (fun _ _ _ _ _ _ _ _ _ _ good levels parameters u typed => ?_) (fun _ known is => absurd is (alone.counts _ known _ type_among)) single (fun field => .inl (untyped_ _ type_among field))
    · cases declared.type_is.symm.trans known
      rw [header_read, read.type, ite_eq_left (show levels.length = 1 from long)]; exact Equals.type_word_typed at_
    · obtain ⟨_, head⟩ := appList_head typed
      obtain ⟨_, is⟩ := reads_long read.type sane good head
      rw [Meanings.call, is] at typed
      exact Equals.type_given at_ sane good typed
  · refine common (fun _ known _ _ _ good _ _ typed => by cases declared.case_is.symm.trans known; exact (reads_long read.case_ sane good typed).1) (fun _ known _ levels long => ?_) (fun _ _ _ is => absurd is.symm both_apart)
      (fun _ _ _ known kind k of => absurd (of.symm.trans (alone.proofs _ _ _ known kind k (of ▸ case_among))) case_apart) (fun _ known is => absurd is (alone.counts _ known _ case_among)) single (fun field => .inl (untyped_ _ case_among field))
    cases declared.case_is.symm.trans known
    rw [case_type_read read, read.case_, ite_eq_left (show levels.length = 1 from long)]
    exact Equals.case_word_typed' at_ sane
  · refine common (fun _ known _ _ _ good _ _ typed => by cases declared.recursor_is.symm.trans known; exact (reads_long read.recursor sane good typed).1) (fun _ known _ levels long => ?_) (fun _ known _ _ ℓ n Γ good levels others before parameters fields place case rule A long case_is count rule_is typed => ?_)
      (fun _ _ _ known kind k of => absurd (of.symm.trans (alone.proofs _ _ _ known kind k (of ▸ recursor_among))) recursor_apart) (fun _ known is => absurd is (alone.counts _ known _ recursor_among)) single (fun field => .inl (untyped_ _ recursor_among field))
    · cases declared.recursor_is.symm.trans known
      rw [recursor_type_read read, read.recursor, ite_eq_left (show levels.length = 2 from long)]
      exact Equals.recursor_word_typed at_ sane
    · cases declared.recursor_is.symm.trans known
      match place with
      | 0 =>
        cases case_is; cases rule_is
        obtain rfl : fields = [] := List.length_eq_zero_iff.mp (Option.some.inj count).symm
        obtain ⟨_, head⟩ := appList_head typed
        obtain ⟨_, recursor_⟩ := reads_long read.recursor sane good head
        obtain ⟨_, major⟩ := appList_each typed (M.call equating.case others (parameters ++ [])) (by simp)
        obtain ⟨_, case_⟩ := reads_long read.case_ sane good (appList_head major).choose_spec
        simp only [List.append_nil] at typed ⊢
        rw [rule_read read]
        rw [Meanings.call, Meanings.call, recursor_, case_] at typed ⊢
        exact Equals.recursor_given at_ sane good (before := before) long typed
      | place + 1 => simp [facts] at case_is
#print axioms all_stand

/-! ### What its constants name, and are read as -/

theorem type_own (declared : equating.Declared world) {id : Int} (among : id ∈ equating.ids) {known : Kernel.Declared} (is : world.declared id = some known) : ∀ name ∈ known.type.parameters, name ∈ known.levels := by
  simp only [ids, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl
  · cases declared.type_is.symm.trans is; simp [header, over, Term.parameters, Level.parameters]
  · cases declared.case_is.symm.trans is; simp [case_type, over, equal, word, Term.applied, Term.parameters, Level.parameters]
  · cases declared.recursor_is.symm.trans is; simp [recursor_type, shared, motive, minor, over, equal, itself, word, levels, Term.applied, Term.parameters, Level.parameters]
theorem rule_own {rule : Term} (among : rule ∈ equating.facts.rules) : ∀ name ∈ rule.parameters, name ∈ equating.levels := by
  cases List.mem_singleton.mp among
  simp [Equating.rule, shared, motive, minor, over, equal, itself, word, levels, Term.applied, Term.parameters, Level.parameters]
/-- A constant of the equality, read as MetaLean's. -/
def reading (equating : Equating) (η : Head ζ (.inductive Eq.sig)) (id : Int) {ℓ : Nat} (levels : List (Metalean.Level ℓ)) : Expr ζ ℓ 0 :=
  if id = equating.type then if levels.length = 1 then Equals.type_word η (by_name [equating.name] levels equating.name) else untyped
  else if id = equating.case then if levels.length = 1 then Equals.case_word η (by_name [equating.name] levels equating.name) else untyped
  else if levels.length = 2 then Equals.recursor_word η (by_name equating.levels levels equating.name) (by_name equating.levels levels "motive level") else untyped
theorem reading_is (right : equating.Right) (constants : ∀ id ∈ equating.ids, ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = equating.reading η id levels) : equating.Read M η where
  type := fun levels => (constants _ type_among levels).trans (ite_eq_left rfl)
  case_ := fun levels => (constants _ case_among levels).trans ((ite_eq_right right.apart.1).trans (ite_eq_left rfl))
  recursor := fun levels => (constants _ recursor_among levels).trans ((ite_eq_right right.apart.2.1).trans (ite_eq_right right.apart.2.2))
end Equating
end Language.Kernel
