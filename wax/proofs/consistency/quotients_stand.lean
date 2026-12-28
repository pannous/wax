/- Each constant of the quotients stands in an environment that declares MetaLean's, at levels that are given without parameters: such a level is Prop's or above it. -/
import quotients
import equality_stands
import narrower
import mapped
namespace Language.Kernel
open Metalean

variable {ζ : Sigs} {E : Env ζ} {world : World} {dividing : Dividing} {M : Meanings ζ} {η : Head ζ .init_quot} {same : Head ζ (.inductive Eq.sig)}
namespace Dividing
/-- What the constants of the quotients are read as: nothing where they are not given as many levels as they have. -/
noncomputable def reading (dividing : Dividing) (η : Head ζ .init_quot) (same : Head ζ (.inductive Eq.sig)) (id : Int) {ℓ : Nat} (levels : List (Metalean.Level ℓ)) : Expr ζ ℓ 0 :=
  if id = dividing.lifter then if levels.length = 2 then Quotiented.lifted_word η same (by_name ["u", "v"] levels "u") (by_name ["u", "v"] levels "v") else untyped
  else if levels.length = 1 then
    let level := by_name ["u"] levels "u"
    if id = dividing.quotient then Quotiented.kind_word η level else if id = dividing.maker then Quotiented.made_word η level else Quotiented.induced_word η level
  else untyped
/-- So they are read, and so is the equality they are over. -/
structure Read (dividing : Dividing) (M : Meanings ζ) (η : Head ζ .init_quot) (same : Head ζ (.inductive Eq.sig)) : Prop where
  own : dividing.ids.Nodup
  each : ∀ id ∈ dividing.ids, ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant id levels = dividing.reading η same id levels
  equality : ∀ {ℓ : Nat} (level : Metalean.Level ℓ), M.constant dividing.equality [level] = Equals.type_word same level
variable {ℓ n : Nat} {given_ : String → Metalean.Level ℓ} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n}
theorem Read.quotient (read : dividing.Read M η same) (level : Metalean.Level ℓ) : M.constant dividing.quotient [level] = Quotiented.kind_word η level := by
  have := read.own
  simp only [ids, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
  rw [read.each _ (by simp [ids]), reading, ite_eq_right this.1.2.1]; simp [by_name]
theorem Read.maker (read : dividing.Read M η same) (level : Metalean.Level ℓ) : M.constant dividing.maker [level] = Quotiented.made_word η level := by
  have := read.own
  simp only [ids, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
  rw [read.each _ (by simp [ids]), reading, ite_eq_right this.2.1.1]; simp [by_name, Ne.symm this.1.1]
theorem Read.inducter (read : dividing.Read M η same) (level : Metalean.Level ℓ) : M.constant dividing.inducter [level] = Quotiented.induced_word η level := by
  have := read.own
  simp only [ids, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
  rw [read.each _ (by simp [ids]), reading, ite_eq_right (Ne.symm this.2.2.1)]; simp [by_name, Ne.symm this.1.2.2, Ne.symm this.2.1.2]
theorem Read.lifter (read : dividing.Read M η same) (level into : Metalean.Level ℓ) : M.constant dividing.lifter [level, into] = Quotiented.lifted_word η same level into := by
  rw [read.each _ (by simp [ids]), reading, ite_eq_left rfl]; simp [by_name, List.idxOf, List.findIdx_cons]
/-! ### Their types as they are read -/

theorem former_read : Quotients.former.means M given_ (fun _ => (.prop : Expr ζ ℓ 0)) = (Quotiented.over_kind (given_ "u")).pi (.sort (given_ "u")) := rfl
theorem of_read (read : dividing.Read M η same) : (Quotients.of dividing.quotient).means M given_ (fun _ => (.prop : Expr ζ ℓ 0)) = (Quotiented.over_made (given_ "u")).pi (Quotiented.called η (given_ "u") (.var 0) (.var 1)) := by
  simp only [Quotients.of, Quotients.quotiented, Term.applied, List.foldl, Term.means, Term.meant, List.map, read.quotient]; rfl
theorem lift_read (read : dividing.Read M η same) : (Quotients.lift dividing.equality dividing.quotient).means M given_ (fun _ => (.prop : Expr ζ ℓ 0)) = (Quotiented.over_lifted η same (given_ "u") (given_ "v")).pi (.var 2) := by
  simp only [Quotients.lift, Quotients.quotiented, Term.applied, List.foldl, Term.means, Term.meant, List.map, read.quotient, read.equality]; rfl
theorem induct_read (read : dividing.Read M η same) : (Quotients.induct dividing.quotient dividing.maker).means M given_ (fun _ => (.prop : Expr ζ ℓ 0)) = (Quotiented.over_induced η (given_ "u")).pi (.app (.var 2) (.var 4)) := by
  simp only [Quotients.induct, Quotients.quotiented, Term.applied, List.foldl, Term.means, Term.meant, List.map, read.quotient, read.maker]; rfl

/-! ### Each stands -/

/-- What is declared of each: which of the four it is. -/
theorem Declared.which (declared : dividing.Declared world) {id : Int} (among : id ∈ dividing.ids) {known : Kernel.Declared} (is : world.declared id = some known) :
    id = dividing.quotient ∧ known = ⟨["u"], Quotients.former, .postulate⟩ ∨ id = dividing.maker ∧ known = ⟨["u"], Quotients.of dividing.quotient, .postulate⟩ ∨
      id = dividing.lifter ∧ known = ⟨["u", "v"], Quotients.lift dividing.equality dividing.quotient, .quotient .lift⟩ ∨ id = dividing.inducter ∧ known = ⟨["u"], Quotients.induct dividing.quotient dividing.maker, .quotient .induct⟩ := by
  have each := declared.each
  simp only [added, Quotients.parts, Quotients.entries, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons] at each
  simp only [ids, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl
  · exact .inl ⟨rfl, Option.some.inj (is.symm.trans each.1)⟩
  · exact .inr (.inl ⟨rfl, Option.some.inj (is.symm.trans each.2.1)⟩)
  · exact .inr (.inr (.inl ⟨rfl, Option.some.inj (is.symm.trans each.2.2.1)⟩))
  · exact .inr (.inr (.inr ⟨rfl, Option.some.inj (is.symm.trans each.2.2.2.1)⟩))
theorem one_level {levels : List (Metalean.Level ℓ)} (long : levels.length = 1) : ∃ level, levels = [level] := List.length_eq_one_iff.mp long
theorem two_levels {levels : List (Metalean.Level ℓ)} (long : levels.length = 2) : ∃ level into, levels = [level, into] := List.length_eq_two.mp long
/-- A value made that has a type is made at one level. -/
theorem Read.made_level (read : dividing.Read M η same) (sane : E ⊢ ok) {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) {levels : List (Metalean.Level ℓ)} {arguments : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ M.call dividing.maker levels arguments : A) :
    ∃ level, M.call dividing.maker levels arguments = (Quotiented.made_word η level).wkClosed.appList arguments := by
  obtain ⟨_, head⟩ := appList_head typed
  have long : levels.length = 1 := by
    by_contra short
    have := read.own
    simp only [ids, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    rw [read.each _ (by simp [ids]), reading, ite_eq_right this.2.1.1, ite_eq_right short, Links.untyped_closed] at head; exact untyped_is sane good head
  obtain ⟨level, rfl⟩ := one_level long
  exact ⟨level, by rw [Meanings.call, read.maker]⟩
/-- Every constant of the quotients stands. -/
theorem all_stand (at_ : (E.get same).block = Eq.block) (own : (E.get η).eqHead = same) (sane : E ⊢ ok) {ground : Int → Prop} (based : world.Based ground) (declared : dividing.Declared world) (apart : ∀ id ∈ dividing.ids, ¬ ground id) (read : dividing.Read M η same)
    (untyped_ : ∀ id ∈ dividing.ids, ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped) : ∀ id ∈ dividing.ids, Stands 0 E M world id := fun id among =>
  based.stands (apart id among) (untyped_ id among) (sane := sane) fun known is => by
    have distinct := read.own
    simp only [ids, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at distinct
    have none_ (levels : List (Metalean.Level 0)) (short : levels.length ≠ known.levels.length) : M.constant id levels = untyped := by
      rw [read.each id among, reading]
      rcases declared.which among is with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (ite_eq_right distinct.1.2.1).trans (ite_eq_right short)
      · exact (ite_eq_right distinct.2.1.1).trans (ite_eq_right short)
      · exact (ite_eq_left rfl).trans (ite_eq_right short)
      · exact (ite_eq_right (Ne.symm distinct.2.2.1)).trans (ite_eq_right short)
    refine ⟨none_, fun levels long => ?_, fun value kind => ?_, fun facts kind => ?_, fun part maker kind made => ?_, fun operation kind => ?_⟩
    · rcases declared.which among is with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨level, rfl⟩ := one_level long
        rw [former_read, read.quotient]; exact Quotiented.kind_word_typed (decided _)
      · obtain ⟨level, rfl⟩ := one_level long
        rw [of_read read, read.maker]; exact Quotiented.made_word_typed (decided _)
      · obtain ⟨level, into, rfl⟩ := two_levels long
        rw [lift_read read, read.lifter]; exact Quotiented.lifted_word_typed (decided _) at_ own
      · obtain ⟨level, rfl⟩ := one_level long
        rw [induct_read read, read.inducter]; exact Quotiented.induced_word_typed (decided _)
    · rcases declared.which among is with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases kind
    · rcases declared.which among is with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases kind
    · cases declared.made.symm.trans made
      intro n Γ good levels others before function carrier relation value A long function_ typed
      obtain ⟨_, head⟩ := appList_head typed
      have count : levels.length = known.levels.length := by
        by_contra short
        rw [none_ levels short, Links.untyped_closed] at head; exact untyped_is sane good head
      obtain ⟨_, major⟩ := appList_each typed (M.call dividing.maker others [carrier, relation, value]) (by simp)
      obtain ⟨_, made_⟩ := read.made_level sane good major
      rw [made_] at typed ⊢
      rcases declared.which among is with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases kind
      · obtain ⟨level, into, rfl⟩ := two_levels count
        rw [Meanings.call, read.lifter] at typed ⊢
        exact Quotiented.lifted_given sane good at_ own (decided _) (decided _) long function_ typed
      · obtain ⟨level, rfl⟩ := one_level count
        rw [Meanings.call, read.inducter] at typed ⊢
        exact Quotiented.induced_given sane good (decided _) (decided _) long function_ typed
    · rcases declared.which among is with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases kind
#print axioms all_stand

/-! ### What they are read as, in a larger environment too -/

theorem reading_map {ζ' : Sigs} {within : ζ ≤ ζ'} {id : Int} {levels : List (Metalean.Level ℓ)} : (dividing.reading η same id levels).map within = dividing.reading (η.map within) (same.map within) id levels := by
  unfold reading; repeat' split
  all_goals first | exact untyped_map _ | exact Quotiented.lifted_word_map | exact Quotiented.kind_word_map | exact Quotiented.made_word_map | exact Quotiented.induced_word_map
/-- It has a type there, or is read as nothing. -/
theorem reading_typed (at_ : (E.get same).block = Eq.block) (own : (E.get η).eqHead = same) {id : Int} {levels : List (Metalean.Level 0)} : dividing.reading η same id levels = untyped ∨ ∃ T, E[.nil] ⊢ dividing.reading η same id levels : T := by
  unfold reading; repeat' split
  all_goals first | exact .inl rfl | exact .inr ⟨_, Quotiented.lifted_word_typed (decided _) at_ own⟩ | exact .inr ⟨_, Quotiented.kind_word_typed (decided _)⟩ | exact .inr ⟨_, Quotiented.made_word_typed (decided _)⟩ | exact .inr ⟨_, Quotiented.induced_word_typed (decided _)⟩
/-- What they say names no level parameter but their own, and none is a recursor. -/
theorem Declared.lone (declared : dividing.Declared world) {id : Int} (among : id ∈ dividing.ids) {known : Kernel.Declared} (is : world.declared id = some known) : known.Lone := by
  rcases declared.which among is with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    exact ⟨nofun, by simp [Quotients.former, Quotients.of, Quotients.lift, Quotients.induct, Quotients.quotiented, Quotients.u, Quotients.v, Term.applied, Term.Owns, Term.parameters, Level.parameters], nofun⟩
end Dividing
/-- These words, but for the constants of the quotients, which are read as MetaLean's. -/
noncomputable def Meanings.divided (M : Meanings ζ) (dividing : Option Dividing) (η : Head ζ .init_quot) (same : Head ζ (.inductive Eq.sig)) : Meanings ζ := match dividing with
  | none => M
  | some one => M.but fun id {_} levels => if id ∈ one.ids then one.reading η same id levels else M.constant id levels
theorem Meanings.divided_apart {M : Meanings ζ} {dividing : Option Dividing} : (M.divided dividing η same).projection = M.projection ∧ (∀ count {ℓ : Nat}, ((M.divided dividing η same).number count : Expr ζ ℓ 0) = M.number count) ∧ (∀ value {ℓ : Nat}, ((M.divided dividing η same).text value : Expr ζ ℓ 0) = M.text value) ∧
    (∀ (constant : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0), (M.divided dividing η same).but constant = M.but constant) ∧ ∀ id, (¬ ∃ one ∈ dividing, id ∈ one.ids) → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), (M.divided dividing η same).constant id levels = M.constant id levels := by
  cases dividing with
  | none => exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩
  | some one => exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ apart _ _ => ite_eq_right fun inside => apart ⟨one, rfl, inside⟩⟩
theorem Meanings.divided_own {M : Meanings ζ} {dividing : Option Dividing} {one : Dividing} (is : one ∈ dividing) {id : Int} (inside : id ∈ one.ids) {ℓ : Nat} (levels : List (Metalean.Level ℓ)) : (M.divided dividing η same).constant id levels = one.reading η same id levels := by
  cases is; exact ite_eq_left inside
end Language.Kernel
