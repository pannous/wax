/- Values put for the variables of a term, read in MetaLean: the term is read as it is with each of these variables read as its value. So a field of a block made plain, whose added types are read as the containers they stand for, is the field as it is written wherever the rules say the two are equal once the containers are put back. -/
import sound
namespace Language.Kernel
open Metalean
variable {ζ : Sigs} {M : Meanings ζ} {ℓ n : Nat} {given_ : String → Metalean.Level ℓ}

/-- What the variables are read as where each of these has its value. -/
def standing_for (M : Meanings ζ) (given_ : String → Metalean.Level ℓ) (standing : List (Int × Term)) (free : Int → Expr ζ ℓ n) (id : Int) : Expr ζ ℓ n := ((Term.free id).instead standing).means M given_ free
theorem Term.replaced_meant {key : Int} {value : Term} (whole : value.loose = 0) {t : Term} : ∀ {n : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n},
    (Term.replaced key value t).meant M given_ free bound = t.meant M given_ (fun id => if id = key then value.means M given_ free else free id) bound := by
  have inner {n : Nat} {free : Int → Expr ζ ℓ n} : (fun id => (if id = key then value.means M given_ free else free id).wk) = fun id => if id = key then value.means M given_ (fun id => (free id).wk) else (free id).wk := funext fun id => by
    split
    · rw [Term.means, Term.means, Term.meant_wk]; exact Term.meant_congr (fun _ _ => rfl) (by omega)
    · rfl
  induction t with
  | free id =>
    intro n free bound
    simp only [Term.replaced, Term.meant]
    split
    · exact Term.meant_congr (fun _ _ => rfl) (by omega)
    · rfl
  | lambda _ _ ih jh | pi _ _ ih jh => intro n free bound; simp only [Term.replaced, Term.meant, ih, jh, inner]
  | letIn _ _ _ ih jh kh => intro n free bound; simp only [Term.replaced, Term.meant, ih, jh, kh, inner]
  | apply _ _ ih jh => intro n free bound; simp only [Term.replaced, Term.meant, ih, jh]
  | projection _ _ _ ih => intro n free bound; simp only [Term.replaced, Term.meant, ih]
  | _ => intros; rfl
/-- A term with these values put for its variables is read as the term, each of the variables read as its value. -/
theorem Term.instead_meant {standing : List (Int × Term)} (whole : ∀ one ∈ standing, one.2.loose = 0) : ∀ {t : Term} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n}, (t.instead standing).meant M given_ free bound = t.meant M given_ (standing_for M given_ standing free) bound := by
  induction standing with
  | nil => intros; rfl
  | cons one rest ih =>
    intro t free bound
    have ih := fun {t} {bound : Nat → Expr ζ ℓ n} => ih (fun other among => whole other (List.mem_cons_of_mem _ among)) (t := t) (free := free) (bound := bound)
    refine (ih (t := Term.replaced one.1 one.2 t)).trans ?_
    rw [Term.replaced_meant (whole one List.mem_cons_self)]
    congr 1; funext id
    change _ = ((Term.replaced one.1 one.2 (.free id)).instead rest).meant M given_ free _
    rw [ih, Term.replaced_meant (whole one List.mem_cons_self)]; rfl
variable {E : Env ζ} {world : World} {Γ : Ctx ζ ℓ 0 n} {free : Int → Expr ζ ℓ n}
/-- A term typed where some variables have only a type is, with these read as values of those types, one expression with what it is equal to by the rules once the values are put in. -/
theorem Equal.put_back (shut : world.Shut) (takes : Takes ℓ E M world) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {h h' : Hypotheses} {standing : List (Int × Term)} (whole : ∀ one ∈ standing, one.2.loose = 0) {term written type type' : Term}
    (equal : Equal world h' (term.instead standing) written) (shut_ : (term.instead standing).loose = 0) (shut' : written.loose = 0) (typed : Typed world h term type) (typed' : Typed world h' written type')
    (holds : Holds E M world given_ Γ (standing_for M given_ standing free) h term) (holds' : Holds E M world given_ Γ free h' written) (put : Holds E M world given_ Γ free h' (term.instead standing)) :
    E[Γ] ⊢ term.means M given_ (standing_for M given_ standing free) ≡ written.means M given_ free : type.means M given_ (standing_for M given_ standing free) := by
  have is : (term.instead standing).means M given_ free = term.means M given_ (standing_for M given_ standing free) := Term.instead_meant whole
  have here := (typed.sound shut takes sane good holds).1
  have := equal.sound shut takes sane good shut_ shut' put holds' (is ▸ here) (typed'.sound shut takes sane good holds').1
  rwa [is] at this
#print axioms Equal.put_back
end Language.Kernel
