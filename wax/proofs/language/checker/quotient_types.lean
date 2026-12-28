/- The four constants of quotient types, each with its type, and that a type closed over the variables it was built with is that type. -/
import motives
import grown
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Quotients
def u : Level := .parameter "u"
def v : Level := .parameter "v"
/-- `(T: Sort(u)) -> (r: (a: T) -> (b: T) -> Prop) -> Sort(u)`. -/
def former : Term := .pi (.sort u) (.pi (.pi (.bound 0) (.pi (.bound 1) (.sort .zero))) (.sort u))
/-- The quotient of a type by a relation. -/
def quotiented (quotient : Int) (type relation : Term) : Term := (Term.constant quotient [u]).applied [type, relation]
/-- `(T) -> (r) -> (a: T) -> quotient(T, r)`. -/
def of (quotient : Int) : Term := .pi (.sort u) (.pi (.pi (.bound 0) (.pi (.bound 1) (.sort .zero))) (.pi (.bound 1) (quotiented quotient (.bound 2) (.bound 1))))
/-- `(T) -> (r) -> (B: Sort(v)) -> (f: (a: T) -> B) -> (respects: (a: T) -> (b: T) -> (joined: r(a, b)) -> equality(B, f(a), f(b))) -> (q: quotient(T, r)) -> B`. -/
def lift (equality quotient : Int) : Term := .pi (.sort u) (.pi (.pi (.bound 0) (.pi (.bound 1) (.sort .zero))) (.pi (.sort v) (.pi (.pi (.bound 2) (.bound 1))
  (.pi (.pi (.bound 3) (.pi (.bound 4) (.pi ((Term.bound 4).applied [.bound 1, .bound 0]) ((Term.constant equality [v]).applied [.bound 4, .apply (.bound 3) (.bound 2), .apply (.bound 3) (.bound 1)]))))
    (.pi (quotiented quotient (.bound 4) (.bound 3)) (.bound 3))))))
/-- `(T) -> (r) -> (motive: (q: quotient(T, r)) -> Prop) -> (h: (a: T) -> motive(quotient.of(T, r, a))) -> (q: quotient(T, r)) -> motive(q)`. -/
def induct (quotient maker : Int) : Term := .pi (.sort u) (.pi (.pi (.bound 0) (.pi (.bound 1) (.sort .zero))) (.pi (.pi (quotiented quotient (.bound 1) (.bound 0)) (.sort .zero))
  (.pi (.pi (.bound 2) (.apply (.bound 1) ((Term.constant maker [u]).applied [.bound 3, .bound 2, .bound 0]))) (.pi (quotiented quotient (.bound 3) (.bound 2)) (.apply (.bound 2) (.bound 0))))))
/-- What the kernel takes in for the quotients: only lift and induct compute. -/
def entries (equality quotient maker : Int) : List Entry :=
  [(⟨["u"], former, .postulate⟩, none), (⟨["u"], of quotient, .postulate⟩, none), (⟨["u", "v"], lift equality quotient, .quotient .lift⟩, none), (⟨["u"], induct quotient maker, .quotient .induct⟩, none)]

/-! ### The types as they are built, over variables -/

section
variable {t r a b q into f joined respects motive h : Int} {equality quotient maker : Int}
/-- `r`'s type, over a variable for the type. -/
def relation (t : Int) : Term := .pi (.free t) (.pi (.free t) (.sort .zero))
theorem relation_over (ta : t ≠ a) : Term.over false [(a, .free t), (b, .free t)] (.sort .zero) = relation t := by simp [Term.over, Term.enclosed, relation, ta]
theorem former_over : Term.over false [(t, .sort u), (r, relation t)] (.sort u) = former := by simp [Term.over, Term.enclosed, relation, former]
theorem of_over (distinct : [t, r, a].Nodup) : Term.over false [(t, .sort u), (r, relation t), (a, .free t)] (quotiented quotient (.free t) (.free r)) = of quotient := by
  simp_all [Term.over, Term.enclosed, relation, of, quotiented, Term.applied, eq_comm]
/-- `respects`' type. -/
def respecting (equality t r into f : Int) : Term := .pi (.free t) (.pi (.free t) (.pi ((Term.free r).applied [.bound 1, .bound 0]) ((Term.constant equality [v]).applied [.free into, .apply (.free f) (.bound 2), .apply (.free f) (.bound 1)])))
theorem function_over (distinct : [t, r, a, b, into].Nodup) : Term.over false [(a, .free t)] (.free into) = .pi (.free t) (.free into) := by simp_all [Term.over, Term.enclosed, eq_comm]
theorem respecting_over (distinct : [t, r, a, b, into, f, joined].Nodup) :
    Term.over false [(a, .free t), (b, .free t), (joined, (Term.free r).applied [.free a, .free b])] ((Term.constant equality [v]).applied [.free into, .apply (.free f) (.free a), .apply (.free f) (.free b)]) = respecting equality t r into f := by
  simp_all [Term.over, Term.enclosed, respecting, Term.applied, eq_comm]
theorem lift_over (distinct : [t, r, q, into, f, respects].Nodup) :
    Term.over false [(t, .sort u), (r, relation t), (into, .sort v), (f, .pi (.free t) (.free into)), (respects, respecting equality t r into f), (q, quotiented quotient (.free t) (.free r))] (.free into) = lift equality quotient := by
  simp_all [Term.over, Term.enclosed, relation, respecting, lift, quotiented, Term.applied, eq_comm]
theorem motive_over : Term.over false [(q, quotiented quotient (.free t) (.free r))] (.sort .zero) = .pi (quotiented quotient (.free t) (.free r)) (.sort .zero) := by simp [Term.over, Term.enclosed]
/-- `h`'s type. -/
def shown (maker t r motive : Int) : Term := .pi (.free t) (.apply (.free motive) ((Term.constant maker [u]).applied [.free t, .free r, .bound 0]))
theorem shown_over (distinct : [t, r, a, motive].Nodup) : Term.over false [(a, .free t)] (.apply (.free motive) ((Term.constant maker [u]).applied [.free t, .free r, .free a])) = shown maker t r motive := by
  simp_all [Term.over, Term.enclosed, shown, Term.applied, eq_comm]
theorem induct_over (distinct : [t, r, q, motive, h].Nodup) :
    Term.over false [(t, .sort u), (r, relation t), (motive, .pi (quotiented quotient (.free t) (.free r)) (.sort .zero)), (h, shown maker t r motive), (q, quotiented quotient (.free t) (.free r))] (.apply (.free motive) (.free q)) = induct quotient maker := by
  simp_all [Term.over, Term.enclosed, relation, shown, induct, quotiented, Term.applied, eq_comm]
end
rests_on lift_over
rests_on induct_over
end Quotients
end Language.Kernel
